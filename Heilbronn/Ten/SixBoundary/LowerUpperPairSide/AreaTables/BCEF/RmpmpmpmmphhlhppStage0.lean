module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmpmmpHHLHpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhlhppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(201211/500000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(670539/1000000)), ((813863/1000000),(1)), ((21133/200000),(393189/1000000)), ((397251/1000000),(774649/1000000)), ((209057/500000),(148731/200000)), ((212863/1000000),(517399/1000000)), ((150123/250000),(44981/50000)), ((504821/1000000),(163007/200000)), ((788513/1000000),(1)), ((119863/1000000),(239969/500000))]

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
   Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) true, Bracket.fact (1,3,6) true,
   Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (6,7,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,6,7) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false, Bracket.fact (2,6,8) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) true, Bracket.fact (1,7,9) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (0,6,8) false, Bracket.fact (6,8,9) false,
   Bracket.fact (2,6,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(806805291/1000000000)⟩, ⟨areaIndex (3,4,9),false,(99530659713/200000000000)⟩, ⟨areaIndex (3,4,7),false,(95125324113/200000000000)⟩,
   ⟨areaIndex (2,5,6),false,(425704655173/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(354910490103/500000000000)⟩, ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩,
   ⟨areaIndex (2,3,4),false,(593364843/1000000000)⟩, ⟨areaIndex (1,5,9),false,(94503204691/100000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(173793/250000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),false,(130903656147/200000000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(590166183843/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(68918030451/100000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(428140676103/500000000000)⟩, ⟨areaIndex (0,2,3),false,(835827777/1000000000)⟩, ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(242232901/500000000)⟩, ⟨areaIndex (0,1,3),false,(273927811/500000000)⟩, ⟨areaIndex (0,1,2),false,(59354973/250000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(45544115109/125000000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(16966125639/50000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(182559725889/250000000000)⟩, ⟨areaIndex (1,3,4),true,(354395881/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(76241917149/250000000000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(291006061/1000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(248166903/500000000)⟩, ⟨areaIndex (0,2,3),true,(47923032599/125000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(279/1000)⟩,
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
   box_seed hbox hs (2,5,6) true false
      [((-1),[2, 7]), ((-1),[5, 6]), ((1),[2, 5])] (425704655173/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (173793/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (68918030451/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (428140676103/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (242232901/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (273927811/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (59354973/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (45544115109/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (76241917149/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,5) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,3,4,5,6⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,3,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨3,2,4,7,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,0,1,3,6⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,0,1,4,6⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,0,1,6,7⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,0,1,6,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 6 1 2 3 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 9 1 3 5 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 3 2 4 5 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 3 2 5 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 5 1 3 4 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 7 0 1 3 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 8 0 1 3 5

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 4 0 1 5 6

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 3 7 0 1 5 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 4 6 0 1 3 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 4 7 0 1 3 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 7 2 3 5 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 8 0 3 5 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 4 8 2 3 5 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 6 0 1 2 3

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 5 6 0 1 2 4

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 5 6 0 1 2 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 7 8 0 1 3 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 7 8 1 3 4 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 8 9 2 3 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,1,2,5)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,2,5,6)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,2,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,3,4,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,4,5,6)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,4,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,5,6,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,5,6,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,7,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (1,2,3,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,2,4,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,3,4,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (3,5,7,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (3,5,8,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def terms54 : SignedPoly := [((-1),[(0,5,9),(0,1,5)]), ((105741/100000),[(0,5,9)]), ((-105741/100000),[(1,5,9)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 1 2 9 5 6 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms55 : SignedPoly := [((-1),[(0,1,5),(0,5,7)]), ((-1023/1000),[(0,1,5)]), ((1023/1000),[(0,1,7)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms56 : SignedPoly := [((1),[(3,4,9),(3,4,7)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,7,9)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms57 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms58 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms59 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms60 : SignedPoly := [((-1),[(0,5,9),(0,1,5)]), ((20164/15625),[(0,5,9)]), ((-20164/15625),[(1,5,9)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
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
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms61 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation62 : Relation := .fan (0,2,3) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (0,2,4) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (0,2,5) 6

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (0,2,8) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (0,3,9) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (0,4,5) 6

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (0,8,9) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (1,2,3) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (1,2,4) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (1,2,8) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (1,3,9) 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .fan (2,3,4) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (2,4,6) 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (3,4,7) 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (3,5,7) 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨3,0,1,2,5⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨5,0,1,6,9⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 1 7 0 2 3 5

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 4 6 0 1 2 5

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 4 8 1 3 5 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 7 8 0 3 4 5

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 8 9 0 3 4 5

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (0,2,4,7)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (0,3,7,9)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (1,3,4,8)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .fan (1,3,4) 8

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 0 6 3 4 5 7

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 2 4 0 5 7 8

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .affine (3,4,8,9)

def clause92 : Clause := [(relation92.index facts false).getD []]

def terms93 : SignedPoly := [((1),[(3,4,7),(3,4,9)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(4,7,9)])]

def clause93 : Clause := [(terms93.index facts).getD []]

theorem clause93_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause93).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms93 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms93,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation94 : Relation := .fan (3,4,9) 8

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .fan (3,5,9) 8

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨0,2,4,5,6⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨5,0,1,2,6⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨6,0,2,4,5⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .affine (2,4,5,7)

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .six 3 7 0 1 2 5

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 7 8 0 4 5 9

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .affine (0,2,3,7)

def clause103 : Clause := [(relation103.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   clause57_holds S hs,
   clause58_holds S hs,
   clause59_holds S hs,
   clause60_holds S hs,
   clause61_holds S hs,
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   clause93_holds S hs,
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[23, 71, 55],⟨areaIndex (0,1,6),false,(168187/1000000)⟩⟩, .regular ⟨.polynomial 0,[24, 83, 56],⟨areaIndex (0,5,6),false,(168187/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[20, 77, 36],⟨areaIndex (0,5,8),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 2,[87, 79, 86, 83, 23],⟨areaIndex (0,1,3),true,(221039/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[88, 77, 87, 83, 24],⟨areaIndex (0,1,4),true,(211911/1000000)⟩⟩, .regular ⟨.polynomial 4,[89, 73, 88, 83, 25],⟨areaIndex (0,1,9),true,(116623/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[83, 77, 82, 78, 22],⟨areaIndex (0,3,6),true,(155219/1000000)⟩⟩, .regular ⟨.polynomial 6,[91, 65, 90, 71, 32],⟨areaIndex (1,2,5),true,(266043/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[91, 65, 89, 66, 33],⟨areaIndex (1,5,7),true,(171321/1000000)⟩⟩, .regular ⟨.polynomial 8,[59, 54, 58, 55, 13],⟨areaIndex (2,3,7),true,(127481/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 45, 86, 67, 19],⟨areaIndex (0,3,7),true,(15933/125000)⟩⟩, .regular ⟨.polynomial 10,[7, 45, 86, 69, 29],⟨areaIndex (1,3,8),true,(100517/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(100517/1000000)⟩, ⟨areaIndex (0,3,7),true,(15933/125000)⟩, ⟨areaIndex (2,3,7),true,(127481/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(171321/1000000)⟩, ⟨areaIndex (1,2,5),true,(266043/1000000)⟩, ⟨areaIndex (0,3,6),true,(155219/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(116623/1000000)⟩, ⟨areaIndex (0,1,4),true,(211911/1000000)⟩, ⟨areaIndex (0,1,3),true,(221039/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(694137/1000000)⟩, ⟨areaIndex (0,5,6),false,(168187/1000000)⟩, ⟨areaIndex (0,1,6),false,(168187/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[92, 46, 87, 61, 30],⟨areaIndex (2,3,8),true,(56921/500000)⟩⟩, .regular ⟨.polynomial 12,[89, 51, 2, 52, 32],⟨areaIndex (3,5,7),true,(298151/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[63, 50, 62, 53, 20],⟨areaIndex (3,5,9),true,(170447/500000)⟩⟩, .regular ⟨.polynomial 14,[5, 51, 63, 53, 21],⟨areaIndex (3,7,9),true,(10367/100000)⟩⟩,
   .regular ⟨.polynomial 15,[92, 71, 87, 74, 39],⟨areaIndex (3,5,6),true,(373967/1000000)⟩⟩, .regular ⟨.polynomial 16,[90, 72, 88, 73, 40],⟨areaIndex (4,5,6),true,(32471/200000)⟩⟩,
   .regular ⟨.polynomial 17,[89, 9, 88, 73, 41],⟨areaIndex (5,6,7),true,(59121/500000)⟩⟩, .regular ⟨.polynomial 18,[90, 73, 88, 74, 42],⟨areaIndex (5,6,8),true,(35149/200000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 63, 88, 80, 27],⟨areaIndex (0,2,9),true,(51363/500000)⟩⟩, .regular ⟨.polynomial 20,[85, 92, 70, 103, 13, 14, 30],⟨areaIndex (0,2,6),true,(33273/250000)⟩⟩,
   .regular ⟨.polynomial 21,[80, 87, 8, 16, 79, 90, 39],⟨areaIndex (1,5,7),true,(212447/1000000)⟩⟩, .regular ⟨.polynomial 22,[70, 80, 68, 82, 69, 81, 34],⟨areaIndex (4,5,7),true,(98989/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(98989/500000)⟩, ⟨areaIndex (1,5,7),true,(212447/1000000)⟩, ⟨areaIndex (0,2,6),true,(33273/250000)⟩,
   ⟨areaIndex (0,2,9),true,(51363/500000)⟩, ⟨areaIndex (5,6,8),true,(35149/200000)⟩, ⟨areaIndex (5,6,7),true,(59121/500000)⟩,
   ⟨areaIndex (4,5,6),true,(32471/200000)⟩, ⟨areaIndex (3,5,6),true,(373967/1000000)⟩, ⟨areaIndex (3,7,9),true,(10367/100000)⟩,
   ⟨areaIndex (3,5,9),true,(170447/500000)⟩, ⟨areaIndex (3,5,7),true,(298151/1000000)⟩, ⟨areaIndex (2,3,8),true,(56921/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[69, 12, 66, 82, 68, 81, 35],⟨areaIndex (5,7,8),true,(148713/1000000)⟩⟩, .regular ⟨.polynomial 24,[84, 70, 63, 17, 82, 72, 30],⟨areaIndex (1,4,7),true,(151339/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 71, 102, 88, 109, 16, 35],⟨areaIndex (0,2,7),true,(121863/1000000)⟩⟩, .regular ⟨.polynomial 26,[23, 71, 103, 88, 110, 14, 36],⟨areaIndex (0,2,8),true,(289907/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[83, 105, 99, 87, 110, 67, 51],⟨areaIndex (3,4,6),true,(48471/250000)⟩⟩, .regular ⟨.polynomial 28,[112, 13, 97, 86, 23, 15, 36],⟨areaIndex (0,3,7),true,(8481/62500)⟩⟩,
   .regular ⟨.polynomial 29,[26, 12, 88, 102, 113, 1, 48],⟨areaIndex (1,4,6),true,(35879/200000)⟩⟩, .regular ⟨.polynomial 30,[27, 7, 107, 5, 114, 69, 40],⟨areaIndex (0,4,7),true,(2861/12500)⟩⟩,
   .regular ⟨.polynomial 31,[17, 78, 75, 70, 80, 8, 37],⟨areaIndex (4,7,9),true,(33687/250000)⟩⟩, .regular ⟨.polynomial 32,[109, 62, 101, 70, 107, 64, 33],⟨areaIndex (0,4,8),true,(96077/500000)⟩⟩,
   .regular ⟨.polynomial 33,[83, 63, 77, 71, 82, 65, 34],⟨areaIndex (2,4,8),true,(122877/1000000)⟩⟩, .regular ⟨.polynomial 34,[119, 18, 99, 106, 115, 90, 38],⟨areaIndex (0,1,3),true,(113201/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(113201/500000)⟩, ⟨areaIndex (2,4,8),true,(122877/1000000)⟩, ⟨areaIndex (0,4,8),true,(96077/500000)⟩,
   ⟨areaIndex (4,7,9),true,(33687/250000)⟩, ⟨areaIndex (0,4,7),true,(2861/12500)⟩, ⟨areaIndex (1,4,6),true,(35879/200000)⟩,
   ⟨areaIndex (0,3,7),true,(8481/62500)⟩, ⟨areaIndex (3,4,6),true,(48471/250000)⟩, ⟨areaIndex (0,2,8),true,(289907/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(121863/1000000)⟩, ⟨areaIndex (1,4,7),true,(151339/1000000)⟩, ⟨areaIndex (5,7,8),true,(148713/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[120, 18, 99, 107, 115, 91, 60],⟨areaIndex (2,5,6),true,(90001/500000)⟩⟩, .regular ⟨.polynomial 36,[121, 17, 98, 108, 9, 92, 40],⟨areaIndex (0,1,8),true,(162677/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 13, 114, 91, 121, 71, 47],⟨areaIndex (0,7,8),true,(12539/100000)⟩⟩, .regular ⟨.polynomial 38,[78, 92, 95, 72, 97, 69, 49],⟨areaIndex (5,7,8),true,(30019/200000)⟩⟩,
   .regular ⟨.polynomial 39,[79, 80, 87, 72, 89, 69, 46],⟨areaIndex (5,8,9),true,(92453/500000)⟩⟩, .regular ⟨.polynomial 40,[67, 124, 61],⟨areaIndex (1,2,5),false,(734329/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[20, 113, 5],⟨areaIndex (0,2,5),true,(203047/500000)⟩⟩, .regular ⟨.polynomial 42,[16, 4, 85],⟨areaIndex (0,2,8),true,(340253/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[119, 10, 81],⟨areaIndex (0,3,4),true,(189077/500000)⟩⟩, .regular ⟨.polynomial 44,[117, 116, 27],⟨areaIndex (0,4,5),true,(69671/200000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 111, 13],⟨areaIndex (0,4,9),true,(114157/250000)⟩⟩, .regular ⟨.polynomial 46,[118, 114, 28],⟨areaIndex (0,5,7),true,(152121/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(152121/500000)⟩, ⟨areaIndex (0,4,9),true,(114157/250000)⟩, ⟨areaIndex (0,4,5),true,(69671/200000)⟩,
   ⟨areaIndex (0,3,4),true,(189077/500000)⟩, ⟨areaIndex (0,2,8),true,(340253/1000000)⟩, ⟨areaIndex (0,2,5),true,(203047/500000)⟩,
   ⟨areaIndex (1,2,5),false,(734329/1000000)⟩, ⟨areaIndex (5,8,9),true,(92453/500000)⟩, ⟨areaIndex (5,7,8),true,(30019/200000)⟩,
   ⟨areaIndex (0,7,8),true,(12539/100000)⟩, ⟨areaIndex (0,1,8),true,(162677/1000000)⟩, ⟨areaIndex (2,5,6),true,(90001/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[119, 114, 28],⟨areaIndex (0,5,8),true,(72349/200000)⟩⟩, .regular ⟨.polynomial 48,[10, 114, 76],⟨areaIndex (0,8,9),true,(31139/100000)⟩⟩,
   .regular ⟨.polynomial 49,[112, 107, 40],⟨areaIndex (1,2,3),true,(313481/1000000)⟩⟩, .regular ⟨.polynomial 50,[113, 25, 97],⟨areaIndex (1,2,4),true,(337339/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[39, 17, 89],⟨areaIndex (2,3,4),true,(329719/1000000)⟩⟩, .regular ⟨.polynomial 52,[87, 86, 13],⟨areaIndex (3,5,7),true,(67219/200000)⟩⟩,
   .regular ⟨.polynomial 53,[88, 86, 13],⟨areaIndex (3,5,9),true,(185453/500000)⟩⟩, .support 54 ⟨areaIndex (0,5,9), areaIndex (0,1,5), areaIndex (1,5,9), (105741/100000)⟩ [123, 78] ⟨areaIndex (1,5,9),true,(23077/50000)⟩,
   .support 55 ⟨areaIndex (0,1,5), areaIndex (0,5,7), areaIndex (0,1,7), (1023/1000)⟩ [139, 70] ⟨areaIndex (0,1,7),true,(20099/200000)⟩, .support 56 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [93, 59] ⟨areaIndex (3,7,9),true,(149283/1000000)⟩,
   .regular ⟨.polynomial 57,[7],⟨areaIndex (1,2,5),true,(313481/1000000)⟩⟩, .regular ⟨.polynomial 58,[98],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(313481/1000000)⟩, ⟨areaIndex (3,7,9),true,(149283/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(20099/200000)⟩, ⟨areaIndex (1,5,9),true,(23077/50000)⟩, ⟨areaIndex (3,5,9),true,(185453/500000)⟩,
   ⟨areaIndex (3,5,7),true,(67219/200000)⟩, ⟨areaIndex (2,3,4),true,(329719/1000000)⟩, ⟨areaIndex (1,2,4),true,(337339/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(313481/1000000)⟩, ⟨areaIndex (0,8,9),true,(31139/100000)⟩, ⟨areaIndex (0,5,8),true,(72349/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 59,[7],⟨areaIndex (2,4,5),false,(670281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,0,2, true⟩,[84, 116, 132, 143, 145, 81],⟨areaIndex (0,2,6),false,(43003/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[85, 117, 133, 144, 141, 10, 109],⟨areaIndex (2,4,6),true,(393637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,5, false⟩,[86, 118, 134, 145, 20, 4],⟨areaIndex (2,5,6),true,(188941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[87, 119, 135, 146, 37, 126, 109],⟨areaIndex (2,6,7),true,(50289/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,4, false⟩,[88, 120, 136, 147, 20, 124, 104],⟨areaIndex (3,4,6),true,(236509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, false⟩,[89, 121, 137, 148, 20, 122],⟨areaIndex (4,5,6),true,(36113/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,5,9, true⟩,[90, 122, 138, 149, 135, 11],⟨areaIndex (5,6,9),true,(151707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,8,9, true⟩,[91, 123, 139, 150, 18, 119, 27],⟨areaIndex (6,8,9),true,(242823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[87, 103, 20, 144, 12, 126, 46],⟨areaIndex (1,7,8),true,(106413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[88, 104, 21, 145, 49, 118, 113],⟨areaIndex (2,8,9),true,(113681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[88, 13, 136, 41, 155, 20, 131],⟨areaIndex (1,2,7),true,(119049/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(119049/1000000)⟩, ⟨areaIndex (2,8,9),true,(113681/1000000)⟩, ⟨areaIndex (1,7,8),true,(106413/1000000)⟩,
   ⟨areaIndex (6,8,9),true,(242823/1000000)⟩, ⟨areaIndex (5,6,9),true,(151707/500000)⟩, ⟨areaIndex (4,5,6),true,(36113/200000)⟩,
   ⟨areaIndex (3,4,6),true,(236509/1000000)⟩, ⟨areaIndex (2,6,7),true,(50289/500000)⟩, ⟨areaIndex (2,5,6),true,(188941/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(393637/1000000)⟩, ⟨areaIndex (0,2,6),false,(43003/125000)⟩, ⟨areaIndex (2,4,5),false,(670281/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[88, 5, 143, 144, 151, 29],⟨areaIndex (0,2,6),true,(142207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,3, false⟩,[89, 6, 144, 145, 28, 149],⟨areaIndex (0,3,6),true,(21119/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,9, false⟩,[90, 7, 145, 146, 27, 142],⟨areaIndex (0,6,9),true,(181319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,2,4, true⟩,[91, 8, 146, 147, 96, 14],⟨areaIndex (2,4,6),false,(173009/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[89, 104, 141, 28, 42, 107, 105],⟨areaIndex (4,7,8),true,(103477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[88, 67, 134, 5, 72, 156, 32],⟨areaIndex (0,4,7),true,(139271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[89, 68, 135, 6, 40, 34, 153],⟨areaIndex (0,7,8),true,(34733/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[90, 69, 136, 7, 48, 16, 13],⟨areaIndex (4,6,7),true,(108951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[88, 22, 132, 137, 163, 156, 148],⟨areaIndex (0,5,7),true,(194327/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[20, 57, 126, 127, 165, 76, 164],⟨areaIndex (0,1,7),true,(27061/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[21, 58, 127, 128, 161, 39],⟨areaIndex (0,2,7),true,(125209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[22, 59, 128, 129, 30, 132],⟨areaIndex (2,3,7),true,(71019/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(71019/500000)⟩, ⟨areaIndex (0,2,7),true,(125209/1000000)⟩, ⟨areaIndex (0,1,7),true,(27061/200000)⟩,
   ⟨areaIndex (0,5,7),true,(194327/500000)⟩, ⟨areaIndex (4,6,7),true,(108951/500000)⟩, ⟨areaIndex (0,7,8),true,(34733/250000)⟩,
   ⟨areaIndex (0,4,7),true,(139271/500000)⟩, ⟨areaIndex (4,7,8),true,(103477/1000000)⟩, ⟨areaIndex (2,4,6),false,(173009/250000)⟩,
   ⟨areaIndex (0,6,9),true,(181319/1000000)⟩, ⟨areaIndex (0,3,6),true,(21119/125000)⟩, ⟨areaIndex (0,2,6),true,(142207/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[23, 60, 129, 130, 24, 123],⟨areaIndex (3,5,7),false,(80301/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[24, 61, 130, 131, 133, 121, 30],⟨areaIndex (3,7,9),true,(31473/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,8,9, true⟩,[10, 6, 21, 132, 15, 115, 17],⟨areaIndex (7,8,9),true,(23929/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[88, 116, 119, 124, 163, 41, 155],⟨areaIndex (0,5,8),true,(477541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,6, true⟩,[89, 117, 120, 125, 14, 160, 13],⟨areaIndex (0,6,8),true,(61849/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[90, 118, 121, 126, 138, 136, 132],⟨areaIndex (2,5,8),true,(94453/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[91, 119, 122, 127, 6, 136, 131],⟨areaIndex (2,7,8),true,(25541/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[92, 120, 123, 128, 74, 24, 23],⟨areaIndex (5,6,8),true,(47933/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[93, 121, 124, 129, 38, 68, 120],⟨areaIndex (5,7,8),true,(79023/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[8, 0, 126, 127, 142, 9],⟨areaIndex (2,3,8),true,(121031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[9, 1, 127, 128, 142, 137, 135],⟨areaIndex (2,8,9),true,(59963/500000)⟩⟩, .support 60 ⟨areaIndex (0,5,9), areaIndex (0,1,5), areaIndex (1,5,9), (20164/15625)⟩ [163, 118] ⟨areaIndex (1,5,9),true,(251763/500000)⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(251763/500000)⟩, ⟨areaIndex (2,8,9),true,(59963/500000)⟩, ⟨areaIndex (2,3,8),true,(121031/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(79023/500000)⟩, ⟨areaIndex (5,6,8),true,(47933/200000)⟩, ⟨areaIndex (2,7,8),true,(25541/250000)⟩,
   ⟨areaIndex (2,5,8),true,(94453/250000)⟩, ⟨areaIndex (0,6,8),true,(61849/500000)⟩, ⟨areaIndex (0,5,8),true,(477541/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(23929/200000)⟩, ⟨areaIndex (3,7,9),true,(31473/200000)⟩, ⟨areaIndex (3,5,7),false,(80301/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 61,[5, 129],⟨areaIndex (2,3,5),true,(351007/500000)⟩⟩, .regular ⟨.polynomial 62,[14, 67, 13],⟨areaIndex (0,2,3),true,(402943/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[15, 20, 144],⟨areaIndex (0,2,4),true,(496751/1000000)⟩⟩, .regular ⟨.polynomial 64,[26, 170, 35],⟨areaIndex (0,2,5),true,(106037/250000)⟩⟩,
   .regular ⟨.polynomial 65,[17, 21, 9],⟨areaIndex (0,2,8),true,(73261/200000)⟩⟩, .regular ⟨.polynomial 66,[71, 166, 15],⟨areaIndex (0,3,9),true,(386061/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[174, 173, 35],⟨areaIndex (0,4,5),true,(73313/200000)⟩⟩, .regular ⟨.polynomial 68,[24, 168, 16],⟨areaIndex (0,8,9),true,(351577/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[32, 161, 20],⟨areaIndex (1,2,3),true,(354087/1000000)⟩⟩, .regular ⟨.polynomial 70,[33, 79, 151],⟨areaIndex (1,2,4),true,(90847/250000)⟩⟩,
   .regular ⟨.polynomial 71,[34, 36, 15],⟨areaIndex (1,2,8),true,(163813/500000)⟩⟩, .regular ⟨.polynomial 72,[164, 159, 21],⟨areaIndex (1,3,9),true,(68673/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(68673/200000)⟩, ⟨areaIndex (1,2,8),true,(163813/500000)⟩, ⟨areaIndex (1,2,4),true,(90847/250000)⟩,
   ⟨areaIndex (1,2,3),true,(354087/1000000)⟩, ⟨areaIndex (0,8,9),true,(351577/1000000)⟩, ⟨areaIndex (0,4,5),true,(73313/200000)⟩,
   ⟨areaIndex (0,3,9),true,(386061/1000000)⟩, ⟨areaIndex (0,2,8),true,(73261/200000)⟩, ⟨areaIndex (0,2,5),true,(106037/250000)⟩,
   ⟨areaIndex (0,2,4),true,(496751/1000000)⟩, ⟨areaIndex (0,2,3),true,(402943/1000000)⟩, ⟨areaIndex (2,3,5),true,(351007/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 73,[14, 73, 145],⟨areaIndex (2,3,4),true,(84227/250000)⟩⟩, .regular ⟨.polynomial 74,[155, 44, 29],⟨areaIndex (2,4,6),true,(10287/25000)⟩⟩,
   .regular ⟨.polynomial 75,[147, 143, 33],⟨areaIndex (3,4,7),true,(289477/1000000)⟩⟩, .regular ⟨.polynomial 76,[145, 144, 18],⟨areaIndex (3,5,7),true,(172023/500000)⟩⟩,
   .regular ⟨.polynomial 2,[196, 188, 195, 14, 132],⟨areaIndex (0,1,3),true,(28509/125000)⟩⟩, .regular ⟨.polynomial 4,[197, 181, 196, 92, 133],⟨areaIndex (0,1,9),true,(3003/25000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 159, 17, 160, 53],⟨areaIndex (2,3,7),true,(36037/250000)⟩⟩, .regular ⟨.polynomial 77,[2, 18, 191, 10, 124],⟨areaIndex (0,2,3),true,(3279/8000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 150, 191, 174, 134],⟨areaIndex (1,3,8),true,(5063/50000)⟩⟩, .regular ⟨.polynomial 78,[20, 150, 2, 151, 32],⟨areaIndex (2,3,8),true,(122497/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[15, 173, 189, 174, 141],⟨areaIndex (4,5,6),true,(185347/1000000)⟩⟩, .regular ⟨.polynomial 79,[190, 23, 187, 174, 142],⟨areaIndex (5,6,9),true,(157219/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(157219/500000)⟩, ⟨areaIndex (4,5,6),true,(185347/1000000)⟩, ⟨areaIndex (2,3,8),true,(122497/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(5063/50000)⟩, ⟨areaIndex (0,2,3),true,(3279/8000)⟩, ⟨areaIndex (2,3,7),true,(36037/250000)⟩,
   ⟨areaIndex (0,1,9),true,(3003/25000)⟩, ⟨areaIndex (0,1,3),true,(28509/125000)⟩, ⟨areaIndex (3,5,7),true,(172023/500000)⟩,
   ⟨areaIndex (3,4,7),true,(289477/1000000)⟩, ⟨areaIndex (2,4,6),true,(10287/25000)⟩, ⟨areaIndex (2,3,4),true,(84227/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 19,[6, 163, 188, 180, 127],⟨areaIndex (0,2,9),true,(51879/500000)⟩⟩, .regular ⟨.polynomial 20,[16, 192, 24, 203, 62, 47, 130],⟨areaIndex (0,2,6),true,(152681/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[167, 5, 31, 180, 32, 179, 133],⟨areaIndex (5,7,8),true,(171697/1000000)⟩⟩, .regular ⟨.polynomial 80,[26, 41, 199, 51, 23, 180, 145],⟨areaIndex (1,5,7),true,(64921/250000)⟩⟩,
   .regular ⟨.polynomial 24,[183, 169, 13, 65, 181, 171, 64],⟨areaIndex (1,4,7),true,(176659/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 170, 201, 53, 208, 10, 134],⟨areaIndex (0,2,7),true,(145477/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[209, 40, 194, 183, 12, 14, 133],⟨areaIndex (0,3,7),true,(31697/200000)⟩⟩, .regular ⟨.polynomial 81,[211, 8, 68, 199, 210, 17, 147],⟨areaIndex (1,4,6),true,(51937/250000)⟩⟩,
   .regular ⟨.polynomial 31,[73, 174, 171, 17, 176, 104, 68],⟨areaIndex (4,7,9),true,(9211/62500)⟩⟩, .regular ⟨.polynomial 32,[205, 158, 197, 166, 27, 160, 129],⟨areaIndex (0,4,8),true,(40899/200000)⟩⟩,
   .regular ⟨.polynomial 82,[188, 159, 34, 167, 22, 161, 130],⟨areaIndex (1,4,8),true,(90897/500000)⟩⟩, .regular ⟨.polynomial 33,[34, 160, 174, 168, 179, 162, 131],⟨areaIndex (2,4,8),true,(123801/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(123801/1000000)⟩, ⟨areaIndex (1,4,8),true,(90897/500000)⟩, ⟨areaIndex (0,4,8),true,(40899/200000)⟩,
   ⟨areaIndex (4,7,9),true,(9211/62500)⟩, ⟨areaIndex (1,4,6),true,(51937/250000)⟩, ⟨areaIndex (0,3,7),true,(31697/200000)⟩,
   ⟨areaIndex (0,2,7),true,(145477/1000000)⟩, ⟨areaIndex (1,4,7),true,(176659/1000000)⟩, ⟨areaIndex (1,5,7),true,(64921/250000)⟩,
   ⟨areaIndex (5,7,8),true,(171697/1000000)⟩, ⟨areaIndex (0,2,6),true,(152681/1000000)⟩, ⟨areaIndex (0,2,9),true,(51879/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 34,[216, 115, 27, 203, 16, 187, 135],⟨areaIndex (0,1,3),true,(248593/1000000)⟩⟩, .regular ⟨.polynomial 35,[217, 14, 27, 204, 34, 188, 136],⟨areaIndex (0,1,4),true,(114199/500000)⟩⟩,
   .regular ⟨.polynomial 35,[218, 15, 28, 205, 35, 189, 158],⟨areaIndex (2,5,6),true,(40139/200000)⟩⟩, .regular ⟨.polynomial 36,[219, 43, 28, 206, 34, 190, 138],⟨areaIndex (0,1,8),true,(101977/500000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 13, 212, 66, 219, 169, 145],⟨areaIndex (0,7,8),true,(71947/500000)⟩⟩, .regular ⟨.polynomial 83,[176, 0, 34, 170, 213, 60, 156],⟨areaIndex (5,7,8),true,(173083/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[177, 34, 35, 170, 214, 167, 157],⟨areaIndex (5,8,9),true,(95279/500000)⟩⟩, .regular ⟨.polynomial 85,[13, 61, 185],⟨areaIndex (0,2,4),true,(517019/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[18, 211, 5],⟨areaIndex (0,2,5),true,(55797/125000)⟩⟩, .regular ⟨.polynomial 42,[15, 4, 50],⟨areaIndex (0,2,8),true,(78307/200000)⟩⟩,
   .regular ⟨.polynomial 43,[217, 12, 179],⟨areaIndex (0,3,4),true,(78099/200000)⟩⟩, .regular ⟨.polynomial 86,[16, 208, 57],⟨areaIndex (0,3,9),true,(8177/20000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(8177/20000)⟩, ⟨areaIndex (0,3,4),true,(78099/200000)⟩, ⟨areaIndex (0,2,8),true,(78307/200000)⟩,
   ⟨areaIndex (0,2,5),true,(55797/125000)⟩, ⟨areaIndex (0,2,4),true,(517019/1000000)⟩, ⟨areaIndex (5,8,9),true,(95279/500000)⟩,
   ⟨areaIndex (5,7,8),true,(173083/1000000)⟩, ⟨areaIndex (0,7,8),true,(71947/500000)⟩, ⟨areaIndex (0,1,8),true,(101977/500000)⟩,
   ⟨areaIndex (2,5,6),true,(40139/200000)⟩, ⟨areaIndex (0,1,4),true,(114199/500000)⟩, ⟨areaIndex (0,1,3),true,(248593/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 44,[216, 215, 25],⟨areaIndex (0,4,5),true,(371347/1000000)⟩⟩, .regular ⟨.polynomial 45,[67, 210, 16],⟨areaIndex (0,4,9),true,(259459/500000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 211, 59],⟨areaIndex (0,8,9),true,(356539/1000000)⟩⟩, .regular ⟨.polynomial 49,[75, 204, 32],⟨areaIndex (1,2,3),true,(356197/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[76, 23, 194],⟨areaIndex (1,2,4),true,(97177/250000)⟩⟩, .regular ⟨.polynomial 87,[32, 18, 186],⟨areaIndex (1,3,4),true,(188027/500000)⟩⟩,
   .regular ⟨.polynomial 51,[32, 18, 187],⟨areaIndex (2,3,4),true,(169649/500000)⟩⟩, .regular ⟨.polynomial 52,[185, 184, 13],⟨areaIndex (3,5,7),true,(359083/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[186, 184, 13],⟨areaIndex (3,5,9),true,(188279/500000)⟩⟩, .regular ⟨.polynomial 57,[5],⟨areaIndex (1,2,5),true,(356197/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[3],⟨areaIndex (2,4,5),false,(330351/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[178, 210, 226, 237, 22, 173],⟨areaIndex (0,3,6),false,(176331/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,6),false,(176331/500000)⟩, ⟨areaIndex (2,4,5),false,(330351/500000)⟩, ⟨areaIndex (1,2,5),true,(356197/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(188279/500000)⟩, ⟨areaIndex (3,5,7),true,(359083/1000000)⟩, ⟨areaIndex (2,3,4),true,(169649/500000)⟩,
   ⟨areaIndex (1,3,4),true,(188027/500000)⟩, ⟨areaIndex (1,2,4),true,(97177/250000)⟩, ⟨areaIndex (1,2,3),true,(356197/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(356539/1000000)⟩, ⟨areaIndex (0,4,9),true,(259459/500000)⟩, ⟨areaIndex (0,4,5),true,(371347/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[179, 211, 227, 238, 16, 7, 203],⟨areaIndex (2,4,6),true,(423461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,5, false⟩,[180, 212, 228, 239, 16, 3],⟨areaIndex (2,5,6),true,(105367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[181, 213, 229, 240, 32, 86, 203],⟨areaIndex (2,6,7),true,(56809/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,4, false⟩,[182, 214, 230, 241, 16, 9, 198],⟨areaIndex (3,4,6),true,(61359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[183, 215, 231, 242, 16, 52, 7],⟨areaIndex (3,6,9),true,(14771/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, false⟩,[184, 216, 232, 243, 16, 217],⟨areaIndex (4,5,6),true,(186603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[183, 208, 84, 36, 18, 210, 198],⟨areaIndex (3,7,9),true,(19863/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[184, 209, 85, 37, 16, 68, 192],⟨areaIndex (7,8,9),true,(130381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[182, 198, 76, 239, 31, 222],⟨areaIndex (1,3,8),true,(25857/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[183, 199, 77, 240, 83, 222, 41],⟨areaIndex (1,7,8),true,(57541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,3, false⟩,[182, 4, 237, 238, 23, 242],⟨areaIndex (0,3,6),true,(170897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,9, false⟩,[183, 5, 238, 239, 21, 235],⟨areaIndex (0,6,9),true,(95567/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(95567/500000)⟩, ⟨areaIndex (0,3,6),true,(170897/1000000)⟩, ⟨areaIndex (1,7,8),true,(57541/500000)⟩,
   ⟨areaIndex (1,3,8),true,(25857/250000)⟩, ⟨areaIndex (7,8,9),true,(130381/1000000)⟩, ⟨areaIndex (3,7,9),true,(19863/125000)⟩,
   ⟨areaIndex (4,5,6),true,(186603/1000000)⟩, ⟨areaIndex (3,6,9),true,(14771/40000)⟩, ⟨areaIndex (3,4,6),true,(61359/250000)⟩,
   ⟨areaIndex (2,6,7),true,(56809/500000)⟩, ⟨areaIndex (2,5,6),true,(105367/500000)⟩, ⟨areaIndex (2,4,6),true,(423461/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,5), 6,2,4, true⟩,[165, 76, 79, 239, 189, 13, 36],⟨areaIndex (2,4,6),false,(345059/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[182, 197, 234, 88, 39, 200, 198],⟨areaIndex (4,7,8),true,(104781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[182, 6, 235, 33, 254, 63, 230],⟨areaIndex (1,2,7),true,(31097/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[182, 56, 228, 0, 37, 31, 28],⟨areaIndex (0,4,7),true,(4627/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[183, 57, 229, 1, 36, 30, 247],⟨areaIndex (0,7,8),true,(156051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[184, 58, 230, 2, 45, 16, 13],⟨areaIndex (4,6,7),true,(243409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[182, 11, 226, 231, 256, 7, 6],⟨areaIndex (0,6,7),true,(3633/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[115, 23, 220, 60, 259, 42, 258],⟨areaIndex (0,1,7),true,(69257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[21, 152, 221, 222, 25, 79],⟨areaIndex (2,3,7),true,(73287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[22, 153, 222, 223, 117, 216],⟨areaIndex (3,5,7),false,(159643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[9, 4, 19, 224, 226, 214, 17],⟨areaIndex (3,7,9),true,(40213/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[180, 208, 211, 216, 255, 34, 247],⟨areaIndex (0,5,8),true,(491939/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(491939/1000000)⟩, ⟨areaIndex (3,7,9),true,(40213/250000)⟩, ⟨areaIndex (3,5,7),false,(159643/250000)⟩,
   ⟨areaIndex (2,3,7),true,(73287/500000)⟩, ⟨areaIndex (0,1,7),true,(69257/500000)⟩, ⟨areaIndex (0,6,7),true,(3633/31250)⟩,
   ⟨areaIndex (4,6,7),true,(243409/1000000)⟩, ⟨areaIndex (0,7,8),true,(156051/1000000)⟩, ⟨areaIndex (0,4,7),true,(4627/15625)⟩,
   ⟨areaIndex (1,2,7),true,(31097/250000)⟩, ⟨areaIndex (4,7,8),true,(104781/1000000)⟩, ⟨areaIndex (2,4,6),false,(345059/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,6, true⟩,[181, 209, 212, 217, 13, 252, 12],⟨areaIndex (0,6,8),true,(15737/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[182, 210, 213, 218, 4, 227, 222],⟨areaIndex (2,7,8),true,(103011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[183, 211, 214, 219, 165, 20, 62],⟨areaIndex (5,6,8),true,(122753/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 45, 216, 217, 86, 6],⟨areaIndex (2,3,8),true,(61793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 46, 217, 218, 232, 227, 225],⟨areaIndex (2,8,9),true,(15011/125000)⟩⟩, .regular ⟨.polynomial 61,[3, 218],⟨areaIndex (2,3,5),true,(702861/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[60, 59, 9],⟨areaIndex (0,2,3),true,(56317/125000)⟩⟩, .regular ⟨.polynomial 63,[61, 15, 233],⟨areaIndex (0,2,4),true,(106921/200000)⟩⟩,
   .regular ⟨.polynomial 64,[66, 259, 30],⟨areaIndex (0,2,5),true,(91283/200000)⟩⟩, .regular ⟨.polynomial 65,[63, 16, 7],⟨areaIndex (0,2,8),true,(404539/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[63, 255, 11],⟨areaIndex (0,3,9),true,(412337/1000000)⟩⟩, .regular ⟨.polynomial 67,[263, 262, 29],⟨areaIndex (0,4,5),true,(372603/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(372603/1000000)⟩, ⟨areaIndex (0,3,9),true,(412337/1000000)⟩, ⟨areaIndex (0,2,8),true,(404539/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(91283/200000)⟩, ⟨areaIndex (0,2,4),true,(106921/200000)⟩, ⟨areaIndex (0,2,3),true,(56317/125000)⟩,
   ⟨areaIndex (2,3,5),true,(702861/1000000)⟩, ⟨areaIndex (2,8,9),true,(15011/125000)⟩, ⟨areaIndex (2,3,8),true,(61793/500000)⟩,
   ⟨areaIndex (5,6,8),true,(122753/500000)⟩, ⟨areaIndex (2,7,8),true,(103011/1000000)⟩, ⟨areaIndex (0,6,8),true,(15737/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 68,[19, 257, 28],⟨areaIndex (0,8,9),true,(47429/125000)⟩⟩, .regular ⟨.polynomial 69,[22, 250, 16],⟨areaIndex (1,2,3),true,(181981/500000)⟩⟩,
   .regular ⟨.polynomial 70,[23, 69, 240],⟨areaIndex (1,2,4),true,(394047/1000000)⟩⟩, .regular ⟨.polynomial 71,[24, 29, 13],⟨areaIndex (1,2,8),true,(342481/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[31, 65, 233],⟨areaIndex (1,3,4),true,(189111/500000)⟩⟩, .regular ⟨.polynomial 72,[254, 249, 18],⟨areaIndex (1,3,9),true,(86713/250000)⟩⟩,
   .regular ⟨.polynomial 73,[14, 66, 235],⟨areaIndex (2,3,4),true,(340387/1000000)⟩⟩, .regular ⟨.polynomial 74,[245, 40, 25],⟨areaIndex (2,4,6),true,(450027/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[237, 233, 30],⟨areaIndex (3,4,7),true,(290781/1000000)⟩⟩, .regular ⟨.polynomial 4,[285, 269, 284, 80, 221],⟨areaIndex (0,1,9),true,(120491/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 247, 16, 248, 47],⟨areaIndex (2,3,7),true,(73423/500000)⟩⟩, .regular ⟨.polynomial 89,[278, 239, 12, 240, 222],⟨areaIndex (3,8,9),true,(93291/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(93291/1000000)⟩, ⟨areaIndex (2,3,7),true,(73423/500000)⟩, ⟨areaIndex (0,1,9),true,(120491/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(290781/1000000)⟩, ⟨areaIndex (2,4,6),true,(450027/1000000)⟩, ⟨areaIndex (2,3,4),true,(340387/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(86713/250000)⟩, ⟨areaIndex (1,3,4),true,(189111/500000)⟩, ⟨areaIndex (1,2,8),true,(342481/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(394047/1000000)⟩, ⟨areaIndex (1,2,3),true,(181981/500000)⟩, ⟨areaIndex (0,8,9),true,(47429/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 78,[18, 237, 1, 238, 26],⟨areaIndex (2,3,8),true,(123749/1000000)⟩⟩, .regular ⟨.polynomial 16,[13, 260, 276, 261, 228],⟨areaIndex (4,5,6),true,(46733/250000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 249, 274, 266, 213],⟨areaIndex (0,2,9),true,(25967/250000)⟩⟩, .regular ⟨.polynomial 20,[13, 278, 21, 289, 53, 40, 216],⟨areaIndex (0,2,6),true,(40419/250000)⟩⟩,
   .regular ⟨.polynomial 90,[247, 33, 56, 280, 7, 279, 52],⟨areaIndex (4,5,7),true,(12627/62500)⟩⟩, .regular ⟨.polynomial 80,[23, 33, 285, 38, 20, 266, 231],⟨areaIndex (1,5,7),true,(270543/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[129, 78, 37, 257, 30, 256, 231],⟨areaIndex (5,7,8),true,(181197/1000000)⟩⟩, .regular ⟨.polynomial 24,[14, 256, 10, 57, 268, 258, 151],⟨areaIndex (1,4,7),true,(6039/31250)⟩⟩,
   .regular ⟨.polynomial 25,[79, 257, 288, 41, 295, 9, 221],⟨areaIndex (0,2,7),true,(151907/1000000)⟩⟩, .regular ⟨.polynomial 28,[296, 34, 281, 270, 11, 61, 220],⟨areaIndex (0,3,7),true,(80783/500000)⟩⟩,
   .regular ⟨.polynomial 81,[298, 8, 60, 286, 297, 14, 234],⟨areaIndex (1,4,6),true,(226919/1000000)⟩⟩, .regular ⟨.polynomial 31,[62, 261, 258, 14, 263, 6, 155],⟨areaIndex (4,7,9),true,(37193/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(37193/250000)⟩, ⟨areaIndex (1,4,6),true,(226919/1000000)⟩, ⟨areaIndex (0,3,7),true,(80783/500000)⟩,
   ⟨areaIndex (0,2,7),true,(151907/1000000)⟩, ⟨areaIndex (1,4,7),true,(6039/31250)⟩, ⟨areaIndex (5,7,8),true,(181197/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(270543/1000000)⟩, ⟨areaIndex (4,5,7),true,(12627/62500)⟩, ⟨areaIndex (0,2,6),true,(40419/250000)⟩,
   ⟨areaIndex (0,2,9),true,(25967/250000)⟩, ⟨areaIndex (4,5,6),true,(46733/250000)⟩, ⟨areaIndex (2,3,8),true,(123749/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 32,[292, 245, 284, 253, 25, 247, 216],⟨areaIndex (0,4,8),true,(207523/1000000)⟩⟩, .regular ⟨.polynomial 82,[275, 246, 121, 254, 19, 248, 217],⟨areaIndex (1,4,8),true,(45549/250000)⟩⟩,
   .regular ⟨.polynomial 33,[32, 247, 261, 255, 266, 249, 218],⟨areaIndex (2,4,8),true,(61949/500000)⟩⟩, .regular ⟨.polynomial 34,[303, 202, 25, 290, 32, 274, 222],⟨areaIndex (0,1,3),true,(259633/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[304, 14, 25, 291, 32, 275, 223],⟨areaIndex (0,1,4),true,(243711/1000000)⟩⟩, .regular ⟨.polynomial 35,[305, 15, 26, 292, 33, 276, 245],⟨areaIndex (2,5,6),true,(214151/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[306, 39, 26, 293, 32, 277, 225],⟨areaIndex (0,1,8),true,(54207/250000)⟩⟩, .regular ⟨.polynomial 84,[262, 30, 31, 19, 299, 252, 242],⟨areaIndex (5,8,9),true,(195289/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[11, 52, 270],⟨areaIndex (0,2,4),true,(108207/200000)⟩⟩, .regular ⟨.polynomial 41,[17, 296, 3],⟨areaIndex (0,2,5),true,(468827/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 53, 44],⟨areaIndex (0,2,8),true,(410969/1000000)⟩⟩, .regular ⟨.polynomial 43,[302, 10, 264],⟨areaIndex (0,3,4),true,(393523/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(393523/1000000)⟩, ⟨areaIndex (0,2,8),true,(410969/1000000)⟩, ⟨areaIndex (0,2,5),true,(468827/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(108207/200000)⟩, ⟨areaIndex (5,8,9),true,(195289/1000000)⟩, ⟨areaIndex (0,1,8),true,(54207/250000)⟩,
   ⟨areaIndex (2,5,6),true,(214151/1000000)⟩, ⟨areaIndex (0,1,4),true,(243711/1000000)⟩, ⟨areaIndex (0,1,3),true,(259633/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(61949/500000)⟩, ⟨areaIndex (1,4,8),true,(45549/250000)⟩, ⟨areaIndex (0,4,8),true,(207523/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 86,[14, 293, 49],⟨areaIndex (0,3,9),true,(207709/500000)⟩⟩, .regular ⟨.polynomial 44,[301, 300, 23],⟨areaIndex (0,4,5),true,(93233/250000)⟩⟩,
   .regular ⟨.polynomial 45,[58, 295, 14],⟨areaIndex (0,4,9),true,(5379/10000)⟩⟩, .regular ⟨.polynomial 49,[60, 288, 28],⟨areaIndex (1,2,3),true,(182117/500000)⟩⟩,
   .regular ⟨.polynomial 50,[61, 20, 278],⟨areaIndex (1,2,4),true,(102659/250000)⟩⟩, .regular ⟨.polynomial 87,[68, 15, 270],⟨areaIndex (1,3,4),true,(5916/15625)⟩⟩,
   .regular ⟨.polynomial 51,[29, 15, 271],⟨areaIndex (2,3,4),true,(340647/1000000)⟩⟩, .regular ⟨.polynomial 92,[272, 31, 264],⟨areaIndex (3,4,9),true,(279291/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[270, 269, 25],⟨areaIndex (3,5,7),true,(367197/1000000)⟩⟩, .regular ⟨.polynomial 53,[271, 33, 13],⟨areaIndex (3,5,9),true,(19079/50000)⟩⟩,
   .support 93 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [37, 239] ⟨areaIndex (4,7,9),true,(74663/500000)⟩, .regular ⟨.polynomial 57,[7],⟨areaIndex (1,2,5),true,(182117/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(182117/500000)⟩, ⟨areaIndex (4,7,9),true,(74663/500000)⟩, ⟨areaIndex (3,5,9),true,(19079/50000)⟩,
   ⟨areaIndex (3,5,7),true,(367197/1000000)⟩, ⟨areaIndex (3,4,9),true,(279291/1000000)⟩, ⟨areaIndex (2,3,4),true,(340647/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(5916/15625)⟩, ⟨areaIndex (1,2,4),true,(102659/250000)⟩, ⟨areaIndex (1,2,3),true,(182117/500000)⟩,
   ⟨areaIndex (0,4,9),true,(5379/10000)⟩, ⟨areaIndex (0,4,5),true,(93233/250000)⟩, ⟨areaIndex (0,3,9),true,(207709/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 59,[5],⟨areaIndex (2,4,5),false,(659353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[264, 296, 312, 323, 21, 259],⟨areaIndex (0,3,6),false,(349763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,5, false⟩,[265, 297, 313, 324, 16, 2],⟨areaIndex (2,5,6),true,(218739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[266, 298, 314, 325, 30, 72, 288],⟨areaIndex (2,6,7),true,(116709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,4, false⟩,[267, 299, 315, 326, 16, 10, 283],⟨areaIndex (3,4,6),true,(123453/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[268, 300, 316, 327, 16, 47, 7],⟨areaIndex (3,6,9),true,(186987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, false⟩,[269, 301, 317, 328, 16, 302],⟨areaIndex (4,5,6),true,(187019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[268, 293, 75, 34, 18, 295, 11],⟨areaIndex (3,7,9),true,(80533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[269, 294, 76, 35, 55, 63, 277],⟨areaIndex (7,8,9),true,(33369/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[268, 286, 32, 324, 20, 13],⟨areaIndex (3,8,9),true,(46873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[268, 284, 70, 325, 30, 308],⟨areaIndex (1,3,8),true,(20919/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[269, 285, 71, 326, 75, 308, 41],⟨areaIndex (1,7,8),true,(116569/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(116569/1000000)⟩, ⟨areaIndex (1,3,8),true,(20919/200000)⟩, ⟨areaIndex (3,8,9),true,(46873/500000)⟩,
   ⟨areaIndex (7,8,9),true,(33369/250000)⟩, ⟨areaIndex (3,7,9),true,(80533/500000)⟩, ⟨areaIndex (4,5,6),true,(187019/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(186987/500000)⟩, ⟨areaIndex (3,4,6),true,(123453/500000)⟩, ⟨areaIndex (2,6,7),true,(116709/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(218739/1000000)⟩, ⟨areaIndex (0,3,6),false,(349763/1000000)⟩, ⟨areaIndex (2,4,5),false,(659353/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,0,3, false⟩,[268, 5, 323, 324, 24, 328],⟨areaIndex (0,3,6),true,(85687/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,9, false⟩,[269, 6, 324, 325, 22, 321],⟨areaIndex (0,6,9),true,(97063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[269, 15, 319, 82, 338, 21, 314],⟨areaIndex (1,2,7),true,(126563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,2,4, true⟩,[252, 72, 74, 326, 276, 14, 36],⟨areaIndex (2,4,6),false,(689241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[269, 284, 321, 175, 39, 287, 285],⟨areaIndex (4,7,8),true,(105101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[268, 54, 314, 2, 36, 32, 29],⟨areaIndex (0,4,7),true,(155437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[269, 55, 315, 3, 35, 31, 333],⟨areaIndex (0,7,8),true,(16181/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[270, 56, 316, 4, 44, 59, 14],⟨areaIndex (4,6,7),true,(260461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[268, 12, 312, 317, 342, 7, 6],⟨areaIndex (0,6,7),true,(58357/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[20, 52, 306, 307, 345, 40, 344],⟨areaIndex (0,1,7),true,(35123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[21, 53, 307, 308, 27, 76],⟨areaIndex (2,3,7),true,(9199/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[22, 54, 308, 309, 203, 302],⟨areaIndex (3,5,7),false,(638023/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(638023/1000000)⟩, ⟨areaIndex (2,3,7),true,(9199/62500)⟩, ⟨areaIndex (0,1,7),true,(35123/250000)⟩,
   ⟨areaIndex (0,6,7),true,(58357/500000)⟩, ⟨areaIndex (4,6,7),true,(260461/1000000)⟩, ⟨areaIndex (0,7,8),true,(16181/100000)⟩,
   ⟨areaIndex (0,4,7),true,(155437/500000)⟩, ⟨areaIndex (4,7,8),true,(105101/1000000)⟩, ⟨areaIndex (2,4,6),false,(689241/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(126563/1000000)⟩, ⟨areaIndex (0,6,9),true,(97063/500000)⟩, ⟨areaIndex (0,3,6),true,(85687/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[8, 4, 20, 310, 312, 28, 18],⟨areaIndex (3,7,9),true,(20307/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[266, 294, 15, 302, 341, 35, 333],⟨areaIndex (0,5,8),true,(123233/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,6, true⟩,[267, 295, 16, 303, 13, 338, 12],⟨areaIndex (0,6,8),true,(7909/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[268, 296, 17, 304, 4, 313, 308],⟨areaIndex (2,7,8),true,(33/320)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[269, 297, 18, 305, 251, 21, 148],⟨areaIndex (5,6,8),true,(122883/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 58, 302, 303, 83, 6],⟨areaIndex (2,3,8),true,(1936/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 59, 303, 304, 318, 313, 311],⟨areaIndex (2,8,9),true,(120111/1000000)⟩⟩, .regular ⟨.polynomial 61,[3, 304],⟨areaIndex (2,3,5),true,(28119/40000)⟩⟩,
   .regular ⟨.polynomial 62,[59, 58, 9],⟨areaIndex (0,2,3),true,(460657/1000000)⟩⟩, .regular ⟨.polynomial 63,[60, 15, 319],⟨areaIndex (0,2,4),true,(555781/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[66, 345, 31],⟨areaIndex (0,2,5),true,(94683/200000)⟩⟩, .regular ⟨.polynomial 65,[62, 16, 7],⟨areaIndex (0,2,8),true,(208421/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(208421/500000)⟩, ⟨areaIndex (0,2,5),true,(94683/200000)⟩, ⟨areaIndex (0,2,4),true,(555781/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(460657/1000000)⟩, ⟨areaIndex (2,3,5),true,(28119/40000)⟩, ⟨areaIndex (2,8,9),true,(120111/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(1936/15625)⟩, ⟨areaIndex (5,6,8),true,(122883/500000)⟩, ⟨areaIndex (2,7,8),true,(33/320)⟩,
   ⟨areaIndex (0,6,8),true,(7909/62500)⟩, ⟨areaIndex (0,5,8),true,(123233/250000)⟩, ⟨areaIndex (3,7,9),true,(20307/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 66,[62, 341, 11],⟨areaIndex (0,3,9),true,(208511/500000)⟩⟩, .regular ⟨.polynomial 67,[349, 348, 30],⟨areaIndex (0,4,5),true,(373019/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[19, 343, 29],⟨areaIndex (0,8,9),true,(194143/500000)⟩⟩, .regular ⟨.polynomial 69,[24, 336, 16],⟨areaIndex (1,2,3),true,(366747/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[25, 68, 326],⟨areaIndex (1,2,4),true,(412811/1000000)⟩⟩, .regular ⟨.polynomial 71,[26, 29, 13],⟨areaIndex (1,2,8),true,(346257/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[31, 64, 319],⟨areaIndex (1,3,4),true,(379791/1000000)⟩⟩, .regular ⟨.polynomial 72,[340, 335, 18],⟨areaIndex (1,3,9),true,(43557/125000)⟩⟩,
   .regular ⟨.polynomial 73,[14, 65, 321],⟨areaIndex (2,3,4),true,(170401/500000)⟩⟩, .regular ⟨.polynomial 74,[331, 41, 25],⟨areaIndex (2,4,6),true,(47017/100000)⟩⟩,
   .regular ⟨.polynomial 75,[323, 319, 29],⟨areaIndex (3,4,7),true,(291101/1000000)⟩⟩, .regular ⟨.polynomial 94,[324, 37, 316],⟨areaIndex (3,4,9),true,(139873/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(139873/500000)⟩, ⟨areaIndex (3,4,7),true,(291101/1000000)⟩, ⟨areaIndex (2,4,6),true,(47017/100000)⟩,
   ⟨areaIndex (2,3,4),true,(170401/500000)⟩, ⟨areaIndex (1,3,9),true,(43557/125000)⟩, ⟨areaIndex (1,3,4),true,(379791/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(346257/1000000)⟩, ⟨areaIndex (1,2,4),true,(412811/1000000)⟩, ⟨areaIndex (1,2,3),true,(366747/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(194143/500000)⟩, ⟨areaIndex (0,4,5),true,(373019/1000000)⟩, ⟨areaIndex (0,3,9),true,(208511/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 95,[322, 38, 64],⟨areaIndex (3,5,9),true,(76407/200000)⟩⟩, .regular ⟨.polynomial 4,[373, 357, 372, 82, 309],⟨areaIndex (0,1,9),true,(120531/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 335, 18, 336, 49],⟨areaIndex (2,3,7),true,(147221/1000000)⟩⟩, .regular ⟨.polynomial 89,[366, 3, 14, 328, 310],⟨areaIndex (3,8,9),true,(94023/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[20, 325, 1, 326, 28],⟨areaIndex (2,3,8),true,(61963/500000)⟩⟩, .regular ⟨.polynomial 16,[15, 348, 364, 349, 316],⟨areaIndex (4,5,6),true,(93521/500000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 337, 362, 354, 301],⟨areaIndex (0,2,9),true,(2597/25000)⟩⟩, .regular ⟨.polynomial 20,[15, 366, 23, 377, 55, 42, 304],⟨areaIndex (0,2,6),true,(163511/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[335, 35, 59, 368, 9, 367, 54],⟨areaIndex (4,5,7),true,(206071/1000000)⟩⟩, .regular ⟨.polynomial 80,[25, 35, 373, 42, 22, 354, 319],⟨areaIndex (1,5,7),true,(275923/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[217, 79, 39, 345, 32, 344, 319],⟨areaIndex (5,7,8),true,(18399/100000)⟩⟩, .regular ⟨.polynomial 24,[16, 344, 12, 59, 356, 346, 239],⟨areaIndex (1,4,7),true,(98057/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(98057/500000)⟩, ⟨areaIndex (5,7,8),true,(18399/100000)⟩, ⟨areaIndex (1,5,7),true,(275923/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(206071/1000000)⟩, ⟨areaIndex (0,2,6),true,(163511/1000000)⟩, ⟨areaIndex (0,2,9),true,(2597/25000)⟩,
   ⟨areaIndex (4,5,6),true,(93521/500000)⟩, ⟨areaIndex (2,3,8),true,(61963/500000)⟩, ⟨areaIndex (3,8,9),true,(94023/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(147221/1000000)⟩, ⟨areaIndex (0,1,9),true,(120531/1000000)⟩, ⟨areaIndex (3,5,9),true,(76407/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 25,[80, 345, 376, 45, 383, 9, 309],⟨areaIndex (0,2,7),true,(77287/500000)⟩⟩, .regular ⟨.polynomial 28,[384, 36, 369, 358, 11, 64, 308],⟨areaIndex (0,3,7),true,(16309/100000)⟩⟩,
   .regular ⟨.polynomial 81,[386, 8, 62, 374, 385, 16, 322],⟨areaIndex (1,4,6),true,(117569/500000)⟩⟩, .regular ⟨.polynomial 31,[14, 349, 346, 16, 351, 6, 243],⟨areaIndex (4,7,9),true,(74923/500000)⟩⟩,
   .regular ⟨.polynomial 32,[380, 333, 372, 341, 27, 335, 304],⟨areaIndex (0,4,8),true,(208063/1000000)⟩⟩, .regular ⟨.polynomial 82,[363, 334, 209, 342, 21, 336, 305],⟨areaIndex (1,4,8),true,(182381/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[34, 335, 349, 343, 354, 337, 306],⟨areaIndex (2,4,8),true,(123911/1000000)⟩⟩, .regular ⟨.polynomial 34,[391, 290, 27, 378, 34, 362, 310],⟨areaIndex (0,1,3),true,(262453/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[392, 14, 27, 379, 34, 363, 311],⟨areaIndex (0,1,4),true,(252461/1000000)⟩⟩, .regular ⟨.polynomial 35,[393, 15, 28, 380, 35, 364, 333],⟨areaIndex (2,5,6),true,(2773/12500)⟩⟩,
   .regular ⟨.polynomial 36,[394, 41, 28, 381, 34, 365, 313],⟨areaIndex (0,1,8),true,(220397/1000000)⟩⟩, .regular ⟨.polynomial 84,[350, 32, 33, 19, 387, 340, 330],⟨areaIndex (5,8,9),true,(24617/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(24617/125000)⟩, ⟨areaIndex (0,1,8),true,(220397/1000000)⟩, ⟨areaIndex (2,5,6),true,(2773/12500)⟩,
   ⟨areaIndex (0,1,4),true,(252461/1000000)⟩, ⟨areaIndex (0,1,3),true,(262453/1000000)⟩, ⟨areaIndex (2,4,8),true,(123911/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(182381/1000000)⟩, ⟨areaIndex (0,4,8),true,(208063/1000000)⟩, ⟨areaIndex (4,7,9),true,(74923/500000)⟩,
   ⟨areaIndex (1,4,6),true,(117569/500000)⟩, ⟨areaIndex (0,3,7),true,(16309/100000)⟩, ⟨areaIndex (0,2,7),true,(77287/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 85,[11, 54, 358],⟨areaIndex (0,2,4),true,(34903/62500)⟩⟩, .regular ⟨.polynomial 41,[17, 384, 3],⟨areaIndex (0,2,5),true,(478351/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 55, 46],⟨areaIndex (0,2,8),true,(419509/1000000)⟩⟩, .regular ⟨.polynomial 43,[390, 10, 352],⟨areaIndex (0,3,4),true,(394063/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[14, 381, 51],⟨areaIndex (0,3,9),true,(209273/500000)⟩⟩, .regular ⟨.polynomial 44,[389, 388, 23],⟨areaIndex (0,4,5),true,(186521/500000)⟩⟩,
   .regular ⟨.polynomial 45,[60, 383, 14],⟨areaIndex (0,4,9),true,(13843/25000)⟩⟩, .regular ⟨.polynomial 49,[64, 376, 28],⟨areaIndex (1,2,3),true,(5731/15625)⟩⟩,
   .regular ⟨.polynomial 50,[65, 20, 366],⟨areaIndex (1,2,4),true,(415677/1000000)⟩⟩, .regular ⟨.polynomial 87,[70, 15, 358],⟨areaIndex (1,3,4),true,(47497/125000)⟩⟩,
   .regular ⟨.polynomial 51,[29, 15, 359],⟨areaIndex (2,3,4),true,(340837/1000000)⟩⟩, .regular ⟨.polynomial 92,[360, 31, 352],⟨areaIndex (3,4,9),true,(280023/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(280023/1000000)⟩, ⟨areaIndex (2,3,4),true,(340837/1000000)⟩, ⟨areaIndex (1,3,4),true,(47497/125000)⟩,
   ⟨areaIndex (1,2,4),true,(415677/1000000)⟩, ⟨areaIndex (1,2,3),true,(5731/15625)⟩, ⟨areaIndex (0,4,9),true,(13843/25000)⟩,
   ⟨areaIndex (0,4,5),true,(186521/500000)⟩, ⟨areaIndex (0,3,9),true,(209273/500000)⟩, ⟨areaIndex (0,3,4),true,(394063/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(419509/1000000)⟩, ⟨areaIndex (0,2,5),true,(478351/1000000)⟩, ⟨areaIndex (0,2,4),true,(34903/62500)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 52,[358, 357, 25],⟨areaIndex (3,5,7),true,(36999/100000)⟩⟩, .regular ⟨.polynomial 53,[359, 33, 13],⟨areaIndex (3,5,9),true,(383959/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[6],⟨areaIndex (1,2,5),true,(5731/15625)⟩⟩, .regular ⟨.polynomial 59,[4],⟨areaIndex (2,4,5),false,(659163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[351, 383, 399, 410, 20, 346],⟨areaIndex (0,3,6),false,(349023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,5, false⟩,[352, 384, 400, 411, 15, 2],⟨areaIndex (2,5,6),true,(22191/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[353, 385, 401, 412, 29, 75, 375],⟨areaIndex (2,6,7),true,(5899/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,4, false⟩,[354, 386, 402, 413, 15, 9, 370],⟨areaIndex (3,4,6),true,(247403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[355, 387, 403, 414, 15, 48, 6],⟨areaIndex (3,6,9),true,(376181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, false⟩,[356, 388, 404, 415, 15, 389],⟨areaIndex (4,5,6),true,(23381/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[355, 380, 76, 33, 55, 63, 363],⟨areaIndex (7,8,9),true,(134913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[354, 372, 30, 410, 18, 11],⟨areaIndex (3,8,9),true,(47133/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(47133/500000)⟩, ⟨areaIndex (7,8,9),true,(134913/1000000)⟩, ⟨areaIndex (4,5,6),true,(23381/125000)⟩,
   ⟨areaIndex (3,6,9),true,(376181/1000000)⟩, ⟨areaIndex (3,4,6),true,(247403/1000000)⟩, ⟨areaIndex (2,6,7),true,(5899/50000)⟩,
   ⟨areaIndex (2,5,6),true,(22191/100000)⟩, ⟨areaIndex (0,3,6),false,(349023/1000000)⟩, ⟨areaIndex (2,4,5),false,(659163/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(5731/15625)⟩, ⟨areaIndex (3,5,9),true,(383959/1000000)⟩, ⟨areaIndex (3,5,7),true,(36999/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[354, 370, 70, 411, 28, 394],⟨areaIndex (1,3,8),true,(104893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[355, 371, 71, 412, 75, 394, 39],⟨areaIndex (1,7,8),true,(58673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,3, false⟩,[354, 4, 409, 410, 22, 414],⟨areaIndex (0,3,6),true,(171459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,9, false⟩,[355, 5, 410, 411, 20, 407],⟨areaIndex (0,6,9),true,(196619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[355, 36, 405, 82, 424, 19, 400],⟨areaIndex (1,2,7),true,(25419/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,2,4, true⟩,[338, 72, 74, 412, 362, 13, 34],⟨areaIndex (2,4,6),false,(689021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[355, 370, 407, 261, 37, 373, 371],⟨areaIndex (4,7,8),true,(52579/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[354, 52, 400, 2, 34, 30, 27],⟨areaIndex (0,4,7),true,(319397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[355, 53, 401, 3, 33, 29, 419],⟨areaIndex (0,7,8),true,(163779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[356, 54, 402, 4, 42, 59, 13],⟨areaIndex (4,6,7),true,(268879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[354, 81, 398, 403, 428, 7, 6],⟨areaIndex (0,6,7),true,(58527/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[19, 50, 392, 393, 431, 38, 430],⟨areaIndex (0,1,7),true,(7087/50000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(7087/50000)⟩, ⟨areaIndex (0,6,7),true,(58527/500000)⟩, ⟨areaIndex (4,6,7),true,(268879/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(163779/1000000)⟩, ⟨areaIndex (0,4,7),true,(319397/1000000)⟩, ⟨areaIndex (4,7,8),true,(52579/500000)⟩,
   ⟨areaIndex (2,4,6),false,(689021/1000000)⟩, ⟨areaIndex (1,2,7),true,(25419/200000)⟩, ⟨areaIndex (0,6,9),true,(196619/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(171459/1000000)⟩, ⟨areaIndex (1,7,8),true,(58673/500000)⟩, ⟨areaIndex (1,3,8),true,(104893/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[20, 51, 393, 394, 25, 76],⟨areaIndex (2,3,7),true,(147269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[21, 52, 394, 395, 289, 388],⟨areaIndex (3,5,7),false,(318973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[8, 4, 19, 396, 398, 26, 17],⟨areaIndex (3,7,9),true,(32649/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[352, 380, 15, 388, 427, 33, 419],⟨areaIndex (0,5,8),true,(493001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,6, true⟩,[353, 381, 16, 389, 13, 424, 12],⟨areaIndex (0,6,8),true,(63513/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[354, 382, 17, 390, 4, 399, 394],⟨areaIndex (2,7,8),true,(103141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[355, 383, 18, 391, 337, 20, 234],⟨areaIndex (5,6,8),true,(49157/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 56, 388, 389, 83, 6],⟨areaIndex (2,3,8),true,(30987/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 57, 389, 390, 404, 399, 397],⟨areaIndex (2,8,9),true,(24023/200000)⟩⟩, .regular ⟨.polynomial 61,[3, 390],⟨areaIndex (2,3,5),true,(702991/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[57, 56, 9],⟨areaIndex (0,2,3),true,(464933/1000000)⟩⟩, .regular ⟨.polynomial 63,[58, 15, 405],⟨areaIndex (0,2,4),true,(566971/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(566971/1000000)⟩, ⟨areaIndex (0,2,3),true,(464933/1000000)⟩, ⟨areaIndex (2,3,5),true,(702991/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(24023/200000)⟩, ⟨areaIndex (2,3,8),true,(30987/250000)⟩, ⟨areaIndex (5,6,8),true,(49157/200000)⟩,
   ⟨areaIndex (2,7,8),true,(103141/1000000)⟩, ⟨areaIndex (0,6,8),true,(63513/500000)⟩, ⟨areaIndex (0,5,8),true,(493001/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(32649/200000)⟩, ⟨areaIndex (3,5,7),false,(318973/500000)⟩, ⟨areaIndex (2,3,7),true,(147269/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 64,[64, 431, 30],⟨areaIndex (0,2,5),true,(478421/1000000)⟩⟩, .regular ⟨.polynomial 65,[60, 16, 7],⟨areaIndex (0,2,8),true,(210747/500000)⟩⟩,
   .regular ⟨.polynomial 66,[60, 427, 11],⟨areaIndex (0,3,9),true,(83867/200000)⟩⟩, .regular ⟨.polynomial 67,[435, 434, 29],⟨areaIndex (0,4,5),true,(46631/125000)⟩⟩,
   .regular ⟨.polynomial 68,[19, 429, 29],⟨areaIndex (0,8,9),true,(97923/250000)⟩⟩, .regular ⟨.polynomial 69,[24, 422, 16],⟨areaIndex (1,2,3),true,(91841/250000)⟩⟩,
   .regular ⟨.polynomial 70,[25, 66, 412],⟨areaIndex (1,2,4),true,(416209/1000000)⟩⟩, .regular ⟨.polynomial 71,[26, 29, 13],⟨areaIndex (1,2,8),true,(173791/500000)⟩⟩,
   .regular ⟨.polynomial 88,[31, 62, 405],⟨areaIndex (1,3,4),true,(190137/500000)⟩⟩, .regular ⟨.polynomial 72,[426, 421, 18],⟨areaIndex (1,3,9),true,(69849/200000)⟩⟩,
   .regular ⟨.polynomial 73,[14, 63, 407],⟨areaIndex (2,3,4),true,(340859/1000000)⟩⟩, .regular ⟨.polynomial 74,[417, 40, 25],⟨areaIndex (2,4,6),true,(479859/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(479859/1000000)⟩, ⟨areaIndex (2,3,4),true,(340859/1000000)⟩, ⟨areaIndex (1,3,9),true,(69849/200000)⟩,
   ⟨areaIndex (1,3,4),true,(190137/500000)⟩, ⟨areaIndex (1,2,8),true,(173791/500000)⟩, ⟨areaIndex (1,2,4),true,(416209/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(91841/250000)⟩, ⟨areaIndex (0,8,9),true,(97923/250000)⟩, ⟨areaIndex (0,4,5),true,(46631/125000)⟩,
   ⟨areaIndex (0,3,9),true,(83867/200000)⟩, ⟨areaIndex (0,2,8),true,(210747/500000)⟩, ⟨areaIndex (0,2,5),true,(478421/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 75,[409, 405, 29],⟨areaIndex (3,4,7),true,(145579/500000)⟩⟩, .regular ⟨.polynomial 94,[410, 37, 402],⟨areaIndex (3,4,9),true,(140133/500000)⟩⟩,
   .regular ⟨.polynomial 95,[408, 38, 62],⟨areaIndex (3,5,9),true,(192101/500000)⟩⟩, .regular ⟨.polynomial 4,[459, 443, 458, 80, 395],⟨areaIndex (0,1,9),true,(24107/200000)⟩⟩,
   .regular ⟨.polynomial 96,[16, 447, 15, 448, 392],⟨areaIndex (0,2,6),true,(32947/200000)⟩⟩, .regular ⟨.polynomial 8,[6, 422, 19, 423, 49],⟨areaIndex (2,3,7),true,(73637/500000)⟩⟩,
   .regular ⟨.polynomial 89,[453, 4, 15, 415, 397],⟨areaIndex (3,8,9),true,(47203/500000)⟩⟩, .regular ⟨.polynomial 78,[21, 412, 1, 413, 29],⟨areaIndex (2,3,8),true,(123951/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[19, 435, 451, 53, 403],⟨areaIndex (2,5,6),true,(27741/125000)⟩⟩, .regular ⟨.polynomial 98,[453, 0, 452, 9, 319],⟨areaIndex (4,5,6),true,(94857/500000)⟩⟩,
   .regular ⟨.polynomial 90,[421, 35, 57, 454, 9, 453, 53],⟨areaIndex (4,5,7),true,(103679/500000)⟩⟩, .regular ⟨.polynomial 80,[25, 35, 459, 42, 22, 440, 405],⟨areaIndex (1,5,7),true,(138987/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(138987/500000)⟩, ⟨areaIndex (4,5,7),true,(103679/500000)⟩, ⟨areaIndex (4,5,6),true,(94857/500000)⟩,
   ⟨areaIndex (2,5,6),true,(27741/125000)⟩, ⟨areaIndex (2,3,8),true,(123951/1000000)⟩, ⟨areaIndex (3,8,9),true,(47203/500000)⟩,
   ⟨areaIndex (2,3,7),true,(73637/500000)⟩, ⟨areaIndex (0,2,6),true,(32947/200000)⟩, ⟨areaIndex (0,1,9),true,(24107/200000)⟩,
   ⟨areaIndex (3,5,9),true,(192101/500000)⟩, ⟨areaIndex (3,4,9),true,(140133/500000)⟩, ⟨areaIndex (3,4,7),true,(145579/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 91,[303, 77, 39, 431, 32, 430, 405],⟨areaIndex (5,7,8),true,(184907/1000000)⟩⟩, .regular ⟨.polynomial 24,[16, 430, 12, 58, 442, 432, 325],⟨areaIndex (1,4,7),true,(39401/200000)⟩⟩,
   .regular ⟨.polynomial 25,[78, 431, 462, 45, 469, 8, 395],⟨areaIndex (0,2,7),true,(155227/1000000)⟩⟩, .regular ⟨.polynomial 28,[470, 36, 455, 444, 11, 62, 394],⟨areaIndex (0,3,7),true,(163681/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[472, 6, 61, 460, 471, 16, 408],⟨areaIndex (1,4,6),true,(14953/62500)⟩⟩, .regular ⟨.polynomial 31,[14, 435, 432, 16, 437, 6, 329],⟨areaIndex (4,7,9),true,(75109/500000)⟩⟩,
   .regular ⟨.polynomial 32,[466, 419, 458, 427, 27, 421, 390],⟨areaIndex (0,4,8),true,(20833/100000)⟩⟩, .regular ⟨.polynomial 82,[449, 420, 295, 428, 21, 422, 391],⟨areaIndex (1,4,8),true,(22809/125000)⟩⟩,
   .regular ⟨.polynomial 33,[34, 421, 435, 429, 440, 423, 392],⟨areaIndex (2,4,8),true,(123913/1000000)⟩⟩, .regular ⟨.polynomial 34,[477, 376, 27, 464, 34, 448, 396],⟨areaIndex (0,1,3),true,(131761/500000)⟩⟩,
   .regular ⟨.polynomial 35,[478, 12, 27, 465, 34, 449, 397],⟨areaIndex (0,1,4),true,(256231/1000000)⟩⟩, .regular ⟨.polynomial 35,[479, 13, 28, 466, 35, 450, 419],⟨areaIndex (2,5,6),true,(225153/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(225153/1000000)⟩, ⟨areaIndex (0,1,4),true,(256231/1000000)⟩, ⟨areaIndex (0,1,3),true,(131761/500000)⟩,
   ⟨areaIndex (2,4,8),true,(123913/1000000)⟩, ⟨areaIndex (1,4,8),true,(22809/125000)⟩, ⟨areaIndex (0,4,8),true,(20833/100000)⟩,
   ⟨areaIndex (4,7,9),true,(75109/500000)⟩, ⟨areaIndex (1,4,6),true,(14953/62500)⟩, ⟨areaIndex (0,3,7),true,(163681/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(155227/1000000)⟩, ⟨areaIndex (1,4,7),true,(39401/200000)⟩, ⟨areaIndex (5,7,8),true,(184907/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 36,[480, 41, 28, 467, 34, 451, 399],⟨areaIndex (0,1,8),true,(221707/1000000)⟩⟩, .regular ⟨.polynomial 84,[436, 32, 33, 18, 473, 426, 416],⟨areaIndex (5,8,9),true,(197607/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[11, 54, 444],⟨areaIndex (0,2,4),true,(70953/125000)⟩⟩, .regular ⟨.polynomial 41,[22, 470, 3],⟨areaIndex (0,2,5),true,(60361/125000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 55, 46],⟨areaIndex (0,2,8),true,(422147/1000000)⟩⟩, .regular ⟨.polynomial 43,[476, 10, 438],⟨areaIndex (0,3,4),true,(39433/100000)⟩⟩,
   .regular ⟨.polynomial 86,[14, 467, 51],⟨areaIndex (0,3,9),true,(209963/500000)⟩⟩, .regular ⟨.polynomial 44,[475, 474, 21],⟨areaIndex (0,4,5),true,(187857/500000)⟩⟩,
   .regular ⟨.polynomial 45,[60, 469, 14],⟨areaIndex (0,4,9),true,(112523/200000)⟩⟩, .regular ⟨.polynomial 49,[64, 462, 27],⟨areaIndex (1,2,3),true,(367369/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[65, 20, 452],⟨areaIndex (1,2,4),true,(4171/10000)⟩⟩, .regular ⟨.polynomial 87,[70, 15, 444],⟨areaIndex (1,3,4),true,(76073/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(76073/200000)⟩, ⟨areaIndex (1,2,4),true,(4171/10000)⟩, ⟨areaIndex (1,2,3),true,(367369/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(112523/200000)⟩, ⟨areaIndex (0,4,5),true,(187857/500000)⟩, ⟨areaIndex (0,3,9),true,(209963/500000)⟩,
   ⟨areaIndex (0,3,4),true,(39433/100000)⟩, ⟨areaIndex (0,2,8),true,(422147/1000000)⟩, ⟨areaIndex (0,2,5),true,(60361/125000)⟩,
   ⟨areaIndex (0,2,4),true,(70953/125000)⟩, ⟨areaIndex (5,8,9),true,(197607/1000000)⟩, ⟨areaIndex (0,1,8),true,(221707/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 51,[28, 15, 445],⟨areaIndex (2,3,4),true,(5326/15625)⟩⟩, .regular ⟨.polynomial 99,[455, 454, 26],⟨areaIndex (2,4,5),true,(196679/500000)⟩⟩,
   .regular ⟨.polynomial 92,[447, 31, 439],⟨areaIndex (3,4,9),true,(140203/500000)⟩⟩, .regular ⟨.polynomial 52,[445, 444, 26],⟨areaIndex (3,5,7),true,(370907/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[446, 33, 14],⟨areaIndex (3,5,9),true,(385013/1000000)⟩⟩, .regular ⟨.polynomial 57,[7],⟨areaIndex (1,2,5),true,(367369/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[5],⟨areaIndex (2,4,5),false,(10299/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[438, 470, 486, 497, 21, 433],⟨areaIndex (0,3,6),false,(174371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[439, 471, 487, 498, 29, 75, 461],⟨areaIndex (2,6,7),true,(118291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,4, false⟩,[440, 472, 488, 499, 15, 9, 456],⟨areaIndex (3,4,6),true,(9903/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[441, 473, 489, 500, 15, 48, 5],⟨areaIndex (3,6,9),true,(75439/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[440, 465, 75, 32, 54, 62, 448],⟨areaIndex (7,8,9),true,(67777/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(67777/500000)⟩, ⟨areaIndex (3,6,9),true,(75439/200000)⟩, ⟨areaIndex (3,4,6),true,(9903/40000)⟩,
   ⟨areaIndex (2,6,7),true,(118291/1000000)⟩, ⟨areaIndex (0,3,6),false,(174371/500000)⟩, ⟨areaIndex (2,4,5),false,(10299/15625)⟩,
   ⟨areaIndex (1,2,5),true,(367369/1000000)⟩, ⟨areaIndex (3,5,9),true,(385013/1000000)⟩, ⟨areaIndex (3,5,7),true,(370907/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(140203/500000)⟩, ⟨areaIndex (2,4,5),true,(196679/500000)⟩, ⟨areaIndex (2,3,4),true,(5326/15625)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[439, 457, 29, 495, 17, 9],⟨areaIndex (3,8,9),true,(11813/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[439, 455, 69, 496, 27, 479],⟨areaIndex (1,3,8),true,(52503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[440, 456, 70, 497, 74, 479, 38],⟨areaIndex (1,7,8),true,(23539/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[439, 41, 494, 495, 24, 23],⟨areaIndex (0,2,6),true,(82771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,3, false⟩,[440, 42, 495, 496, 22, 500],⟨areaIndex (0,3,6),true,(85751/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,9, false⟩,[441, 43, 496, 497, 20, 493],⟨areaIndex (0,6,9),true,(9901/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[441, 36, 491, 82, 510, 19, 486],⟨areaIndex (1,2,7),true,(63623/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,2,4, true⟩,[424, 72, 74, 498, 448, 12, 34],⟨areaIndex (2,4,6),false,(688879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[441, 456, 493, 347, 37, 459, 457],⟨areaIndex (4,7,8),true,(52593/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[440, 51, 486, 2, 34, 30, 27],⟨areaIndex (0,4,7),true,(4041/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[441, 52, 487, 3, 33, 29, 505],⟨areaIndex (0,7,8),true,(8221/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[442, 53, 488, 4, 42, 59, 13],⟨areaIndex (4,6,7),true,(136509/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(136509/500000)⟩, ⟨areaIndex (0,7,8),true,(8221/50000)⟩, ⟨areaIndex (0,4,7),true,(4041/12500)⟩,
   ⟨areaIndex (4,7,8),true,(52593/500000)⟩, ⟨areaIndex (2,4,6),false,(688879/1000000)⟩, ⟨areaIndex (1,2,7),true,(63623/500000)⟩,
   ⟨areaIndex (0,6,9),true,(9901/50000)⟩, ⟨areaIndex (0,3,6),true,(85751/500000)⟩, ⟨areaIndex (0,2,6),true,(82771/500000)⟩,
   ⟨areaIndex (1,7,8),true,(23539/200000)⟩, ⟨areaIndex (1,3,8),true,(52503/500000)⟩, ⟨areaIndex (3,8,9),true,(11813/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[440, 81, 484, 489, 514, 7, 6],⟨areaIndex (0,6,7),true,(23449/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[18, 50, 478, 479, 517, 38, 516],⟨areaIndex (0,1,7),true,(71137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[19, 51, 479, 480, 25, 76],⟨areaIndex (2,3,7),true,(147281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[20, 52, 480, 481, 375, 474],⟨areaIndex (3,5,7),false,(127587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[8, 4, 19, 482, 484, 25, 17],⟨areaIndex (3,7,9),true,(163547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[438, 466, 16, 474, 513, 33, 505],⟨areaIndex (0,5,8),true,(247337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,6, true⟩,[439, 467, 17, 475, 13, 510, 12],⟨areaIndex (0,6,8),true,(1989/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[440, 468, 18, 476, 4, 485, 480],⟨areaIndex (2,7,8),true,(103143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[441, 469, 19, 477, 423, 58, 320],⟨areaIndex (5,6,8),true,(123727/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 56, 474, 475, 83, 6],⟨areaIndex (2,3,8),true,(24791/200000)⟩⟩,
   .regular ⟨.polynomial 61,[2, 475],⟨areaIndex (2,3,5),true,(702993/1000000)⟩⟩, .regular ⟨.polynomial 62,[56, 55, 8],⟨areaIndex (0,2,3),true,(466189/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(466189/1000000)⟩, ⟨areaIndex (2,3,5),true,(702993/1000000)⟩, ⟨areaIndex (2,3,8),true,(24791/200000)⟩,
   ⟨areaIndex (5,6,8),true,(123727/500000)⟩, ⟨areaIndex (2,7,8),true,(103143/1000000)⟩, ⟨areaIndex (0,6,8),true,(1989/15625)⟩,
   ⟨areaIndex (0,5,8),true,(247337/500000)⟩, ⟨areaIndex (3,7,9),true,(163547/1000000)⟩, ⟨areaIndex (3,5,7),false,(127587/200000)⟩,
   ⟨areaIndex (2,3,7),true,(147281/1000000)⟩, ⟨areaIndex (0,1,7),true,(71137/500000)⟩, ⟨areaIndex (0,6,7),true,(23449/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 63,[57, 14, 490],⟨areaIndex (0,2,4),true,(571507/1000000)⟩⟩, .regular ⟨.polynomial 64,[21, 516, 49],⟨areaIndex (0,2,5),true,(96739/200000)⟩⟩,
   .regular ⟨.polynomial 65,[59, 15, 6],⟨areaIndex (0,2,8),true,(42279/100000)⟩⟩, .regular ⟨.polynomial 66,[59, 512, 10],⟨areaIndex (0,3,9),true,(105057/250000)⟩⟩,
   .regular ⟨.polynomial 68,[17, 513, 28],⟨areaIndex (0,8,9),true,(196487/500000)⟩⟩, .regular ⟨.polynomial 69,[22, 506, 14],⟨areaIndex (1,2,3),true,(367527/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[23, 64, 496],⟨areaIndex (1,2,4),true,(417251/1000000)⟩⟩, .regular ⟨.polynomial 71,[24, 28, 11],⟨areaIndex (1,2,8),true,(87021/250000)⟩⟩,
   .regular ⟨.polynomial 88,[30, 60, 489],⟨areaIndex (1,3,4),true,(190239/500000)⟩⟩, .regular ⟨.polynomial 72,[510, 505, 16],⟨areaIndex (1,3,9),true,(349547/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[12, 61, 491],⟨areaIndex (2,3,4),true,(85217/250000)⟩⟩, .regular ⟨.polynomial 74,[501, 38, 23],⟨areaIndex (2,4,6),true,(484309/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(484309/1000000)⟩, ⟨areaIndex (2,3,4),true,(85217/250000)⟩, ⟨areaIndex (1,3,9),true,(349547/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(190239/500000)⟩, ⟨areaIndex (1,2,8),true,(87021/250000)⟩, ⟨areaIndex (1,2,4),true,(417251/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(367527/1000000)⟩, ⟨areaIndex (0,8,9),true,(196487/500000)⟩, ⟨areaIndex (0,3,9),true,(105057/250000)⟩,
   ⟨areaIndex (0,2,8),true,(42279/100000)⟩, ⟨areaIndex (0,2,5),true,(96739/200000)⟩, ⟨areaIndex (0,2,4),true,(571507/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 75,[493, 489, 27],⟨areaIndex (3,4,7),true,(145593/500000)⟩⟩, .regular ⟨.polynomial 94,[494, 36, 486],⟨areaIndex (3,4,9),true,(35063/125000)⟩⟩,
   .regular ⟨.polynomial 95,[492, 37, 60],⟨areaIndex (3,5,9),true,(385111/1000000)⟩⟩, .regular ⟨.polynomial 96,[14, 530, 13, 531, 475],⟨areaIndex (0,2,6),true,(166281/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 505, 17, 506, 45],⟨areaIndex (2,3,7),true,(73641/500000)⟩⟩, .regular ⟨.polynomial 89,[536, 3, 13, 498, 480],⟨areaIndex (3,8,9),true,(47279/500000)⟩⟩,
   .regular ⟨.polynomial 98,[534, 66, 533, 6, 400],⟨areaIndex (4,5,6),true,(47947/250000)⟩⟩, .regular ⟨.polynomial 90,[502, 30, 51, 535, 6, 534, 47],⟨areaIndex (4,5,7),true,(51957/250000)⟩⟩,
   .regular ⟨.polynomial 80,[21, 30, 540, 37, 18, 521, 486],⟨areaIndex (1,5,7),true,(8723/31250)⟩⟩, .regular ⟨.polynomial 91,[384, 72, 34, 55, 27, 511, 486],⟨areaIndex (5,7,8),true,(185499/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 511, 9, 52, 523, 56, 406],⟨areaIndex (1,4,7),true,(197287/1000000)⟩⟩, .regular ⟨.polynomial 25,[73, 512, 543, 40, 550, 6, 476],⟨areaIndex (0,2,7),true,(31087/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(31087/200000)⟩, ⟨areaIndex (1,4,7),true,(197287/1000000)⟩, ⟨areaIndex (5,7,8),true,(185499/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(8723/31250)⟩, ⟨areaIndex (4,5,7),true,(51957/250000)⟩, ⟨areaIndex (4,5,6),true,(47947/250000)⟩,
   ⟨areaIndex (3,8,9),true,(47279/500000)⟩, ⟨areaIndex (2,3,7),true,(73641/500000)⟩, ⟨areaIndex (0,2,6),true,(166281/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(385111/1000000)⟩, ⟨areaIndex (3,4,9),true,(35063/125000)⟩, ⟨areaIndex (3,4,7),true,(145593/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 100,[552, 56, 22, 525, 551, 7, 426],⟨areaIndex (0,3,7),true,(16419/100000)⟩⟩, .regular ⟨.polynomial 81,[553, 6, 55, 541, 552, 13, 489],⟨areaIndex (1,4,6),true,(241167/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 516, 513, 13, 518, 6, 410],⟨areaIndex (4,7,9),true,(4699/31250)⟩⟩, .regular ⟨.polynomial 32,[547, 500, 539, 508, 23, 502, 471],⟨areaIndex (0,4,8),true,(208433/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[530, 501, 376, 509, 18, 503, 472],⟨areaIndex (1,4,8),true,(182507/1000000)⟩⟩, .regular ⟨.polynomial 34,[557, 456, 23, 544, 29, 528, 476],⟨areaIndex (0,1,3),true,(32979/125000)⟩⟩,
   .regular ⟨.polynomial 35,[558, 11, 23, 545, 29, 529, 477],⟨areaIndex (0,1,4),true,(257903/1000000)⟩⟩, .regular ⟨.polynomial 35,[559, 12, 24, 546, 30, 530, 499],⟨areaIndex (2,5,6),true,(113311/500000)⟩⟩,
   .regular ⟨.polynomial 36,[560, 35, 24, 547, 29, 531, 479],⟨areaIndex (0,1,8),true,(44493/200000)⟩⟩, .regular ⟨.polynomial 84,[516, 28, 73, 15, 553, 506, 496],⟨areaIndex (5,8,9),true,(49557/250000)⟩⟩,
   .regular ⟨.polynomial 85,[10, 48, 524],⟨areaIndex (0,2,4),true,(114343/200000)⟩⟩, .regular ⟨.polynomial 41,[19, 550, 3],⟨areaIndex (0,2,5),true,(485903/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(485903/1000000)⟩, ⟨areaIndex (0,2,4),true,(114343/200000)⟩, ⟨areaIndex (5,8,9),true,(49557/250000)⟩,
   ⟨areaIndex (0,1,8),true,(44493/200000)⟩, ⟨areaIndex (2,5,6),true,(113311/500000)⟩, ⟨areaIndex (0,1,4),true,(257903/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(32979/125000)⟩, ⟨areaIndex (1,4,8),true,(182507/1000000)⟩, ⟨areaIndex (0,4,8),true,(208433/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(4699/31250)⟩, ⟨areaIndex (1,4,6),true,(241167/1000000)⟩, ⟨areaIndex (0,3,7),true,(16419/100000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 42,[12, 49, 40],⟨areaIndex (0,2,8),true,(211499/500000)⟩⟩, .regular ⟨.polynomial 43,[556, 9, 518],⟨areaIndex (0,3,4),true,(394433/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[13, 547, 45],⟨areaIndex (0,3,9),true,(420737/1000000)⟩⟩, .regular ⟨.polynomial 44,[555, 554, 20],⟨areaIndex (0,4,5),true,(94447/250000)⟩⟩,
   .regular ⟨.polynomial 45,[54, 549, 13],⟨areaIndex (0,4,9),true,(70831/125000)⟩⟩, .regular ⟨.polynomial 49,[58, 542, 24],⟨areaIndex (1,2,3),true,(45941/125000)⟩⟩,
   .regular ⟨.polynomial 50,[59, 19, 532],⟨areaIndex (1,2,4),true,(417533/1000000)⟩⟩, .regular ⟨.polynomial 87,[65, 14, 524],⟨areaIndex (1,3,4),true,(380513/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[534, 533, 24],⟨areaIndex (2,4,5),true,(98457/250000)⟩⟩, .regular ⟨.polynomial 92,[526, 27, 518],⟨areaIndex (3,4,9),true,(140279/500000)⟩⟩,
   .regular ⟨.polynomial 52,[524, 523, 24],⟨areaIndex (3,5,7),true,(371499/1000000)⟩⟩, .regular ⟨.polynomial 53,[525, 29, 13],⟨areaIndex (3,5,9),true,(192893/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(192893/500000)⟩, ⟨areaIndex (3,5,7),true,(371499/1000000)⟩, ⟨areaIndex (3,4,9),true,(140279/500000)⟩,
   ⟨areaIndex (2,4,5),true,(98457/250000)⟩, ⟨areaIndex (1,3,4),true,(380513/1000000)⟩, ⟨areaIndex (1,2,4),true,(417533/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(45941/125000)⟩, ⟨areaIndex (0,4,9),true,(70831/125000)⟩, ⟨areaIndex (0,4,5),true,(94447/250000)⟩,
   ⟨areaIndex (0,3,9),true,(420737/1000000)⟩, ⟨areaIndex (0,3,4),true,(394433/1000000)⟩, ⟨areaIndex (0,2,8),true,(211499/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 57,[6],⟨areaIndex (1,2,5),true,(45941/125000)⟩⟩, .regular ⟨.polynomial 59,[38],⟨areaIndex (2,4,5),false,(164783/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[517, 549, 565, 576, 20, 512],⟨areaIndex (0,3,6),false,(348661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[518, 550, 566, 577, 27, 68, 540],⟨areaIndex (2,6,7),true,(23677/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,4, false⟩,[519, 551, 567, 578, 14, 8, 535],⟨areaIndex (3,4,6),true,(247641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[520, 552, 568, 579, 14, 43, 5],⟨areaIndex (3,6,9),true,(75551/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[519, 544, 68, 30, 49, 141, 527],⟨areaIndex (7,8,9),true,(16977/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[518, 536, 27, 574, 16, 9],⟨areaIndex (3,8,9),true,(47317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[518, 534, 62, 575, 26, 558],⟨areaIndex (1,3,8),true,(52519/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[519, 535, 63, 576, 67, 558, 36],⟨areaIndex (1,7,8),true,(58937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[518, 39, 573, 574, 23, 22],⟨areaIndex (0,2,6),true,(83331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,3, false⟩,[519, 40, 574, 575, 21, 579],⟨areaIndex (0,3,6),true,(85759/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(85759/500000)⟩, ⟨areaIndex (0,2,6),true,(83331/500000)⟩, ⟨areaIndex (1,7,8),true,(58937/500000)⟩,
   ⟨areaIndex (1,3,8),true,(52519/500000)⟩, ⟨areaIndex (3,8,9),true,(47317/500000)⟩, ⟨areaIndex (7,8,9),true,(16977/125000)⟩,
   ⟨areaIndex (3,6,9),true,(75551/200000)⟩, ⟨areaIndex (3,4,6),true,(247641/1000000)⟩, ⟨areaIndex (2,6,7),true,(23677/200000)⟩,
   ⟨areaIndex (0,3,6),false,(348661/1000000)⟩, ⟨areaIndex (2,4,5),false,(164783/250000)⟩, ⟨areaIndex (1,2,5),true,(45941/125000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,0,9, false⟩,[520, 41, 575, 576, 19, 572],⟨areaIndex (0,6,9),true,(3104/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[520, 34, 570, 75, 589, 18, 565],⟨areaIndex (1,2,7),true,(127291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,2,4, true⟩,[503, 65, 67, 577, 527, 12, 113],⟨areaIndex (2,4,6),false,(688801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[520, 535, 572, 426, 35, 538, 536],⟨areaIndex (4,7,8),true,(105197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[519, 47, 565, 2, 33, 29, 26],⟨areaIndex (0,4,7),true,(324997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[520, 48, 566, 3, 32, 28, 584],⟨areaIndex (0,7,8),true,(20587/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[521, 49, 567, 4, 40, 54, 13],⟨areaIndex (4,6,7),true,(34367/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[519, 74, 563, 568, 593, 7, 6],⟨areaIndex (0,6,7),true,(117331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[18, 48, 557, 558, 596, 37, 595],⟨areaIndex (0,1,7),true,(14251/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[19, 49, 558, 559, 58, 70],⟨areaIndex (2,3,7),true,(147283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[20, 50, 559, 560, 454, 553],⟨areaIndex (3,5,7),false,(637933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[8, 4, 19, 561, 563, 25, 17],⟨areaIndex (3,7,9),true,(81841/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(81841/500000)⟩, ⟨areaIndex (3,5,7),false,(637933/1000000)⟩, ⟨areaIndex (2,3,7),true,(147283/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(14251/100000)⟩, ⟨areaIndex (0,6,7),true,(117331/1000000)⟩, ⟨areaIndex (4,6,7),true,(34367/125000)⟩,
   ⟨areaIndex (0,7,8),true,(20587/125000)⟩, ⟨areaIndex (0,4,7),true,(324997/1000000)⟩, ⟨areaIndex (4,7,8),true,(105197/1000000)⟩,
   ⟨areaIndex (2,4,6),false,(688801/1000000)⟩, ⟨areaIndex (1,2,7),true,(127291/1000000)⟩, ⟨areaIndex (0,6,9),true,(3104/15625)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[517, 545, 16, 553, 592, 32, 584],⟨areaIndex (0,5,8),true,(495973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,6, true⟩,[518, 546, 17, 554, 13, 589, 12],⟨areaIndex (0,6,8),true,(127417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[519, 547, 18, 555, 4, 564, 559],⟨areaIndex (2,7,8),true,(12893/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[520, 548, 19, 556, 502, 56, 399],⟨areaIndex (5,6,8),true,(248753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 54, 553, 554, 77, 6],⟨areaIndex (2,3,8),true,(30989/250000)⟩⟩, .regular ⟨.polynomial 61,[2, 554],⟨areaIndex (2,3,5),true,(351497/500000)⟩⟩,
   .regular ⟨.polynomial 62,[54, 53, 8],⟨areaIndex (0,2,3),true,(116727/250000)⟩⟩, .regular ⟨.polynomial 63,[55, 14, 569],⟨areaIndex (0,2,4),true,(71679/125000)⟩⟩,
   .regular ⟨.polynomial 64,[21, 595, 48],⟨areaIndex (0,2,5),true,(121571/250000)⟩⟩, .regular ⟨.polynomial 65,[57, 15, 6],⟨areaIndex (0,2,8),true,(16931/40000)⟩⟩,
   .regular ⟨.polynomial 66,[57, 591, 10],⟨areaIndex (0,3,9),true,(52609/125000)⟩⟩, .regular ⟨.polynomial 68,[17, 592, 28],⟨areaIndex (0,8,9),true,(49189/125000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(49189/125000)⟩, ⟨areaIndex (0,3,9),true,(52609/125000)⟩, ⟨areaIndex (0,2,8),true,(16931/40000)⟩,
   ⟨areaIndex (0,2,5),true,(121571/250000)⟩, ⟨areaIndex (0,2,4),true,(71679/125000)⟩, ⟨areaIndex (0,2,3),true,(116727/250000)⟩,
   ⟨areaIndex (2,3,5),true,(351497/500000)⟩, ⟨areaIndex (2,3,8),true,(30989/250000)⟩, ⟨areaIndex (5,6,8),true,(248753/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(12893/125000)⟩, ⟨areaIndex (0,6,8),true,(127417/1000000)⟩, ⟨areaIndex (0,5,8),true,(495973/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 69,[22, 585, 14],⟨areaIndex (1,2,3),true,(183787/500000)⟩⟩, .regular ⟨.polynomial 70,[23, 62, 575],⟨areaIndex (1,2,4),true,(208789/500000)⟩⟩,
   .regular ⟨.polynomial 71,[24, 28, 11],⟨areaIndex (1,2,8),true,(348309/1000000)⟩⟩, .regular ⟨.polynomial 88,[30, 58, 568],⟨areaIndex (1,3,4),true,(76109/200000)⟩⟩,
   .regular ⟨.polynomial 72,[589, 584, 16],⟨areaIndex (1,3,9),true,(174841/500000)⟩⟩, .regular ⟨.polynomial 73,[12, 140, 570],⟨areaIndex (2,3,4),true,(340869/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[580, 38, 23],⟨areaIndex (2,4,6),true,(486321/1000000)⟩⟩, .regular ⟨.polynomial 75,[572, 568, 27],⟨areaIndex (3,4,7),true,(291197/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[573, 36, 565],⟨areaIndex (3,4,9),true,(140317/500000)⟩⟩, .regular ⟨.polynomial 95,[571, 37, 59],⟨areaIndex (3,5,9),true,(192931/500000)⟩⟩,
   .regular ⟨.polynomial 96,[14, 609, 13, 610, 554],⟨areaIndex (0,2,6),true,(10437/62500)⟩⟩, .regular ⟨.polynomial 89,[614, 2, 12, 576, 558],⟨areaIndex (3,8,9),true,(94663/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(94663/1000000)⟩, ⟨areaIndex (0,2,6),true,(10437/62500)⟩, ⟨areaIndex (3,5,9),true,(192931/500000)⟩,
   ⟨areaIndex (3,4,9),true,(140317/500000)⟩, ⟨areaIndex (3,4,7),true,(291197/1000000)⟩, ⟨areaIndex (2,4,6),true,(486321/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(340869/1000000)⟩, ⟨areaIndex (1,3,9),true,(174841/500000)⟩, ⟨areaIndex (1,3,4),true,(76109/200000)⟩,
   ⟨areaIndex (1,2,8),true,(348309/1000000)⟩, ⟨areaIndex (1,2,4),true,(208789/500000)⟩, ⟨areaIndex (1,2,3),true,(183787/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 101,[56, 2, 608, 579, 558],⟨areaIndex (4,5,9),true,(119479/500000)⟩⟩, .regular ⟨.polynomial 98,[613, 65, 612, 6, 479],⟨areaIndex (4,5,6),true,(192729/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[581, 30, 51, 614, 6, 613, 47],⟨areaIndex (4,5,7),true,(10403/50000)⟩⟩, .regular ⟨.polynomial 80,[21, 30, 619, 37, 18, 600, 565],⟨areaIndex (1,5,7),true,(13983/50000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 589, 8, 51, 601, 55, 484],⟨areaIndex (1,4,7),true,(197397/1000000)⟩⟩, .regular ⟨.polynomial 25,[71, 590, 621, 39, 628, 31, 554],⟨areaIndex (0,2,7),true,(19437/125000)⟩⟩,
   .regular ⟨.polynomial 100,[630, 55, 21, 603, 629, 32, 504],⟨areaIndex (0,3,7),true,(164593/1000000)⟩⟩, .regular ⟨.polynomial 81,[631, 5, 54, 619, 630, 12, 567],⟨areaIndex (1,4,6),true,(121011/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 594, 591, 12, 596, 5, 488],⟨areaIndex (4,7,9),true,(18809/125000)⟩⟩, .regular ⟨.polynomial 32,[625, 578, 617, 586, 22, 580, 549],⟨areaIndex (0,4,8),true,(208507/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[608, 579, 454, 587, 17, 581, 550],⟨areaIndex (1,4,8),true,(182523/1000000)⟩⟩, .regular ⟨.polynomial 34,[635, 534, 22, 622, 28, 606, 554],⟨areaIndex (0,1,3),true,(263999/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(263999/1000000)⟩, ⟨areaIndex (1,4,8),true,(182523/1000000)⟩, ⟨areaIndex (0,4,8),true,(208507/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(18809/125000)⟩, ⟨areaIndex (1,4,6),true,(121011/500000)⟩, ⟨areaIndex (0,3,7),true,(164593/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(19437/125000)⟩, ⟨areaIndex (1,4,7),true,(197397/1000000)⟩, ⟨areaIndex (1,5,7),true,(13983/50000)⟩,
   ⟨areaIndex (4,5,7),true,(10403/50000)⟩, ⟨areaIndex (4,5,6),true,(192729/1000000)⟩, ⟨areaIndex (4,5,9),true,(119479/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 35,[636, 10, 22, 623, 28, 607, 555],⟨areaIndex (0,1,4),true,(258601/1000000)⟩⟩, .regular ⟨.polynomial 35,[637, 11, 23, 624, 29, 608, 577],⟨areaIndex (2,5,6),true,(45447/200000)⟩⟩,
   .regular ⟨.polynomial 36,[638, 34, 23, 625, 28, 609, 557],⟨areaIndex (0,1,8),true,(27863/125000)⟩⟩, .regular ⟨.polynomial 102,[71, 56, 14, 45, 623, 47, 570],⟨areaIndex (5,7,8),true,(185961/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[595, 28, 72, 16, 632, 585, 575],⟨areaIndex (5,8,9),true,(198643/1000000)⟩⟩, .regular ⟨.polynomial 103,[11, 10, 43],⟨areaIndex (0,2,3),true,(116843/250000)⟩⟩,
   .regular ⟨.polynomial 85,[12, 49, 604],⟨areaIndex (0,2,4),true,(573493/1000000)⟩⟩, .regular ⟨.polynomial 41,[20, 630, 5],⟨areaIndex (0,2,5),true,(487227/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 50, 41],⟨areaIndex (0,2,8),true,(52917/125000)⟩⟩, .regular ⟨.polynomial 43,[636, 11, 598],⟨areaIndex (0,3,4),true,(394507/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[15, 627, 46],⟨areaIndex (0,3,9),true,(16851/40000)⟩⟩, .regular ⟨.polynomial 44,[635, 634, 21],⟨areaIndex (0,4,5),true,(378729/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(378729/1000000)⟩, ⟨areaIndex (0,3,9),true,(16851/40000)⟩, ⟨areaIndex (0,3,4),true,(394507/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(52917/125000)⟩, ⟨areaIndex (0,2,5),true,(487227/1000000)⟩, ⟨areaIndex (0,2,4),true,(573493/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(116843/250000)⟩, ⟨areaIndex (5,8,9),true,(198643/1000000)⟩, ⟨areaIndex (5,7,8),true,(185961/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(27863/125000)⟩, ⟨areaIndex (2,5,6),true,(45447/200000)⟩, ⟨areaIndex (0,1,4),true,(258601/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 45,[55, 629, 15],⟨areaIndex (0,4,9),true,(568469/1000000)⟩⟩, .regular ⟨.polynomial 50,[59, 20, 611],⟨areaIndex (1,2,4),true,(52211/125000)⟩⟩,
   .regular ⟨.polynomial 87,[65, 15, 603],⟨areaIndex (1,3,4),true,(380561/1000000)⟩⟩, .regular ⟨.polynomial 99,[613, 612, 24],⟨areaIndex (2,4,5),true,(19703/50000)⟩⟩,
   .regular ⟨.polynomial 92,[605, 28, 597],⟨areaIndex (3,4,9),true,(280663/1000000)⟩⟩, .regular ⟨.polynomial 52,[603, 602, 13],⟨areaIndex (3,5,7),true,(371961/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[604, 30, 13],⟨areaIndex (3,5,9),true,(193153/500000)⟩⟩, .regular ⟨.polynomial 57,[42],⟨areaIndex (1,2,5),true,(183787/500000)⟩⟩,
   .regular ⟨.polynomial 59,[38],⟨areaIndex (2,4,5),false,(659131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[596, 628, 644, 655, 21, 591],⟨areaIndex (0,3,6),false,(348617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[597, 629, 645, 656, 28, 68, 619],⟨areaIndex (2,6,7),true,(118413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,4, false⟩,[598, 630, 646, 657, 13, 8, 614],⟨areaIndex (3,4,6),true,(247673/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(247673/1000000)⟩, ⟨areaIndex (2,6,7),true,(118413/1000000)⟩, ⟨areaIndex (0,3,6),false,(348617/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(659131/1000000)⟩, ⟨areaIndex (1,2,5),true,(183787/500000)⟩, ⟨areaIndex (3,5,9),true,(193153/500000)⟩,
   ⟨areaIndex (3,5,7),true,(371961/1000000)⟩, ⟨areaIndex (3,4,9),true,(280663/1000000)⟩, ⟨areaIndex (2,4,5),true,(19703/50000)⟩,
   ⟨areaIndex (1,3,4),true,(380561/1000000)⟩, ⟨areaIndex (1,2,4),true,(52211/125000)⟩, ⟨areaIndex (0,4,9),true,(568469/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[599, 631, 647, 658, 13, 43, 5],⟨areaIndex (3,6,9),true,(23631/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[598, 623, 68, 31, 49, 220, 606],⟨areaIndex (7,8,9),true,(135929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[597, 615, 28, 653, 15, 9],⟨areaIndex (3,8,9),true,(94721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[597, 613, 62, 654, 27, 637],⟨areaIndex (1,3,8),true,(3283/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[598, 614, 63, 655, 67, 637, 36],⟨areaIndex (1,7,8),true,(58977/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[597, 39, 652, 653, 22, 21],⟨areaIndex (0,2,6),true,(167151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,3, false⟩,[598, 40, 653, 654, 20, 658],⟨areaIndex (0,3,6),true,(171529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,9, false⟩,[599, 41, 654, 655, 18, 651],⟨areaIndex (0,6,9),true,(198943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[599, 35, 649, 75, 668, 18, 644],⟨areaIndex (1,2,7),true,(31827/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,2,4, true⟩,[582, 65, 67, 656, 606, 12, 192],⟨areaIndex (2,4,6),false,(688767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[599, 614, 651, 505, 36, 617, 615],⟨areaIndex (4,7,8),true,(21041/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[598, 73, 644, 2, 34, 28, 25],⟨areaIndex (0,4,7),true,(325729/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(325729/1000000)⟩, ⟨areaIndex (4,7,8),true,(21041/200000)⟩, ⟨areaIndex (2,4,6),false,(688767/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(31827/250000)⟩, ⟨areaIndex (0,6,9),true,(198943/1000000)⟩, ⟨areaIndex (0,3,6),true,(171529/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(167151/1000000)⟩, ⟨areaIndex (1,7,8),true,(58977/500000)⟩, ⟨areaIndex (1,3,8),true,(3283/31250)⟩,
   ⟨areaIndex (3,8,9),true,(94721/1000000)⟩, ⟨areaIndex (7,8,9),true,(135929/1000000)⟩, ⟨areaIndex (3,6,9),true,(23631/62500)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[599, 74, 645, 3, 33, 27, 663],⟨areaIndex (0,7,8),true,(32967/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[600, 75, 646, 4, 41, 54, 13],⟨areaIndex (4,6,7),true,(68949/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[598, 74, 642, 647, 672, 7, 6],⟨areaIndex (0,6,7),true,(117371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[5, 1, 16, 637, 639, 22, 14],⟨areaIndex (3,7,9),true,(163757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[593, 621, 13, 629, 668, 28, 660],⟨areaIndex (0,5,8),true,(248281/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,6, true⟩,[594, 622, 14, 630, 10, 665, 9],⟨areaIndex (0,6,8),true,(127473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[595, 623, 15, 631, 577, 52, 474],⟨areaIndex (5,6,8),true,(124671/500000)⟩⟩, .regular ⟨.polynomial 63,[49, 7, 641],⟨areaIndex (0,2,4),true,(22969/40000)⟩⟩,
   .regular ⟨.polynomial 64,[14, 667, 42],⟨areaIndex (0,2,5),true,(243693/500000)⟩⟩, .regular ⟨.polynomial 65,[51, 8, 78],⟨areaIndex (0,2,8),true,(16939/40000)⟩⟩,
   .regular ⟨.polynomial 66,[51, 663, 6],⟨areaIndex (0,3,9),true,(8427/20000)⟩⟩, .regular ⟨.polynomial 68,[10, 664, 21],⟨areaIndex (0,8,9),true,(98441/250000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(98441/250000)⟩, ⟨areaIndex (0,3,9),true,(8427/20000)⟩, ⟨areaIndex (0,2,8),true,(16939/40000)⟩,
   ⟨areaIndex (0,2,5),true,(243693/500000)⟩, ⟨areaIndex (0,2,4),true,(22969/40000)⟩, ⟨areaIndex (5,6,8),true,(124671/500000)⟩,
   ⟨areaIndex (0,6,8),true,(127473/1000000)⟩, ⟨areaIndex (0,5,8),true,(248281/500000)⟩, ⟨areaIndex (3,7,9),true,(163757/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(117371/1000000)⟩, ⟨areaIndex (4,6,7),true,(68949/250000)⟩, ⟨areaIndex (0,7,8),true,(32967/200000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 69,[15, 657, 86],⟨areaIndex (1,2,3),true,(367591/1000000)⟩⟩, .regular ⟨.polynomial 70,[16, 56, 647],⟨areaIndex (1,2,4),true,(83541/200000)⟩⟩,
   .regular ⟨.polynomial 71,[17, 21, 83],⟨areaIndex (1,2,8),true,(174203/500000)⟩⟩, .regular ⟨.polynomial 88,[23, 52, 640],⟨areaIndex (1,3,4),true,(380579/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[661, 656, 12],⟨areaIndex (1,3,9),true,(349757/1000000)⟩⟩, .regular ⟨.polynomial 74,[651, 30, 15],⟨areaIndex (2,4,6),true,(487209/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[643, 639, 19],⟨areaIndex (3,4,7),true,(58241/200000)⟩⟩, .regular ⟨.polynomial 94,[644, 28, 636],⟨areaIndex (3,4,9),true,(280721/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[642, 29, 51],⟨areaIndex (3,5,9),true,(96591/250000)⟩⟩, .regular ⟨.polynomial 96,[13, 680, 12, 681, 625],⟨areaIndex (0,2,6),true,(167291/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[685, 2, 11, 647, 629],⟨areaIndex (3,8,9),true,(94739/1000000)⟩⟩, .regular ⟨.polynomial 101,[47, 2, 679, 650, 629],⟨areaIndex (4,5,9),true,(119793/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(119793/500000)⟩, ⟨areaIndex (3,8,9),true,(94739/1000000)⟩, ⟨areaIndex (0,2,6),true,(167291/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(96591/250000)⟩, ⟨areaIndex (3,4,9),true,(280721/1000000)⟩, ⟨areaIndex (3,4,7),true,(58241/200000)⟩,
   ⟨areaIndex (2,4,6),true,(487209/1000000)⟩, ⟨areaIndex (1,3,9),true,(349757/1000000)⟩, ⟨areaIndex (1,3,4),true,(380579/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(174203/500000)⟩, ⟨areaIndex (1,2,4),true,(83541/200000)⟩, ⟨areaIndex (1,2,3),true,(367591/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 98,[684, 58, 683, 6, 550],⟨areaIndex (4,5,6),true,(38627/200000)⟩⟩, .regular ⟨.polynomial 90,[652, 22, 43, 685, 6, 684, 39],⟨areaIndex (4,5,7),true,(104111/500000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 659, 7, 42, 671, 46, 554],⟨areaIndex (1,4,7),true,(197443/1000000)⟩⟩, .regular ⟨.polynomial 25,[63, 660, 691, 30, 698, 101, 624],⟨areaIndex (0,2,7),true,(38881/250000)⟩⟩,
   .regular ⟨.polynomial 100,[700, 46, 19, 673, 699, 102, 574],⟨areaIndex (0,3,7),true,(164791/1000000)⟩⟩, .regular ⟨.polynomial 81,[701, 4, 45, 689, 700, 11, 637],⟨areaIndex (1,4,6),true,(60599/250000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 664, 661, 11, 666, 4, 558],⟨areaIndex (4,7,9),true,(150543/1000000)⟩⟩, .regular ⟨.polynomial 32,[695, 648, 687, 656, 20, 650, 619],⟨areaIndex (0,4,8),true,(104281/500000)⟩⟩,
   .regular ⟨.polynomial 82,[678, 649, 524, 657, 15, 651, 620],⟨areaIndex (1,4,8),true,(182531/1000000)⟩⟩, .regular ⟨.polynomial 34,[705, 604, 20, 692, 63, 676, 624],⟨areaIndex (0,1,3),true,(33013/125000)⟩⟩,
   .regular ⟨.polynomial 35,[706, 9, 20, 693, 26, 677, 625],⟨areaIndex (0,1,4),true,(25889/100000)⟩⟩, .regular ⟨.polynomial 35,[707, 10, 21, 694, 27, 678, 647],⟨areaIndex (2,5,6),true,(227489/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(227489/1000000)⟩, ⟨areaIndex (0,1,4),true,(25889/100000)⟩, ⟨areaIndex (0,1,3),true,(33013/125000)⟩,
   ⟨areaIndex (1,4,8),true,(182531/1000000)⟩, ⟨areaIndex (0,4,8),true,(104281/500000)⟩, ⟨areaIndex (4,7,9),true,(150543/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(60599/250000)⟩, ⟨areaIndex (0,3,7),true,(164791/1000000)⟩, ⟨areaIndex (0,2,7),true,(38881/250000)⟩,
   ⟨areaIndex (1,4,7),true,(197443/1000000)⟩, ⟨areaIndex (4,5,7),true,(104111/500000)⟩, ⟨areaIndex (4,5,6),true,(38627/200000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 36,[708, 29, 21, 695, 26, 679, 627],⟨areaIndex (0,1,8),true,(223097/1000000)⟩⟩, .regular ⟨.polynomial 102,[61, 47, 13, 36, 693, 38, 640],⟨areaIndex (5,7,8),true,(186317/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[665, 26, 62, 15, 702, 655, 645],⟨areaIndex (5,8,9),true,(3107/15625)⟩⟩, .regular ⟨.polynomial 103,[11, 10, 113],⟨areaIndex (0,2,3),true,(233799/500000)⟩⟩,
   .regular ⟨.polynomial 85,[12, 40, 674],⟨areaIndex (0,2,4),true,(574253/1000000)⟩⟩, .regular ⟨.polynomial 41,[19, 700, 5],⟨areaIndex (0,2,5),true,(24389/50000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 41, 111],⟨areaIndex (0,2,8),true,(423503/1000000)⟩⟩, .regular ⟨.polynomial 43,[706, 11, 668],⟨areaIndex (0,3,4),true,(197281/500000)⟩⟩,
   .regular ⟨.polynomial 86,[15, 697, 40],⟨areaIndex (0,3,9),true,(105387/250000)⟩⟩, .regular ⟨.polynomial 44,[705, 704, 20],⟨areaIndex (0,4,5),true,(75827/200000)⟩⟩,
   .regular ⟨.polynomial 45,[46, 699, 15],⟨areaIndex (0,4,9),true,(71159/125000)⟩⟩, .regular ⟨.polynomial 50,[50, 20, 681],⟨areaIndex (1,2,4),true,(417751/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(417751/1000000)⟩, ⟨areaIndex (0,4,9),true,(71159/125000)⟩, ⟨areaIndex (0,4,5),true,(75827/200000)⟩,
   ⟨areaIndex (0,3,9),true,(105387/250000)⟩, ⟨areaIndex (0,3,4),true,(197281/500000)⟩, ⟨areaIndex (0,2,8),true,(423503/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(24389/50000)⟩, ⟨areaIndex (0,2,4),true,(574253/1000000)⟩, ⟨areaIndex (0,2,3),true,(233799/500000)⟩,
   ⟨areaIndex (5,8,9),true,(3107/15625)⟩, ⟨areaIndex (5,7,8),true,(186317/1000000)⟩, ⟨areaIndex (0,1,8),true,(223097/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 87,[56, 15, 673],⟨areaIndex (1,3,4),true,(380587/1000000)⟩⟩, .regular ⟨.polynomial 99,[683, 682, 23],⟨areaIndex (2,4,5),true,(197111/500000)⟩⟩,
   .regular ⟨.polynomial 92,[675, 27, 667],⟨areaIndex (3,4,9),true,(280739/1000000)⟩⟩, .regular ⟨.polynomial 52,[673, 672, 13],⟨areaIndex (3,5,7),true,(372317/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[674, 29, 13],⟨areaIndex (3,5,9),true,(386587/1000000)⟩⟩, .regular ⟨.polynomial 57,[40],⟨areaIndex (1,2,5),true,(367591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[665, 697, 713, 724, 20, 660],⟨areaIndex (0,3,6),false,(348589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[666, 698, 714, 725, 27, 58, 688],⟨areaIndex (2,6,7),true,(4737/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,4, false⟩,[667, 699, 715, 726, 12, 7, 683],⟨areaIndex (3,4,6),true,(123847/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[668, 700, 716, 727, 12, 40, 4],⟨areaIndex (3,6,9),true,(189139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[667, 692, 58, 30, 46, 289, 675],⟨areaIndex (7,8,9),true,(6799/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[666, 684, 27, 722, 14, 8],⟨areaIndex (3,8,9),true,(5923/62500)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(5923/62500)⟩, ⟨areaIndex (7,8,9),true,(6799/50000)⟩, ⟨areaIndex (3,6,9),true,(189139/500000)⟩,
   ⟨areaIndex (3,4,6),true,(123847/500000)⟩, ⟨areaIndex (2,6,7),true,(4737/40000)⟩, ⟨areaIndex (0,3,6),false,(348589/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(367591/1000000)⟩, ⟨areaIndex (3,5,9),true,(386587/1000000)⟩, ⟨areaIndex (3,5,7),true,(372317/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(280739/1000000)⟩, ⟨areaIndex (2,4,5),true,(197111/500000)⟩, ⟨areaIndex (1,3,4),true,(380587/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[666, 682, 55, 723, 26, 706],⟨areaIndex (1,3,8),true,(105067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[665, 36, 720, 721, 20, 19],⟨areaIndex (0,2,6),true,(83679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,3, false⟩,[666, 37, 721, 722, 18, 726],⟨areaIndex (0,3,6),true,(85769/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,9, false⟩,[667, 38, 722, 723, 16, 719],⟨areaIndex (0,6,9),true,(199069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[667, 33, 717, 64, 736, 16, 712],⟨areaIndex (1,2,7),true,(63657/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,2,4, true⟩,[650, 58, 59, 724, 674, 80, 260],⟨areaIndex (2,4,6),false,(688751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[667, 682, 719, 573, 34, 685, 683],⟨areaIndex (4,7,8),true,(10521/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[666, 141, 712, 2, 32, 26, 23],⟨areaIndex (0,4,7),true,(326039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[667, 142, 713, 3, 31, 25, 731],⟨areaIndex (0,7,8),true,(82449/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[668, 143, 714, 4, 39, 51, 12],⟨areaIndex (4,6,7),true,(138087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[666, 66, 710, 715, 740, 7, 6],⟨areaIndex (0,6,7),true,(117389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[86, 45, 704, 705, 743, 36, 742],⟨areaIndex (0,1,7),true,(142649/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(142649/1000000)⟩, ⟨areaIndex (0,6,7),true,(117389/1000000)⟩, ⟨areaIndex (4,6,7),true,(138087/500000)⟩,
   ⟨areaIndex (0,7,8),true,(82449/500000)⟩, ⟨areaIndex (0,4,7),true,(326039/1000000)⟩, ⟨areaIndex (4,7,8),true,(10521/100000)⟩,
   ⟨areaIndex (2,4,6),false,(688751/1000000)⟩, ⟨areaIndex (1,2,7),true,(63657/500000)⟩, ⟨areaIndex (0,6,9),true,(199069/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(85769/500000)⟩, ⟨areaIndex (0,2,6),true,(83679/500000)⟩, ⟨areaIndex (1,3,8),true,(105067/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[6, 2, 16, 706, 708, 21, 14],⟨areaIndex (3,7,9),true,(819/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[662, 690, 13, 698, 737, 27, 729],⟨areaIndex (0,5,8),true,(496817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,6, true⟩,[663, 691, 14, 699, 11, 734, 10],⟨areaIndex (0,6,8),true,(63749/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[664, 692, 15, 700, 646, 50, 543],⟨areaIndex (5,6,8),true,(249597/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[48, 8, 710],⟨areaIndex (0,2,4),true,(574563/1000000)⟩⟩, .regular ⟨.polynomial 64,[15, 736, 41],⟨areaIndex (0,2,5),true,(487847/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[49, 731, 5],⟨areaIndex (0,3,9),true,(421591/1000000)⟩⟩, .regular ⟨.polynomial 68,[10, 732, 20],⟨areaIndex (0,8,9),true,(196939/500000)⟩⟩,
   .regular ⟨.polynomial 69,[15, 725, 154],⟨areaIndex (1,2,3),true,(367597/1000000)⟩⟩, .regular ⟨.polynomial 70,[16, 54, 715],⟨areaIndex (1,2,4),true,(417757/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[21, 49, 707],⟨areaIndex (1,3,4),true,(190299/500000)⟩⟩, .regular ⟨.polynomial 72,[728, 723, 10],⟨areaIndex (1,3,9),true,(1749/5000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(1749/5000)⟩, ⟨areaIndex (1,3,4),true,(190299/500000)⟩, ⟨areaIndex (1,2,4),true,(417757/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(367597/1000000)⟩, ⟨areaIndex (0,8,9),true,(196939/500000)⟩, ⟨areaIndex (0,3,9),true,(421591/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(487847/1000000)⟩, ⟨areaIndex (0,2,4),true,(574563/1000000)⟩, ⟨areaIndex (5,6,8),true,(249597/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(63749/500000)⟩, ⟨areaIndex (0,5,8),true,(496817/1000000)⟩, ⟨areaIndex (3,7,9),true,(819/5000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 74,[718, 28, 14],⟨areaIndex (2,4,6),true,(487599/1000000)⟩⟩, .regular ⟨.polynomial 75,[710, 706, 18],⟨areaIndex (3,4,7),true,(29121/100000)⟩⟩,
   .regular ⟨.polynomial 94,[711, 26, 703],⟨areaIndex (3,4,9),true,(4387/15625)⟩⟩, .regular ⟨.polynomial 95,[709, 27, 48],⟨areaIndex (3,5,9),true,(48327/125000)⟩⟩,
   .regular ⟨.polynomial 96,[11, 747, 10, 748, 692],⟨areaIndex (0,2,6),true,(167417/1000000)⟩⟩, .regular ⟨.polynomial 89,[752, 2, 10, 714, 696],⟨areaIndex (3,8,9),true,(47389/500000)⟩⟩,
   .regular ⟨.polynomial 101,[44, 2, 746, 717, 696],⟨areaIndex (4,5,9),true,(239873/1000000)⟩⟩, .regular ⟨.polynomial 98,[751, 55, 750, 6, 617],⟨areaIndex (4,5,6),true,(193309/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[719, 21, 40, 752, 6, 751, 37],⟨areaIndex (4,5,7),true,(10417/50000)⟩⟩, .regular ⟨.polynomial 80,[159, 21, 757, 28, 15, 738, 703],⟨areaIndex (1,5,7),true,(27997/100000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 727, 8, 40, 739, 44, 622],⟨areaIndex (1,4,7),true,(197469/1000000)⟩⟩, .regular ⟨.polynomial 25,[61, 728, 759, 30, 766, 169, 692],⟨areaIndex (0,2,7),true,(77769/500000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(77769/500000)⟩, ⟨areaIndex (1,4,7),true,(197469/1000000)⟩, ⟨areaIndex (1,5,7),true,(27997/100000)⟩,
   ⟨areaIndex (4,5,7),true,(10417/50000)⟩, ⟨areaIndex (4,5,6),true,(193309/1000000)⟩, ⟨areaIndex (4,5,9),true,(239873/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(47389/500000)⟩, ⟨areaIndex (0,2,6),true,(167417/1000000)⟩, ⟨areaIndex (3,5,9),true,(48327/125000)⟩,
   ⟨areaIndex (3,4,9),true,(4387/15625)⟩, ⟨areaIndex (3,4,7),true,(29121/100000)⟩, ⟨areaIndex (2,4,6),true,(487599/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 100,[768, 44, 18, 741, 767, 170, 642],⟨areaIndex (0,3,7),true,(32979/200000)⟩⟩, .regular ⟨.polynomial 81,[769, 5, 43, 757, 768, 12, 705],⟨areaIndex (1,4,6),true,(242559/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 732, 729, 12, 734, 5, 626],⟨areaIndex (4,7,9),true,(75291/500000)⟩⟩, .regular ⟨.polynomial 32,[763, 716, 755, 724, 20, 718, 687],⟨areaIndex (0,4,8),true,(20859/100000)⟩⟩,
   .regular ⟨.polynomial 82,[746, 717, 592, 725, 16, 719, 688],⟨areaIndex (1,4,8),true,(22817/125000)⟩⟩, .regular ⟨.polynomial 34,[773, 672, 20, 760, 61, 744, 692],⟨areaIndex (0,1,3),true,(52831/200000)⟩⟩,
   .regular ⟨.polynomial 35,[774, 10, 20, 761, 25, 745, 693],⟨areaIndex (0,1,4),true,(129507/500000)⟩⟩, .regular ⟨.polynomial 35,[775, 11, 21, 762, 26, 746, 715],⟨areaIndex (2,5,6),true,(113799/500000)⟩⟩,
   .regular ⟨.polynomial 102,[58, 45, 13, 35, 760, 37, 707],⟨areaIndex (5,7,8),true,(46619/250000)⟩⟩, .regular ⟨.polynomial 84,[732, 25, 59, 15, 769, 722, 712],⟨areaIndex (5,8,9),true,(198941/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[10, 38, 740],⟨areaIndex (0,2,4),true,(574577/1000000)⟩⟩, .regular ⟨.polynomial 41,[18, 766, 3],⟨areaIndex (0,2,5),true,(97603/200000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(97603/200000)⟩, ⟨areaIndex (0,2,4),true,(574577/1000000)⟩, ⟨areaIndex (5,8,9),true,(198941/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(46619/250000)⟩, ⟨areaIndex (2,5,6),true,(113799/500000)⟩, ⟨areaIndex (0,1,4),true,(129507/500000)⟩,
   ⟨areaIndex (0,1,3),true,(52831/200000)⟩, ⟨areaIndex (1,4,8),true,(22817/125000)⟩, ⟨areaIndex (0,4,8),true,(20859/100000)⟩,
   ⟨areaIndex (4,7,9),true,(75291/500000)⟩, ⟨areaIndex (1,4,6),true,(242559/1000000)⟩, ⟨areaIndex (0,3,7),true,(32979/200000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 43,[771, 8, 733],⟨areaIndex (0,3,4),true,(39459/100000)⟩⟩, .regular ⟨.polynomial 86,[12, 762, 36],⟨areaIndex (0,3,9),true,(84339/200000)⟩⟩,
   .regular ⟨.polynomial 44,[770, 769, 18],⟨areaIndex (0,4,5),true,(379309/1000000)⟩⟩, .regular ⟨.polynomial 45,[43, 764, 12],⟨areaIndex (0,4,9),true,(569621/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[47, 17, 746],⟨areaIndex (1,2,4),true,(417783/1000000)⟩⟩, .regular ⟨.polynomial 87,[52, 12, 738],⟨areaIndex (1,3,4),true,(380603/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[748, 747, 21],⟨areaIndex (2,4,5),true,(19717/50000)⟩⟩, .regular ⟨.polynomial 92,[740, 25, 732],⟨areaIndex (3,4,9),true,(140389/500000)⟩⟩,
   .regular ⟨.polynomial 52,[738, 737, 11],⟨areaIndex (3,5,7),true,(93119/250000)⟩⟩, .regular ⟨.polynomial 53,[739, 27, 11],⟨areaIndex (3,5,9),true,(386719/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[37],⟨areaIndex (1,2,5),true,(367597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[730, 762, 778, 789, 17, 725],⟨areaIndex (0,3,6),false,(10893/31250)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (0,3,6),false,(10893/31250)⟩, ⟨areaIndex (1,2,5),true,(367597/1000000)⟩, ⟨areaIndex (3,5,9),true,(386719/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(93119/250000)⟩, ⟨areaIndex (3,4,9),true,(140389/500000)⟩, ⟨areaIndex (2,4,5),true,(19717/50000)⟩,
   ⟨areaIndex (1,3,4),true,(380603/1000000)⟩, ⟨areaIndex (1,2,4),true,(417783/1000000)⟩, ⟨areaIndex (0,4,9),true,(569621/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(379309/1000000)⟩, ⟨areaIndex (0,3,9),true,(84339/200000)⟩, ⟨areaIndex (0,3,4),true,(39459/100000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[731, 763, 779, 790, 24, 55, 753],⟨areaIndex (2,6,7),true,(11843/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,4, false⟩,[732, 764, 780, 791, 12, 7, 748],⟨areaIndex (3,4,6),true,(123853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[733, 765, 781, 792, 12, 38, 4],⟨areaIndex (3,6,9),true,(378371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[730, 748, 23, 786, 13, 7],⟨areaIndex (3,8,9),true,(94793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[730, 746, 50, 787, 22, 770],⟨areaIndex (1,3,8),true,(6567/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[731, 747, 51, 788, 53, 770, 31],⟨areaIndex (1,7,8),true,(59001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[730, 34, 785, 786, 19, 18],⟨areaIndex (0,2,6),true,(83723/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,3, false⟩,[731, 35, 786, 787, 18, 791],⟨areaIndex (0,3,6),true,(85771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,9, false⟩,[732, 36, 787, 788, 16, 784],⟨areaIndex (0,6,9),true,(49781/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[732, 30, 782, 61, 801, 16, 777],⟨areaIndex (1,2,7),true,(63659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,2,4, true⟩,[715, 54, 55, 789, 739, 145, 325],⟨areaIndex (2,4,6),false,(86093/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[732, 747, 784, 638, 31, 750, 748],⟨areaIndex (4,7,8),true,(105213/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(105213/1000000)⟩, ⟨areaIndex (2,4,6),false,(86093/125000)⟩, ⟨areaIndex (1,2,7),true,(63659/500000)⟩,
   ⟨areaIndex (0,6,9),true,(49781/250000)⟩, ⟨areaIndex (0,3,6),true,(85771/500000)⟩, ⟨areaIndex (0,2,6),true,(83723/500000)⟩,
   ⟨areaIndex (1,7,8),true,(59001/500000)⟩, ⟨areaIndex (1,3,8),true,(6567/62500)⟩, ⟨areaIndex (3,8,9),true,(94793/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(378371/1000000)⟩, ⟨areaIndex (3,4,6),true,(123853/500000)⟩, ⟨areaIndex (2,6,7),true,(11843/100000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[731, 206, 777, 2, 29, 25, 23],⟨areaIndex (0,4,7),true,(326173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[732, 207, 778, 3, 35, 48, 11],⟨areaIndex (4,6,7),true,(13817/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[730, 61, 774, 779, 804, 6, 5],⟨areaIndex (0,6,7),true,(29349/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[150, 42, 768, 769, 807, 32, 806],⟨areaIndex (0,1,7),true,(142667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[5, 2, 15, 770, 772, 20, 13],⟨areaIndex (3,7,9),true,(163821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[726, 754, 13, 762, 801, 26, 793],⟨areaIndex (0,5,8),true,(248463/500000)⟩⟩,
   .regular ⟨.polynomial 63,[42, 5, 772],⟨areaIndex (0,2,4),true,(574711/1000000)⟩⟩, .regular ⟨.polynomial 64,[12, 798, 35],⟨areaIndex (0,2,5),true,(122011/250000)⟩⟩,
   .regular ⟨.polynomial 66,[43, 793, 3],⟨areaIndex (0,3,9),true,(105429/250000)⟩⟩, .regular ⟨.polynomial 69,[11, 786, 215],⟨areaIndex (1,2,3),true,(367601/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[12, 47, 776],⟨areaIndex (1,2,4),true,(417787/1000000)⟩⟩, .regular ⟨.polynomial 71,[13, 17, 212],⟨areaIndex (1,2,8),true,(21779/62500)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(21779/62500)⟩, ⟨areaIndex (1,2,4),true,(417787/1000000)⟩, ⟨areaIndex (1,2,3),true,(367601/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(105429/250000)⟩, ⟨areaIndex (0,2,5),true,(122011/250000)⟩, ⟨areaIndex (0,2,4),true,(574711/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(248463/500000)⟩, ⟨areaIndex (3,7,9),true,(163821/1000000)⟩, ⟨areaIndex (0,1,7),true,(142667/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(29349/250000)⟩, ⟨areaIndex (4,6,7),true,(13817/50000)⟩, ⟨areaIndex (0,4,7),true,(326173/1000000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 88,[19, 43, 769],⟨areaIndex (1,3,4),true,(5947/15625)⟩⟩, .regular ⟨.polynomial 72,[790, 785, 8],⟨areaIndex (1,3,9),true,(349821/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[780, 25, 12],⟨areaIndex (2,4,6),true,(48777/100000)⟩⟩, .regular ⟨.polynomial 75,[772, 768, 15],⟨areaIndex (3,4,7),true,(291213/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[773, 24, 765],⟨areaIndex (3,4,9),true,(280793/1000000)⟩⟩, .regular ⟨.polynomial 95,[771, 25, 43],⟨areaIndex (3,5,9),true,(193367/500000)⟩⟩,
   .regular ⟨.polynomial 96,[11, 809, 10, 810, 754],⟨areaIndex (0,2,6),true,(167471/1000000)⟩⟩, .regular ⟨.polynomial 89,[814, 2, 10, 776, 758],⟨areaIndex (3,8,9),true,(47399/500000)⟩⟩,
   .regular ⟨.polynomial 98,[812, 48, 811, 5, 678],⟨areaIndex (4,5,6),true,(38677/200000)⟩⟩, .regular ⟨.polynomial 90,[780, 18, 36, 813, 5, 812, 33],⟨areaIndex (4,5,7),true,(208393/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[220, 18, 818, 24, 14, 799, 764],⟨areaIndex (1,5,7),true,(28001/100000)⟩⟩, .regular ⟨.polynomial 24,[10, 788, 7, 36, 800, 40, 683],⟨areaIndex (1,4,7),true,(39497/200000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(39497/200000)⟩, ⟨areaIndex (1,5,7),true,(28001/100000)⟩, ⟨areaIndex (4,5,7),true,(208393/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(38677/200000)⟩, ⟨areaIndex (3,8,9),true,(47399/500000)⟩, ⟨areaIndex (0,2,6),true,(167471/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(193367/500000)⟩, ⟨areaIndex (3,4,9),true,(280793/1000000)⟩, ⟨areaIndex (3,4,7),true,(291213/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(48777/100000)⟩, ⟨areaIndex (1,3,9),true,(349821/1000000)⟩, ⟨areaIndex (1,3,4),true,(5947/15625)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 100,[828, 39, 16, 801, 827, 230, 702],⟨areaIndex (0,3,7),true,(8247/50000)⟩⟩, .regular ⟨.polynomial 31,[7, 791, 788, 9, 793, 3, 685],⟨areaIndex (4,7,9),true,(150601/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[822, 775, 814, 783, 17, 777, 746],⟨areaIndex (0,4,8),true,(52151/250000)⟩⟩, .regular ⟨.polynomial 35,[831, 6, 16, 818, 20, 802, 771],⟨areaIndex (2,5,6),true,(113823/500000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 819, 0],⟨areaIndex (0,2,5),true,(488117/1000000)⟩⟩, .regular ⟨.polynomial 43,[824, 2, 786],⟨areaIndex (0,3,4),true,(98651/250000)⟩⟩,
   .regular ⟨.polynomial 86,[5, 815, 25],⟨areaIndex (0,3,9),true,(421761/1000000)⟩⟩, .regular ⟨.polynomial 44,[823, 822, 10],⟨areaIndex (0,4,5),true,(75877/200000)⟩⟩,
   .regular ⟨.polynomial 50,[34, 8, 798],⟨areaIndex (1,2,4),true,(417803/1000000)⟩⟩, .regular ⟨.polynomial 92,[790, 13, 782],⟨areaIndex (3,4,9),true,(140399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[773, 791, 7, 829, 3, 0],⟨areaIndex (3,8,9),true,(18961/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[773, 789, 29, 830, 31, 812, 12],⟨areaIndex (1,7,8),true,(14751/125000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(14751/125000)⟩, ⟨areaIndex (3,8,9),true,(18961/200000)⟩, ⟨areaIndex (3,4,9),true,(140399/500000)⟩,
   ⟨areaIndex (1,2,4),true,(417803/1000000)⟩, ⟨areaIndex (0,4,5),true,(75877/200000)⟩, ⟨areaIndex (0,3,9),true,(421761/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(98651/250000)⟩, ⟨areaIndex (0,2,5),true,(488117/1000000)⟩, ⟨areaIndex (2,5,6),true,(113823/500000)⟩,
   ⟨areaIndex (0,4,8),true,(52151/250000)⟩, ⟨areaIndex (4,7,9),true,(150601/1000000)⟩, ⟨areaIndex (0,3,7),true,(8247/50000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,0,3, false⟩,[772, 15, 827, 828, 6, 832],⟨areaIndex (0,3,6),true,(34309/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[772, 11, 822, 36, 841, 4, 817],⟨areaIndex (1,2,7),true,(3183/25000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(3183/25000)⟩, ⟨areaIndex (0,3,6),true,(34309/200000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(279/1000)⟩, ⟨areaIndex (0,1,6),false,(168187/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(488117/1000000)⟩, ⟨areaIndex (0,3,4),true,(98651/250000)⟩, ⟨areaIndex (0,3,6),true,(34309/200000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(75877/200000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),false,(168187/1000000)⟩, ⟨areaIndex (0,5,7),true,(194327/500000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(367601/1000000)⟩, ⟨areaIndex (1,2,4),true,(417803/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(3183/25000)⟩, ⟨areaIndex (1,2,8),true,(21779/62500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(349821/1000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(14751/125000)⟩, ⟨areaIndex (2,3,4),true,(340869/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,8),true,(30989/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(123913/1000000)⟩, ⟨areaIndex (2,5,6),true,(113823/500000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(291213/1000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(140399/500000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(18961/200000)⟩, ⟨areaIndex (4,5,6),true,(38677/200000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hb64 := replay_sound hs hx hr hb63 steps63_checked
  have hsub : exported.all (state63.contains) = true := by decide +kernel
  intro e he
  exact hb64 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhlhppStage0
