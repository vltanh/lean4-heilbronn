module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmpmmpHHLHpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhlhpmmStage0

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
   Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) false, Bracket.fact (6,7,9) false,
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
   Bracket.fact (2,6,7) false, Bracket.fact (5,6,7) true, Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(52457746323/100000000000)⟩, ⟨areaIndex (4,6,9),false,(679118523807/1000000000000)⟩, ⟨areaIndex (4,5,9),false,(325745533/500000000)⟩,
   ⟨areaIndex (3,6,9),false,(138798228621/200000000000)⟩, ⟨areaIndex (3,5,9),false,(806805291/1000000000)⟩, ⟨areaIndex (3,5,6),false,(115022769/200000000)⟩,
   ⟨areaIndex (3,4,9),false,(99530659713/200000000000)⟩, ⟨areaIndex (3,4,7),false,(95125324113/200000000000)⟩, ⟨areaIndex (3,4,6),false,(92804514507/200000000000)⟩,
   ⟨areaIndex (2,4,5),false,(354910490103/500000000000)⟩, ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩, ⟨areaIndex (2,3,4),false,(593364843/1000000000)⟩,
   ⟨areaIndex (1,8,9),false,(41848876429/62500000000)⟩, ⟨areaIndex (1,7,9),false,(212632517049/500000000000)⟩, ⟨areaIndex (1,5,9),false,(94503204691/100000000000)⟩,
   ⟨areaIndex (1,4,9),false,(42994856361/50000000000)⟩, ⟨areaIndex (1,4,5),false,(670539/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,8),false,(214506355529/500000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩,
   ⟨areaIndex (1,2,8),false,(63237098587/100000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(590166183843/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(68918030451/100000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,8,9),true,(279/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,6,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,9),true,(20425695081/100000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,6),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,6),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,6),true,(286383178141/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(16966125639/50000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(182559725889/250000000000)⟩, ⟨areaIndex (1,3,4),true,(354395881/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(215297904709/500000000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(291006061/1000000000)⟩, ⟨areaIndex (0,2,4),true,(248166903/500000000)⟩,
   ⟨areaIndex (0,2,3),true,(47923032599/125000000000)⟩, ⟨areaIndex (0,1,9),true,(94513533719/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(56332454203/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(7005143639/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,6,9) true false
      [((1),[6, 13]), ((-1),[5, 6]), ((-1),[7, 12]), ((1),[5, 12])] (52457746323/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,6,9) true false
      [((1),[6, 13]), ((-1),[6]), ((-1),[4, 13]), ((-1),[7, 12]), ((1),[4, 7]), ((1),[12])] (679118523807/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (325745533/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,6,9) true false
      [((1),[6, 13]), ((-1),[3, 6]), ((-1),[13]), ((-1),[7, 12]), ((1),[7]), ((1),[3, 12])] (138798228621/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (806805291/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,6) true false
      [((-1),[7]), ((-1),[5, 6]), ((1),[5]), ((1),[3, 6])] (115022769/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (3,4,6) true false
      [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((1),[]), ((1),[3, 6])] (92804514507/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (41848876429/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,7,9) false false
      [((-1),[8, 13]), ((1),[1, 13]), ((1),[9, 12]), ((-1),[1, 9])] (212632517049/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (214506355529/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (20425695081/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,6) true true
      [((-1),[7]), ((1),[2, 7]), ((1),[3, 6]), ((-1),[2, 3])] (286383178141/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (94513533719/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (56332454203/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (3,4,6) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (5,6,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,5,6⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,5,6⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,4,6,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,5,6,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,1,5,6,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,2,5,6,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,6,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨7,3,5,6,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,3,4,6,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 3 5 6 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 4 1 2 5 6

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 4 1 3 5 6

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 4 1 3 5 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 4 1 5 6 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 4 1 5 6 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 2 5 6 7 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 3 2 4 5 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 3 2 5 7 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 1 3 5 6 7 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 1 5 0 2 4 6

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 1 5 0 3 4 6

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 1 5 0 4 6 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 3 4 5 8 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 4 3 5 6 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 5 1 3 4 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 3 5 0 1 4 6

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 3 7 0 1 2 4

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 3 8 1 4 5 6

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 4 6 0 3 5 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 4 6 0 3 5 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 4 7 0 1 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 4 7 2 3 5 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 4 8 0 3 5 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 4 8 1 3 5 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 4 8 2 3 5 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 5 9 0 1 3 6

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 5 9 0 1 3 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 5 9 0 1 4 6

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 5 9 0 1 6 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 6 9 1 3 4 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 7 9 0 3 5 6

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 7 9 1 3 5 6

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 7 9 1 4 5 6

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 8 9 2 3 4 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,3,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,3,7,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,4,5,6)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,4,7,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,5,6,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,5,6,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,2,4,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,2,5,6)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,3,4,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,3,7,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,4,5,6)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (1,4,7,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (1,5,6,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,5,6,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,7,8,9)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (2,3,4,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (3,4,6,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (3,4,8,9)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (3,5,6,8)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (3,5,7,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (3,5,8,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (4,6,7,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (5,6,7,9)

def clause74 : Clause := [(relation74.index facts false).getD []]

def terms75 : SignedPoly := [((1),[(0,3,4),(3,4,7)]), ((-1023/1000),[(0,3,4)]), ((-1023/1000),[(0,4,7)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 0) (c := 1) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms76 : SignedPoly := [((1),[(3,4,7),(3,4,9)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(4,7,9)])]

def clause76 : Clause := [(terms76.index facts).getD []]

theorem clause76_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause76).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms76 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms76,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms77 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause77 : Clause := [(terms77.index facts).getD []]

theorem clause77_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause77).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms77 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms77,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms78 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause78 : Clause := [(terms78.index facts).getD []]

theorem clause78_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause78).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms78 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms78,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms79 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((1),[(0,6,8)]), ((1),[(3,6,8)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 0 3 8 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms80 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((1),[(0,6,7)]), ((1),[(6,7,9)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 0 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms81 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,6,8)]), ((1),[(3,6,8)])]

def clause81 : Clause := [(terms81.index facts).getD []]

theorem clause81_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause81).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms81 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms81,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms82 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause82 : Clause := [(terms82.index facts).getD []]

theorem clause82_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause82).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms82 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms82,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms83 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause83 : Clause := [(terms83.index facts).getD []]

theorem clause83_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause83).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms83 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms83,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation84 : Relation := .fan (0,2,4) 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (0,3,4) 8

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (0,3,9) 7

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .fan (0,4,9) 7

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .fan (0,5,7) 6

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .fan (0,5,9) 6

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .fan (0,8,9) 7

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .fan (1,2,8) 7

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .fan (1,3,4) 8

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .fan (1,3,9) 7

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .fan (1,5,7) 6

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .fan (1,5,8) 6

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .fan (1,8,9) 7

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .fan (2,3,4) 8

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .fan (2,3,6) 7

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .fan (3,4,7) 8

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .fan (3,5,6) 8

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .fan (3,5,9) 8

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .fan (3,6,9) 7

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .fan (4,6,9) 7

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨0,1,3,4,6⟩

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .plucker ⟨0,1,6,8,9⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .plucker ⟨3,4,6,7,8⟩

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .plucker ⟨3,4,6,8,9⟩

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .plucker ⟨4,3,6,8,9⟩

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .plucker ⟨6,0,1,3,5⟩

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .plucker ⟨6,0,3,4,5⟩

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .six 0 6 1 3 4 5

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .six 0 6 1 3 5 9

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .six 0 6 3 4 5 9

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .six 1 5 0 3 6 9

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .six 1 7 0 3 5 6

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .six 1 8 2 6 7 9

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .six 2 4 0 1 3 7

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .six 2 4 1 5 7 8

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .six 3 7 1 4 5 9

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .six 3 7 1 4 6 9

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .six 6 9 1 2 7 8

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .six 6 9 2 3 4 7

def clause124 : Clause := [(relation124.index facts false).getD []]

def relation125 : Relation := .six 7 8 1 4 6 9

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .six 8 9 1 3 4 5

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .affine (0,3,5,6)

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .affine (0,3,5,8)

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .affine (1,2,3,7)

def clause129 : Clause := [(relation129.index facts true).getD []]

def relation130 : Relation := .affine (1,3,5,6)

def clause130 : Clause := [(relation130.index facts true).getD []]

def relation131 : Relation := .affine (2,4,6,7)

def clause131 : Clause := [(relation131.index facts true).getD []]

def relation132 : Relation := .affine (3,4,7,8)

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .affine (3,6,7,9)

def clause133 : Clause := [(relation133.index facts false).getD []]

def relation134 : Relation := .affine (6,7,8,9)

def clause134 : Clause := [(relation134.index facts false).getD []]

def terms135 : SignedPoly := [((1),[(3,4,9),(3,4,7)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,7,9)])]

def clause135 : Clause := [(terms135.index facts).getD []]

theorem clause135_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause135).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms135 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms135,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms136 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause136 : Clause := [(terms136.index facts).getD []]

theorem clause136_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause136).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms136 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms136,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation137 : Relation := .fan (0,3,5) 8

def clause137 : Clause := [(relation137.index facts true).getD []]

def relation138 : Relation := .fan (0,4,5) 6

def clause138 : Clause := [(relation138.index facts true).getD []]

def relation139 : Relation := .fan (0,5,8) 6

def clause139 : Clause := [(relation139.index facts false).getD []]

def relation140 : Relation := .fan (1,3,5) 8

def clause140 : Clause := [(relation140.index facts true).getD []]

def relation141 : Relation := .fan (2,6,8) 7

def clause141 : Clause := [(relation141.index facts false).getD []]

def relation142 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause142 : Clause := [(relation142.index facts false).getD []]

def relation143 : Relation := .plucker ⟨6,0,1,2,8⟩

def clause143 : Clause := [(relation143.index facts false).getD []]

def relation144 : Relation := .plucker ⟨6,0,1,3,4⟩

def clause144 : Clause := [(relation144.index facts false).getD []]

def relation145 : Relation := .plucker ⟨8,0,3,5,6⟩

def clause145 : Clause := [(relation145.index facts true).getD []]

def relation146 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause146 : Clause := [(relation146.index facts false).getD []]

def relation147 : Relation := .six 0 6 1 4 5 8

def clause147 : Clause := [(relation147.index facts false).getD []]

def relation148 : Relation := .six 0 6 2 3 4 5

def clause148 : Clause := [(relation148.index facts false).getD []]

def relation149 : Relation := .six 0 6 3 4 5 8

def clause149 : Clause := [(relation149.index facts true).getD []]

def relation150 : Relation := .six 5 6 1 4 8 9

def clause150 : Clause := [(relation150.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148, clause149, clause150]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   clause75_holds S hs,
   clause76_holds S hs,
   clause77_holds S hs,
   clause78_holds S hs,
   clause79_holds S hs,
   clause80_holds S hs,
   clause81_holds S hs,
   clause82_holds S hs,
   clause83_holds S hs,
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 false (by decide) (by decide +kernel),
   clause135_holds S hs,
   clause136_holds S hs,
   UpperPairSidePair.equation_clause hs relation137 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation139 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation140 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation141 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation142 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation143 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation144 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation145 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation146 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation147 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation148 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation149 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation150 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 47, 42],⟨areaIndex (4,6,8),false,(278023/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 48, 38],⟨areaIndex (3,8,9),false,(155827/500000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 37, 36],⟨areaIndex (5,6,7),false,(169289/500000)⟩⟩, .regular ⟨.polynomial 3,[88, 83, 87, 85, 30],⟨areaIndex (0,3,6),true,(155219/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[69, 60, 68, 63, 13],⟨areaIndex (2,3,7),true,(127481/1000000)⟩⟩, .regular ⟨.polynomial 5,[99, 50, 1, 77, 34],⟨areaIndex (1,3,6),true,(183069/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[100, 50, 90, 77, 25],⟨areaIndex (0,3,7),true,(28359/250000)⟩⟩, .regular ⟨.polynomial 7,[91, 55, 0, 57, 37],⟨areaIndex (3,5,7),true,(148129/500000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 56, 1, 57, 38],⟨areaIndex (3,6,7),true,(108759/1000000)⟩⟩, .regular ⟨.polynomial 9,[93, 51, 5, 52, 14],⟨areaIndex (0,3,8),true,(34331/250000)⟩⟩,
   .regular ⟨.polynomial 10,[82, 52, 4, 53, 15],⟨areaIndex (1,3,8),true,(18461/125000)⟩⟩, .regular ⟨.polynomial 11,[75, 57, 73, 61, 22],⟨areaIndex (3,5,9),true,(170447/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(170447/500000)⟩, ⟨areaIndex (1,3,8),true,(18461/125000)⟩, ⟨areaIndex (0,3,8),true,(34331/250000)⟩,
   ⟨areaIndex (3,6,7),true,(108759/1000000)⟩, ⟨areaIndex (3,5,7),true,(148129/500000)⟩, ⟨areaIndex (0,3,7),true,(28359/250000)⟩,
   ⟨areaIndex (1,3,6),true,(183069/1000000)⟩, ⟨areaIndex (2,3,7),true,(127481/1000000)⟩, ⟨areaIndex (0,3,6),true,(155219/1000000)⟩,
   ⟨areaIndex (5,6,7),false,(169289/500000)⟩, ⟨areaIndex (3,8,9),false,(155827/500000)⟩, ⟨areaIndex (4,6,8),false,(278023/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[76, 54, 75, 55, 17],⟨areaIndex (2,3,8),true,(79267/500000)⟩⟩, .regular ⟨.polynomial 13,[105, 49, 91, 82, 27],⟨areaIndex (0,5,6),true,(11969/125000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 48, 5, 49, 11],⟨areaIndex (3,7,9),true,(111249/1000000)⟩⟩, .regular ⟨.polynomial 15,[62, 48, 57, 52, 14],⟨areaIndex (3,8,9),true,(24887/200000)⟩⟩,
   .regular ⟨.polynomial 15,[63, 49, 58, 53, 14],⟨areaIndex (4,6,8),true,(111007/1000000)⟩⟩, .regular ⟨.polynomial 16,[105, 71, 95, 91, 31],⟨areaIndex (0,2,9),true,(96199/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[52, 102, 53, 14, 54, 11, 46],⟨areaIndex (5,6,7),true,(70271/500000)⟩⟩, .regular ⟨.polynomial 17,[53, 103, 54, 15, 55, 12, 16],⟨areaIndex (0,3,9),true,(326737/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[95, 102, 77, 113, 89, 106, 47],⟨areaIndex (1,2,6),true,(144257/1000000)⟩⟩, .regular ⟨.polynomial 19,[93, 103, 66, 114, 90, 106, 48],⟨areaIndex (1,3,6),true,(227163/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 115, 90, 107, 93, 105, 41],⟨areaIndex (0,4,7),true,(150119/1000000)⟩⟩, .regular ⟨.polynomial 21,[92, 0, 4, 116, 91, 105, 50],⟨areaIndex (1,6,7),true,(20197/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(20197/200000)⟩, ⟨areaIndex (0,4,7),true,(150119/1000000)⟩, ⟨areaIndex (1,3,6),true,(227163/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(144257/1000000)⟩, ⟨areaIndex (0,3,9),true,(326737/1000000)⟩, ⟨areaIndex (5,6,7),true,(70271/500000)⟩,
   ⟨areaIndex (0,2,9),true,(96199/1000000)⟩, ⟨areaIndex (4,6,8),true,(111007/1000000)⟩, ⟨areaIndex (3,8,9),true,(24887/200000)⟩,
   ⟨areaIndex (3,7,9),true,(111249/1000000)⟩, ⟨areaIndex (0,5,6),true,(11969/125000)⟩, ⟨areaIndex (2,3,8),true,(79267/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[93, 105, 60, 117, 91, 106, 51],⟨areaIndex (1,6,9),true,(4869/20000)⟩⟩, .regular ⟨.polynomial 23,[6, 99, 59, 100, 60, 4, 25],⟨areaIndex (1,2,7),true,(99953/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[87, 97, 82, 99, 85, 98, 50],⟨areaIndex (4,5,7),true,(98989/500000)⟩⟩, .regular ⟨.polynomial 25,[83, 16, 80, 99, 82, 98, 51],⟨areaIndex (5,7,8),true,(77517/500000)⟩⟩,
   .regular ⟨.polynomial 26,[62, 100, 63, 6, 64, 99, 45],⟨areaIndex (5,6,7),true,(32669/200000)⟩⟩, .regular ⟨.polynomial 26,[63, 101, 64, 7, 65, 100, 26],⟨areaIndex (1,3,9),true,(84903/250000)⟩⟩,
   .regular ⟨.polynomial 27,[116, 99, 90, 122, 112, 105, 46],⟨areaIndex (0,2,6),true,(14623/100000)⟩⟩, .regular ⟨.polynomial 28,[116, 100, 80, 123, 113, 103, 47],⟨areaIndex (0,3,6),true,(11271/62500)⟩⟩,
   .regular ⟨.polynomial 29,[114, 99, 70, 124, 113, 101, 48],⟨areaIndex (0,6,9),true,(19467/100000)⟩⟩, .regular ⟨.polynomial 30,[73, 95, 70, 97, 72, 20, 44],⟨areaIndex (5,8,9),true,(88961/500000)⟩⟩,
   .regular ⟨.polynomial 31,[79, 92, 76, 95, 77, 94, 45],⟨areaIndex (5,6,8),true,(74507/500000)⟩⟩, .regular ⟨.polynomial 32,[108, 91, 83, 110, 106, 96, 45],⟨areaIndex (1,4,7),true,(77573/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(77573/500000)⟩, ⟨areaIndex (5,6,8),true,(74507/500000)⟩, ⟨areaIndex (5,8,9),true,(88961/500000)⟩,
   ⟨areaIndex (0,6,9),true,(19467/100000)⟩, ⟨areaIndex (0,3,6),true,(11271/62500)⟩, ⟨areaIndex (0,2,6),true,(14623/100000)⟩,
   ⟨areaIndex (1,3,9),true,(84903/250000)⟩, ⟨areaIndex (5,6,7),true,(32669/200000)⟩, ⟨areaIndex (5,7,8),true,(77517/500000)⟩,
   ⟨areaIndex (4,5,7),true,(98989/500000)⟩, ⟨areaIndex (1,2,7),true,(99953/1000000)⟩, ⟨areaIndex (1,6,9),true,(4869/20000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[129, 81, 118, 108, 127, 86, 65],⟨areaIndex (1,4,6),true,(131399/1000000)⟩⟩, .regular ⟨.polynomial 34,[132, 85, 123, 108, 130, 32, 60],⟨areaIndex (0,3,7),true,(115953/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[108, 80, 107, 85, 1, 81, 56],⟨areaIndex (4,5,6),true,(122201/1000000)⟩⟩, .regular ⟨.polynomial 36,[31, 121, 118, 88, 1, 0, 68],⟨areaIndex (4,6,7),true,(27169/200000)⟩⟩,
   .regular ⟨.polynomial 37,[28, 122, 118, 89, 20, 1, 69],⟨areaIndex (4,6,9),true,(301381/1000000)⟩⟩, .regular ⟨.polynomial 38,[135, 14, 125, 5, 133, 89, 60],⟨areaIndex (0,4,7),true,(33837/200000)⟩⟩,
   .regular ⟨.polynomial 39,[30, 101, 96, 90, 104, 15, 52],⟨areaIndex (4,7,9),true,(33687/250000)⟩⟩, .regular ⟨.polynomial 40,[127, 80, 121, 90, 23, 83, 47],⟨areaIndex (0,4,8),true,(24707/125000)⟩⟩,
   .regular ⟨.polynomial 41,[116, 81, 111, 91, 14, 84, 48],⟨areaIndex (1,4,8),true,(101659/500000)⟩⟩, .regular ⟨.polynomial 42,[109, 82, 99, 92, 107, 85, 49],⟨areaIndex (2,4,8),true,(122877/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[140, 82, 14, 113, 137, 34, 71],⟨areaIndex (1,3,6),true,(29063/125000)⟩⟩, .regular ⟨.polynomial 44,[141, 82, 118, 125, 137, 35, 61],⟨areaIndex (0,3,7),true,(14837/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(14837/125000)⟩, ⟨areaIndex (1,3,6),true,(29063/125000)⟩, ⟨areaIndex (2,4,8),true,(122877/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(101659/500000)⟩, ⟨areaIndex (0,4,8),true,(24707/125000)⟩, ⟨areaIndex (4,7,9),true,(33687/250000)⟩,
   ⟨areaIndex (0,4,7),true,(33837/200000)⟩, ⟨areaIndex (4,6,9),true,(301381/1000000)⟩, ⟨areaIndex (4,6,7),true,(27169/200000)⟩,
   ⟨areaIndex (4,5,6),true,(122201/1000000)⟩, ⟨areaIndex (0,3,7),true,(115953/1000000)⟩, ⟨areaIndex (1,4,6),true,(131399/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[141, 84, 130, 115, 139, 87, 73],⟨areaIndex (1,4,6),true,(69663/500000)⟩⟩, .regular ⟨.polynomial 46,[140, 15, 125, 116, 138, 85, 74],⟨areaIndex (1,6,8),true,(63923/500000)⟩⟩,
   .regular ⟨.polynomial 47,[123, 84, 98, 25, 121, 9, 53],⟨areaIndex (1,4,7),true,(185751/1000000)⟩⟩, .regular ⟨.polynomial 48,[135, 85, 37, 36, 19, 86, 56],⟨areaIndex (0,7,9),true,(39977/250000)⟩⟩,
   .regular ⟨.polynomial 49,[124, 86, 121, 37, 5, 87, 57],⟨areaIndex (1,7,9),true,(21709/125000)⟩⟩, .regular ⟨.polynomial 50,[123, 87, 122, 10, 4, 88, 66],⟨areaIndex (4,5,6),true,(134141/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[104, 105, 115, 38, 118, 91, 65],⟨areaIndex (5,8,9),true,(102857/500000)⟩⟩, .regular ⟨.polynomial 52,[45, 11, 102],⟨areaIndex (0,3,4),true,(21399/50000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 4, 41],⟨areaIndex (0,3,9),true,(389853/1000000)⟩⟩, .regular ⟨.polynomial 54,[139, 43, 3],⟨areaIndex (0,4,5),true,(322893/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[16, 6, 15],⟨areaIndex (0,4,9),true,(463841/1000000)⟩⟩, .regular ⟨.polynomial 56,[45, 136, 30],⟨areaIndex (0,5,7),true,(352097/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(352097/1000000)⟩, ⟨areaIndex (0,4,9),true,(463841/1000000)⟩, ⟨areaIndex (0,4,5),true,(322893/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(389853/1000000)⟩, ⟨areaIndex (0,3,4),true,(21399/50000)⟩, ⟨areaIndex (5,8,9),true,(102857/500000)⟩,
   ⟨areaIndex (4,5,6),true,(134141/1000000)⟩, ⟨areaIndex (1,7,9),true,(21709/125000)⟩, ⟨areaIndex (0,7,9),true,(39977/250000)⟩,
   ⟨areaIndex (1,4,7),true,(185751/1000000)⟩, ⟨areaIndex (1,6,8),true,(63923/500000)⟩, ⟨areaIndex (1,4,6),true,(69663/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 57,[46, 136, 25],⟨areaIndex (0,5,8),true,(168883/500000)⟩⟩, .regular ⟨.polynomial 58,[35, 10, 120],⟨areaIndex (1,2,4),true,(23669/62500)⟩⟩,
   .regular ⟨.polynomial 59,[41, 131, 119],⟨areaIndex (1,2,5),true,(330257/1000000)⟩⟩, .regular ⟨.polynomial 60,[52, 18, 110],⟨areaIndex (1,3,4),true,(222003/500000)⟩⟩,
   .regular ⟨.polynomial 61,[135, 11, 49],⟨areaIndex (1,3,9),true,(377921/1000000)⟩⟩, .regular ⟨.polynomial 62,[16, 134, 11],⟨areaIndex (1,4,5),true,(366467/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[15, 13, 23],⟨areaIndex (1,4,9),true,(494171/1000000)⟩⟩, .regular ⟨.polynomial 64,[136, 43, 38],⟨areaIndex (1,5,7),true,(35733/100000)⟩⟩,
   .regular ⟨.polynomial 65,[137, 18, 33],⟨areaIndex (1,5,8),true,(18493/50000)⟩⟩, .regular ⟨.polynomial 66,[135, 16, 101],⟨areaIndex (1,8,9),true,(44959/125000)⟩⟩,
   .regular ⟨.polynomial 67,[57, 24, 117],⟨areaIndex (2,3,4),true,(374411/1000000)⟩⟩, .regular ⟨.polynomial 68,[118, 113, 54],⟨areaIndex (3,4,6),true,(297007/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(297007/1000000)⟩, ⟨areaIndex (2,3,4),true,(374411/1000000)⟩, ⟨areaIndex (1,8,9),true,(44959/125000)⟩,
   ⟨areaIndex (1,5,8),true,(18493/50000)⟩, ⟨areaIndex (1,5,7),true,(35733/100000)⟩, ⟨areaIndex (1,4,9),true,(494171/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(366467/1000000)⟩, ⟨areaIndex (1,3,9),true,(377921/1000000)⟩, ⟨areaIndex (1,3,4),true,(222003/500000)⟩,
   ⟨areaIndex (1,2,5),true,(330257/1000000)⟩, ⟨areaIndex (1,2,4),true,(23669/62500)⟩, ⟨areaIndex (0,5,8),true,(168883/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 69,[119, 56, 109],⟨areaIndex (3,4,9),true,(62087/200000)⟩⟩, .regular ⟨.polynomial 70,[116, 115, 38],⟨areaIndex (3,5,6),true,(167507/500000)⟩⟩,
   .regular ⟨.polynomial 71,[117, 115, 46],⟨areaIndex (3,5,7),true,(170517/500000)⟩⟩, .regular ⟨.polynomial 72,[118, 59, 20],⟨areaIndex (3,5,9),true,(423149/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[36, 33, 110],⟨areaIndex (4,6,9),true,(363593/1000000)⟩⟩, .regular ⟨.polynomial 74,[48, 112, 111],⟨areaIndex (5,6,9),true,(69869/200000)⟩⟩,
   .support 75 ⟨areaIndex (0,3,4), areaIndex (3,4,7), areaIndex (0,4,7), (1023/1000)⟩ [22, 85] ⟨areaIndex (0,4,7),true,(228997/1000000)⟩, .support 76 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [127, 85] ⟨areaIndex (4,7,9),true,(35819/250000)⟩,
   .regular ⟨.polynomial 77,[130],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 78,[10],⟨areaIndex (2,4,5),false,(625589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[111, 125, 21, 72, 174, 101],⟨areaIndex (1,5,8),false,(28849/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[112, 126, 22, 73, 65, 145, 137],⟨areaIndex (2,8,9),true,(61179/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(61179/500000)⟩, ⟨areaIndex (1,5,8),false,(28849/40000)⟩, ⟨areaIndex (2,4,5),false,(625589/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,7,9),true,(35819/250000)⟩, ⟨areaIndex (0,4,7),true,(228997/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(69869/200000)⟩, ⟨areaIndex (4,6,9),true,(363593/1000000)⟩, ⟨areaIndex (3,5,9),true,(423149/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(170517/500000)⟩, ⟨areaIndex (3,5,6),true,(167507/500000)⟩, ⟨areaIndex (3,4,9),true,(62087/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,5,9, true⟩,[113, 127, 23, 74, 162, 88],⟨areaIndex (5,8,9),false,(26117/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[112, 31, 71, 167, 180, 23, 22],⟨areaIndex (1,2,6),true,(176741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,3, false⟩,[113, 32, 72, 168, 180, 22, 158],⟨areaIndex (1,3,6),true,(303591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[114, 33, 73, 169, 177, 36, 19],⟨areaIndex (1,6,7),true,(74851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[115, 34, 74, 170, 177, 43, 19],⟨areaIndex (1,6,8),true,(83951/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,9, false⟩,[116, 35, 75, 171, 177, 22, 156],⟨areaIndex (1,6,9),true,(10153/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,2,3, false⟩,[117, 36, 76, 172, 177, 19, 154],⟨areaIndex (2,3,6),true,(106703/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,3,7, true⟩,[118, 37, 77, 173, 43, 139, 16],⟨areaIndex (3,6,7),true,(179741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[118, 12, 40, 13, 187, 30, 166],⟨areaIndex (1,2,7),true,(36227/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[118, 15, 60, 79, 35, 132],⟨areaIndex (4,5,6),true,(9399/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,4,8, true⟩,[119, 16, 61, 80, 50, 134, 131],⟨areaIndex (4,6,8),true,(6727/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,5,8, true⟩,[120, 17, 62, 81, 34, 40],⟨areaIndex (5,6,8),true,(78223/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(78223/500000)⟩, ⟨areaIndex (4,6,8),true,(6727/50000)⟩, ⟨areaIndex (4,5,6),true,(9399/62500)⟩,
   ⟨areaIndex (1,2,7),true,(36227/250000)⟩, ⟨areaIndex (3,6,7),true,(179741/1000000)⟩, ⟨areaIndex (2,3,6),true,(106703/250000)⟩,
   ⟨areaIndex (1,6,9),true,(10153/40000)⟩, ⟨areaIndex (1,6,8),true,(83951/500000)⟩, ⟨areaIndex (1,6,7),true,(74851/500000)⟩,
   ⟨areaIndex (1,3,6),true,(303591/1000000)⟩, ⟨areaIndex (1,2,6),true,(176741/1000000)⟩, ⟨areaIndex (5,8,9),false,(26117/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[121, 131, 44, 36, 52, 136, 133],⟨areaIndex (4,7,8),true,(52029/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[120, 156, 46, 4, 32, 159, 24],⟨areaIndex (3,7,9),true,(167761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[121, 157, 47, 5, 28, 14, 135],⟨areaIndex (7,8,9),true,(16499/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 6,2,9, false⟩,[118, 25, 168, 12, 173, 161, 153],⟨areaIndex (2,6,9),true,(37507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[117, 2, 47, 171, 193, 44, 41],⟨areaIndex (0,4,7),true,(31737/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[118, 3, 48, 172, 192, 69, 68],⟨areaIndex (0,6,7),true,(63989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[119, 4, 49, 173, 53, 30, 25],⟨areaIndex (4,6,7),true,(12991/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,9, true⟩,[119, 9, 172, 54, 38, 30, 27],⟨areaIndex (3,6,9),true,(34899/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,8,9, false⟩,[21, 8, 15, 173, 116, 19],⟨areaIndex (6,8,9),false,(137241/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,0,3, true⟩,[119, 27, 15, 174, 199, 134, 48],⟨areaIndex (0,3,6),false,(366497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,0,5, true⟩,[120, 28, 16, 175, 198, 184],⟨areaIndex (0,5,6),true,(51337/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,1,3, true⟩,[121, 29, 17, 176, 126, 42],⟨areaIndex (1,3,6),false,(489507/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,6),false,(489507/1000000)⟩, ⟨areaIndex (0,5,6),true,(51337/500000)⟩, ⟨areaIndex (0,3,6),false,(366497/1000000)⟩,
   ⟨areaIndex (6,8,9),false,(137241/250000)⟩, ⟨areaIndex (3,6,9),true,(34899/100000)⟩, ⟨areaIndex (4,6,7),true,(12991/62500)⟩,
   ⟨areaIndex (0,6,7),true,(63989/500000)⟩, ⟨areaIndex (0,4,7),true,(31737/125000)⟩, ⟨areaIndex (2,6,9),true,(37507/250000)⟩,
   ⟨areaIndex (7,8,9),true,(16499/125000)⟩, ⟨areaIndex (3,7,9),true,(167761/1000000)⟩, ⟨areaIndex (4,7,8),true,(52029/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 6,3,9, false⟩,[122, 30, 18, 177, 125, 112],⟨areaIndex (3,6,9),false,(689383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,4,5, false⟩,[123, 31, 19, 178, 43, 148],⟨areaIndex (4,5,6),true,(15557/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[28, 83, 166, 169, 39, 174],⟨areaIndex (2,3,7),true,(158829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[29, 84, 167, 170, 173, 38, 35],⟨areaIndex (3,7,9),true,(174403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,1,4, false⟩,[120, 17, 154, 159, 132, 63],⟨areaIndex (1,4,8),false,(403667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,3,9, true⟩,[121, 18, 155, 160, 40, 9],⟨areaIndex (3,8,9),true,(66081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,6, true⟩,[120, 151, 0, 161, 82, 196, 81],⟨areaIndex (0,6,8),true,(401/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,6, true⟩,[121, 152, 1, 162, 28, 66, 25],⟨areaIndex (1,6,8),true,(9571/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[122, 153, 2, 163, 5, 175, 168],⟨areaIndex (2,7,8),true,(105301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[123, 154, 3, 164, 43, 7, 39],⟨areaIndex (5,6,8),true,(56329/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,3, false⟩,[123, 0, 160, 161, 202, 86],⟨areaIndex (0,3,8),true,(70693/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,7, false⟩,[124, 1, 161, 162, 71, 59, 17],⟨areaIndex (0,7,8),true,(157939/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(157939/1000000)⟩, ⟨areaIndex (0,3,8),true,(70693/500000)⟩, ⟨areaIndex (5,6,8),true,(56329/250000)⟩,
   ⟨areaIndex (2,7,8),true,(105301/1000000)⟩, ⟨areaIndex (1,6,8),true,(9571/50000)⟩, ⟨areaIndex (0,6,8),true,(401/3125)⟩,
   ⟨areaIndex (3,8,9),true,(66081/500000)⟩, ⟨areaIndex (1,4,8),false,(403667/1000000)⟩, ⟨areaIndex (3,7,9),true,(174403/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(158829/1000000)⟩, ⟨areaIndex (4,5,6),true,(15557/100000)⟩, ⟨areaIndex (3,6,9),false,(689383/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,1,3, false⟩,[125, 2, 162, 163, 192, 33],⟨areaIndex (1,3,8),true,(167177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[126, 3, 163, 164, 192, 53, 33],⟨areaIndex (1,7,8),true,(144913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,3, false⟩,[127, 4, 164, 165, 186, 31],⟨areaIndex (2,3,8),true,(181243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,5, false⟩,[128, 5, 165, 166, 42, 180],⟨areaIndex (2,5,8),false,(4789/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[129, 6, 166, 167, 186, 178, 24],⟨areaIndex (2,8,9),true,(132299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[16, 159, 13, 33, 219, 216, 213],⟨areaIndex (0,1,7),true,(103951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,2,6, true⟩,[17, 160, 14, 34, 35, 26],⟨areaIndex (2,6,7),true,(48347/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,3,4, true⟩,[18, 161, 15, 35, 135, 133],⟨areaIndex (3,4,7),false,(422011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[129, 162, 48, 25, 214, 97, 110],⟨areaIndex (0,2,7),true,(161549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,1,2, false⟩,[129, 163, 164, 100, 66, 43, 203],⟨areaIndex (1,2,7),true,(37477/250000)⟩⟩,
   .regular ⟨.polynomial 79,[15, 172],⟨areaIndex (0,3,5),true,(72817/100000)⟩⟩, .regular ⟨.polynomial 80,[29, 165],⟨areaIndex (0,5,9),true,(181957/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(181957/250000)⟩, ⟨areaIndex (0,3,5),true,(72817/100000)⟩, ⟨areaIndex (1,2,7),true,(37477/250000)⟩,
   ⟨areaIndex (0,2,7),true,(161549/1000000)⟩, ⟨areaIndex (3,4,7),false,(422011/1000000)⟩, ⟨areaIndex (2,6,7),true,(48347/500000)⟩,
   ⟨areaIndex (0,1,7),true,(103951/1000000)⟩, ⟨areaIndex (2,8,9),true,(132299/1000000)⟩, ⟨areaIndex (2,5,8),false,(4789/8000)⟩,
   ⟨areaIndex (2,3,8),true,(181243/1000000)⟩, ⟨areaIndex (1,7,8),true,(144913/1000000)⟩, ⟨areaIndex (1,3,8),true,(167177/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 81,[16, 174],⟨areaIndex (1,3,5),true,(79127/100000)⟩⟩, .regular ⟨.polynomial 82,[45, 167],⟨areaIndex (1,5,9),true,(46847/62500)⟩⟩,
   .regular ⟨.polynomial 83,[17, 175],⟨areaIndex (2,3,5),true,(705151/1000000)⟩⟩, .regular ⟨.polynomial 84,[6, 34, 194],⟨areaIndex (0,2,4),true,(101689/200000)⟩⟩,
   .regular ⟨.polynomial 85,[17, 92, 183],⟨areaIndex (0,3,4),true,(216021/500000)⟩⟩, .regular ⟨.polynomial 86,[89, 85, 25],⟨areaIndex (0,3,9),true,(453007/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[37, 86, 58],⟨areaIndex (0,4,9),true,(13927/25000)⟩⟩, .regular ⟨.polynomial 88,[32, 37, 110],⟨areaIndex (0,5,7),true,(393997/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[165, 33, 62],⟨areaIndex (0,6,9),false,(214059/500000)⟩⟩, .regular ⟨.polynomial 90,[21, 89, 42],⟨areaIndex (0,8,9),true,(449839/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[12, 20, 25],⟨areaIndex (1,2,8),true,(200061/500000)⟩⟩, .regular ⟨.polynomial 92,[22, 98, 190],⟨areaIndex (1,3,4),true,(92699/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(92699/200000)⟩, ⟨areaIndex (1,2,8),true,(200061/500000)⟩, ⟨areaIndex (0,8,9),true,(449839/1000000)⟩,
   ⟨areaIndex (0,6,9),false,(214059/500000)⟩, ⟨areaIndex (0,5,7),true,(393997/1000000)⟩, ⟨areaIndex (0,4,9),true,(13927/25000)⟩,
   ⟨areaIndex (0,3,9),true,(453007/1000000)⟩, ⟨areaIndex (0,3,4),true,(216021/500000)⟩, ⟨areaIndex (0,2,4),true,(101689/200000)⟩,
   ⟨areaIndex (2,3,5),true,(705151/1000000)⟩, ⟨areaIndex (1,5,9),true,(46847/62500)⟩, ⟨areaIndex (1,3,5),true,(79127/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 93,[215, 91, 32],⟨areaIndex (1,3,9),true,(17643/40000)⟩⟩, .regular ⟨.polynomial 94,[214, 57, 116],⟨areaIndex (1,5,7),true,(406047/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[215, 30, 28],⟨areaIndex (1,5,8),true,(63717/125000)⟩⟩, .regular ⟨.polynomial 96,[25, 94, 48],⟨areaIndex (1,8,9),true,(450577/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[25, 102, 195],⟨areaIndex (2,3,4),true,(1241/3125)⟩⟩, .regular ⟨.polynomial 98,[38, 22, 57],⟨areaIndex (2,3,6),true,(6801/15625)⟩⟩,
   .regular ⟨.polynomial 0,[197, 192, 55],⟨areaIndex (3,4,6),true,(16027/50000)⟩⟩, .regular ⟨.polynomial 99,[198, 192, 54],⟨areaIndex (3,4,7),true,(145029/500000)⟩⟩,
   .regular ⟨.polynomial 1,[199, 38, 189],⟨areaIndex (3,4,9),true,(159081/500000)⟩⟩, .regular ⟨.polynomial 100,[196, 195, 35],⟨areaIndex (3,5,6),true,(102829/250000)⟩⟩,
   .regular ⟨.polynomial 101,[197, 40, 99],⟨areaIndex (3,5,9),true,(107719/250000)⟩⟩, .regular ⟨.polynomial 102,[63, 43, 189],⟨areaIndex (3,6,9),true,(55893/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(55893/125000)⟩, ⟨areaIndex (3,5,9),true,(107719/250000)⟩, ⟨areaIndex (3,5,6),true,(102829/250000)⟩,
   ⟨areaIndex (3,4,9),true,(159081/500000)⟩, ⟨areaIndex (3,4,7),true,(145029/500000)⟩, ⟨areaIndex (3,4,6),true,(16027/50000)⟩,
   ⟨areaIndex (2,3,6),true,(6801/15625)⟩, ⟨areaIndex (2,3,4),true,(1241/3125)⟩, ⟨areaIndex (1,8,9),true,(450577/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(63717/125000)⟩, ⟨areaIndex (1,5,7),true,(406047/1000000)⟩, ⟨areaIndex (1,3,9),true,(17643/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 103,[53, 76, 190],⟨areaIndex (4,6,9),true,(111033/250000)⟩⟩, .regular ⟨.polynomial 104,[252, 25, 249, 139, 188],⟨areaIndex (0,1,9),true,(98767/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[252, 240, 249, 21, 52],⟨areaIndex (0,1,4),true,(2392/15625)⟩⟩, .regular ⟨.polynomial 106,[250, 17, 1, 44, 18],⟨areaIndex (0,1,8),true,(127321/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[23, 53, 29, 242, 187],⟨areaIndex (0,3,6),true,(189911/1000000)⟩⟩, .regular ⟨.polynomial 107,[256, 27, 253, 235, 183],⟨areaIndex (0,1,9),true,(100991/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[31, 204, 1, 205, 167],⟨areaIndex (0,3,8),true,(7423/50000)⟩⟩, .regular ⟨.polynomial 10,[30, 205, 76, 206, 168],⟨areaIndex (1,3,8),true,(88523/500000)⟩⟩,
   .regular ⟨.polynomial 12,[29, 206, 14, 207, 169],⟨areaIndex (2,3,8),true,(184413/1000000)⟩⟩, .regular ⟨.polynomial 108,[13, 207, 212, 73, 173],⟨areaIndex (3,7,8),true,(94157/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[213, 10, 13, 208, 174],⟨areaIndex (3,8,9),true,(153383/1000000)⟩⟩, .regular ⟨.polynomial 110,[16, 204, 214, 10, 173],⟨areaIndex (4,6,8),true,(142899/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(142899/1000000)⟩, ⟨areaIndex (3,8,9),true,(153383/1000000)⟩, ⟨areaIndex (3,7,8),true,(94157/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(184413/1000000)⟩, ⟨areaIndex (1,3,8),true,(88523/500000)⟩, ⟨areaIndex (0,3,8),true,(7423/50000)⟩,
   ⟨areaIndex (0,1,9),true,(100991/1000000)⟩, ⟨areaIndex (0,3,6),true,(189911/1000000)⟩, ⟨areaIndex (0,1,8),true,(127321/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(2392/15625)⟩, ⟨areaIndex (0,1,9),true,(98767/1000000)⟩, ⟨areaIndex (4,6,9),true,(111033/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 111,[259, 14, 7, 237, 60],⟨areaIndex (0,5,6),true,(4569/40000)⟩⟩, .regular ⟨.polynomial 112,[251, 15, 0, 18, 63],⟨areaIndex (4,5,6),true,(102137/500000)⟩⟩,
   .regular ⟨.polynomial 22,[239, 31, 92, 11, 36, 252, 197],⟨areaIndex (1,6,9),true,(148261/500000)⟩⟩, .regular ⟨.polynomial 113,[27, 2, 221, 262, 38, 253, 187],⟨areaIndex (0,3,6),true,(100799/500000)⟩⟩,
   .regular ⟨.polynomial 114,[17, 263, 38, 0, 27, 3, 191],⟨areaIndex (0,6,9),true,(243959/1000000)⟩⟩, .regular ⟨.polynomial 115,[223, 0, 18, 255, 20, 4, 67],⟨areaIndex (4,5,9),true,(135201/500000)⟩⟩,
   .regular ⟨.polynomial 24,[235, 245, 230, 30, 233, 41, 198],⟨areaIndex (4,5,7),true,(220777/1000000)⟩⟩, .regular ⟨.polynomial 26,[209, 42, 210, 88, 97, 246, 192],⟨areaIndex (5,6,7),true,(190799/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[39, 245, 25, 268, 258, 43, 192],⟨areaIndex (0,3,6),true,(214123/1000000)⟩⟩, .regular ⟨.polynomial 28,[40, 246, 26, 269, 259, 44, 71],⟨areaIndex (1,4,5),true,(195879/500000)⟩⟩,
   .regular ⟨.polynomial 116,[1, 44, 22, 270, 40, 247, 197],⟨areaIndex (0,6,9),true,(123317/500000)⟩⟩, .regular ⟨.polynomial 117,[25, 53, 10, 250, 2, 33, 208],⟨areaIndex (1,6,7),true,(159433/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(159433/1000000)⟩, ⟨areaIndex (0,6,9),true,(123317/500000)⟩, ⟨areaIndex (1,4,5),true,(195879/500000)⟩,
   ⟨areaIndex (0,3,6),true,(214123/1000000)⟩, ⟨areaIndex (5,6,7),true,(190799/1000000)⟩, ⟨areaIndex (4,5,7),true,(220777/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(135201/500000)⟩, ⟨areaIndex (0,6,9),true,(243959/1000000)⟩, ⟨areaIndex (0,3,6),true,(100799/500000)⟩,
   ⟨areaIndex (1,6,9),true,(148261/500000)⟩, ⟨areaIndex (4,5,6),true,(102137/500000)⟩, ⟨areaIndex (0,5,6),true,(4569/40000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 118,[214, 37, 232, 64, 80, 58, 192],⟨areaIndex (2,6,7),true,(11463/100000)⟩⟩, .regular ⟨.polynomial 119,[275, 240, 252, 45, 55, 32, 204],⟨areaIndex (0,3,7),true,(33669/250000)⟩⟩,
   .regular ⟨.polynomial 120,[36, 136, 60, 243, 35, 241, 205],⟨areaIndex (5,7,8),true,(4969/25000)⟩⟩, .regular ⟨.polynomial 33,[24, 29, 265, 50, 274, 233, 212],⟨areaIndex (1,4,6),true,(164979/1000000)⟩⟩,
   .regular ⟨.polynomial 121,[6, 72, 10, 255, 50, 32, 199],⟨areaIndex (3,5,7),true,(361537/1000000)⟩⟩, .regular ⟨.polynomial 122,[1, 73, 28, 256, 14, 33, 200],⟨areaIndex (3,6,7),true,(45379/250000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 268, 46, 35, 4, 16, 215],⟨areaIndex (4,6,7),true,(4259/20000)⟩⟩, .regular ⟨.polynomial 39,[32, 246, 241, 35, 249, 12, 106],⟨areaIndex (4,7,9),true,(156041/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[57, 225, 56, 235, 50, 228, 192],⟨areaIndex (0,4,8),true,(220049/1000000)⟩⟩, .regular ⟨.polynomial 41,[56, 226, 55, 236, 44, 229, 76],⟨areaIndex (3,5,9),true,(91321/200000)⟩⟩,
   .regular ⟨.polynomial 41,[57, 227, 56, 237, 45, 230, 194],⟨areaIndex (1,4,8),true,(57113/250000)⟩⟩, .regular ⟨.polynomial 42,[56, 228, 245, 238, 253, 231, 195],⟨areaIndex (2,4,8),true,(62081/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(62081/500000)⟩, ⟨areaIndex (1,4,8),true,(57113/250000)⟩, ⟨areaIndex (3,5,9),true,(91321/200000)⟩,
   ⟨areaIndex (0,4,8),true,(220049/1000000)⟩, ⟨areaIndex (4,7,9),true,(156041/1000000)⟩, ⟨areaIndex (4,6,7),true,(4259/20000)⟩,
   ⟨areaIndex (3,6,7),true,(45379/250000)⟩, ⟨areaIndex (3,5,7),true,(361537/1000000)⟩, ⟨areaIndex (1,4,6),true,(164979/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(4969/25000)⟩, ⟨areaIndex (0,3,7),true,(33669/250000)⟩, ⟨areaIndex (2,6,7),true,(11463/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 44,[286, 227, 263, 60, 66, 2, 206],⟨areaIndex (0,3,7),true,(138703/1000000)⟩⟩, .regular ⟨.polynomial 45,[34, 115, 275, 59, 284, 19, 218],⟨areaIndex (1,4,6),true,(168537/1000000)⟩⟩,
   .regular ⟨.polynomial 123,[77, 23, 72, 94, 51, 228, 89],⟨areaIndex (1,2,7),true,(82133/500000)⟩⟩, .regular ⟨.polynomial 47,[51, 229, 43, 24, 266, 38, 86],⟨areaIndex (1,4,7),true,(247203/1000000)⟩⟩,
   .regular ⟨.polynomial 124,[47, 230, 44, 96, 255, 40, 197],⟨areaIndex (2,3,7),true,(179693/1000000)⟩⟩, .regular ⟨.polynomial 125,[3, 98, 40, 75, 26, 100, 212],⟨areaIndex (6,7,8),true,(136599/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[67, 232, 29, 86, 21, 233, 203],⟨areaIndex (0,7,9),true,(93507/500000)⟩⟩, .regular ⟨.polynomial 49,[66, 233, 268, 87, 112, 234, 204],⟨areaIndex (1,7,9),true,(205249/1000000)⟩⟩,
   .regular ⟨.polynomial 126,[250, 52, 22, 33, 67, 237, 220],⟨areaIndex (5,8,9),true,(39/160)⟩⟩, .regular ⟨.polynomial 52,[38, 12, 248],⟨areaIndex (0,3,4),true,(461509/1000000)⟩⟩,
   .regular ⟨.polynomial 127,[25, 33, 48],⟨areaIndex (0,3,5),true,(46229/62500)⟩⟩, .regular ⟨.polynomial 127,[232, 26, 34],⟨areaIndex (3,5,6),false,(551789/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,6),false,(551789/1000000)⟩, ⟨areaIndex (0,3,5),true,(46229/62500)⟩, ⟨areaIndex (0,3,4),true,(461509/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(39/160)⟩, ⟨areaIndex (1,7,9),true,(205249/1000000)⟩, ⟨areaIndex (0,7,9),true,(93507/500000)⟩,
   ⟨areaIndex (6,7,8),true,(136599/1000000)⟩, ⟨areaIndex (2,3,7),true,(179693/1000000)⟩, ⟨areaIndex (1,4,7),true,(247203/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(82133/500000)⟩, ⟨areaIndex (1,4,6),true,(168537/1000000)⟩, ⟨areaIndex (0,3,7),true,(138703/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 128,[233, 41, 247],⟨areaIndex (0,5,8),false,(638677/1000000)⟩⟩, .regular ⟨.polynomial 53,[12, 6, 93],⟨areaIndex (0,3,9),true,(12503/25000)⟩⟩,
   .regular ⟨.polynomial 54,[288, 37, 36],⟨areaIndex (0,4,5),true,(411499/1000000)⟩⟩, .regular ⟨.polynomial 57,[38, 92, 89],⟨areaIndex (0,5,8),true,(467861/1000000)⟩⟩,
   .regular ⟨.polynomial 129,[13, 279, 11],⟨areaIndex (1,2,3),true,(436959/1000000)⟩⟩, .regular ⟨.polynomial 58,[14, 13, 268],⟨areaIndex (1,2,4),true,(504469/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[46, 19, 257],⟨areaIndex (1,3,4),true,(249249/500000)⟩⟩, .regular ⟨.polynomial 130,[124, 280, 57],⟨areaIndex (1,3,5),true,(807907/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[283, 12, 100],⟨areaIndex (1,3,9),true,(118163/250000)⟩⟩, .regular ⟨.polynomial 62,[19, 282, 43],⟨areaIndex (1,4,5),true,(465811/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[18, 14, 26],⟨areaIndex (1,4,9),true,(608493/1000000)⟩⟩, .regular ⟨.polynomial 64,[284, 35, 39],⟨areaIndex (1,5,7),true,(13851/31250)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(13851/31250)⟩, ⟨areaIndex (1,4,9),true,(608493/1000000)⟩, ⟨areaIndex (1,4,5),true,(465811/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(118163/250000)⟩, ⟨areaIndex (1,3,5),true,(807907/1000000)⟩, ⟨areaIndex (1,3,4),true,(249249/500000)⟩,
   ⟨areaIndex (1,2,4),true,(504469/1000000)⟩, ⟨areaIndex (1,2,3),true,(436959/1000000)⟩, ⟨areaIndex (0,5,8),true,(467861/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(411499/1000000)⟩, ⟨areaIndex (0,3,9),true,(12503/25000)⟩, ⟨areaIndex (0,5,8),false,(638677/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 66,[94, 16, 117],⟨areaIndex (1,8,9),true,(241077/500000)⟩⟩, .regular ⟨.polynomial 67,[52, 25, 264],⟨areaIndex (2,3,4),true,(16063/40000)⟩⟩,
   .regular ⟨.polynomial 131,[277, 37, 31],⟨areaIndex (2,4,6),true,(21029/50000)⟩⟩, .regular ⟨.polynomial 68,[266, 261, 51],⟨areaIndex (3,4,6),true,(328899/1000000)⟩⟩,
   .regular ⟨.polynomial 132,[267, 54, 123],⟨areaIndex (3,4,7),true,(58243/200000)⟩⟩, .regular ⟨.polynomial 69,[268, 54, 258],⟨areaIndex (3,4,9),true,(339383/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[18, 265, 264],⟨areaIndex (5,6,8),false,(365789/1000000)⟩⟩, .regular ⟨.polynomial 71,[266, 57, 40],⟨areaIndex (3,5,7),true,(385917/1000000)⟩⟩,
   .regular ⟨.polynomial 133,[38, 112, 258],⟨areaIndex (3,6,9),true,(448919/1000000)⟩⟩, .regular ⟨.polynomial 73,[38, 37, 259],⟨areaIndex (4,6,9),true,(461991/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[50, 261, 260],⟨areaIndex (5,6,9),true,(376799/1000000)⟩⟩, .regular ⟨.polynomial 134,[29, 261, 128],⟨areaIndex (6,8,9),true,(361591/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (6,8,9),true,(361591/1000000)⟩, ⟨areaIndex (5,6,9),true,(376799/1000000)⟩, ⟨areaIndex (4,6,9),true,(461991/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(448919/1000000)⟩, ⟨areaIndex (3,5,7),true,(385917/1000000)⟩, ⟨areaIndex (5,6,8),false,(365789/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(339383/1000000)⟩, ⟨areaIndex (3,4,7),true,(58243/200000)⟩, ⟨areaIndex (3,4,6),true,(328899/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(21029/50000)⟩, ⟨areaIndex (2,3,4),true,(16063/40000)⟩, ⟨areaIndex (1,8,9),true,(241077/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.support 75 ⟨areaIndex (0,3,4), areaIndex (3,4,7), areaIndex (0,4,7), (1023/1000)⟩ [26, 100] ⟨areaIndex (0,4,7),true,(2169/8000)⟩, .support 135 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [7, 101] ⟨areaIndex (3,7,9),true,(199379/1000000)⟩,
   .regular ⟨.polynomial 136,[21],⟨areaIndex (1,2,5),true,(436959/1000000)⟩⟩, .regular ⟨.polynomial 78,[13],⟨areaIndex (2,4,5),false,(23937/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,9, false⟩,[261, 78, 63, 55, 70, 19, 98],⟨areaIndex (1,6,9),true,(307009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,4,5, false⟩,[262, 79, 64, 56, 26, 283],⟨areaIndex (4,5,6),true,(25547/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[263, 277, 26, 71, 326, 253],⟨areaIndex (1,5,8),false,(708697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[262, 1, 66, 317, 330, 25, 4],⟨areaIndex (1,2,6),true,(5671/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,3, false⟩,[263, 2, 67, 318, 330, 25, 24],⟨areaIndex (1,3,6),true,(66983/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[264, 3, 68, 319, 111, 41, 21],⟨areaIndex (1,6,7),true,(185141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[265, 4, 69, 320, 78, 47, 91],⟨areaIndex (1,6,8),true,(51789/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,3,7, true⟩,[266, 5, 70, 321, 46, 18, 15],⟨areaIndex (3,6,7),true,(207177/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(207177/1000000)⟩, ⟨areaIndex (1,6,8),true,(51789/250000)⟩, ⟨areaIndex (1,6,7),true,(185141/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(66983/200000)⟩, ⟨areaIndex (1,2,6),true,(5671/25000)⟩, ⟨areaIndex (1,5,8),false,(708697/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(25547/125000)⟩, ⟨areaIndex (1,6,9),true,(307009/1000000)⟩, ⟨areaIndex (2,4,5),false,(23937/40000)⟩,
   ⟨areaIndex (1,2,5),true,(436959/1000000)⟩, ⟨areaIndex (3,7,9),true,(199379/1000000)⟩, ⟨areaIndex (0,4,7),true,(2169/8000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[266, 52, 41, 11, 335, 30, 314],⟨areaIndex (1,2,7),true,(18043/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,4,9, false⟩,[36, 123, 126, 72, 267, 243, 278],⟨areaIndex (4,6,9),false,(660157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,3, true⟩,[267, 15, 63, 73, 271, 36],⟨areaIndex (0,3,6),false,(324207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[268, 16, 64, 74, 36, 69],⟨areaIndex (4,5,6),true,(211261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,4,8, true⟩,[269, 17, 65, 75, 55, 284, 281],⟨areaIndex (4,6,8),true,(147391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,5,8, true⟩,[270, 18, 66, 76, 37, 44],⟨areaIndex (5,6,8),true,(231931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[269, 305, 50, 5, 29, 121, 283],⟨areaIndex (7,8,9),true,(76083/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 6,2,5, true⟩,[266, 93, 316, 10, 269, 112],⟨areaIndex (2,5,6),false,(74869/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 6,2,9, false⟩,[267, 94, 317, 11, 322, 310, 302],⟨areaIndex (2,6,9),true,(19489/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[266, 19, 49, 320, 340, 72, 70],⟨areaIndex (0,6,7),true,(148613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[267, 20, 50, 321, 56, 30, 24],⟨areaIndex (4,6,7),true,(254063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,6,8, true⟩,[268, 21, 51, 322, 12, 293, 23],⟨areaIndex (6,7,8),true,(160817/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(160817/1000000)⟩, ⟨areaIndex (4,6,7),true,(254063/1000000)⟩, ⟨areaIndex (0,6,7),true,(148613/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(19489/125000)⟩, ⟨areaIndex (2,5,6),false,(74869/200000)⟩, ⟨areaIndex (7,8,9),true,(76083/500000)⟩,
   ⟨areaIndex (5,6,8),true,(231931/1000000)⟩, ⟨areaIndex (4,6,8),true,(147391/1000000)⟩, ⟨areaIndex (4,5,6),true,(211261/1000000)⟩,
   ⟨areaIndex (0,3,6),false,(324207/1000000)⟩, ⟨areaIndex (4,6,9),false,(660157/1000000)⟩, ⟨areaIndex (1,2,7),true,(18043/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 6,2,3, false⟩,[268, 8, 321, 58, 43, 34, 117],⟨areaIndex (2,3,6),true,(19561/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,2,8, true⟩,[18, 7, 14, 322, 274, 129],⟨areaIndex (2,6,8),false,(539523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,1,3, true⟩,[268, 27, 21, 323, 273, 41],⟨areaIndex (1,3,6),false,(451419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,1,4, true⟩,[269, 28, 22, 324, 271, 40],⟨areaIndex (1,4,6),false,(69329/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,4,5, false⟩,[270, 29, 23, 325, 42, 82],⟨areaIndex (4,5,6),true,(13271/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,5,6, true⟩,[3, 5, 140, 76, 9, 34],⟨areaIndex (5,6,7),false,(59893/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,3,9, true⟩,[266, 13, 300, 305, 36, 33],⟨areaIndex (3,8,9),true,(19749/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[265, 296, 0, 306, 56, 52, 127],⟨areaIndex (0,5,8),true,(26597/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,6, true⟩,[266, 297, 1, 307, 83, 342, 81],⟨areaIndex (0,6,8),true,(28869/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[267, 298, 2, 308, 49, 47, 127],⟨areaIndex (1,5,8),true,(116553/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,6, true⟩,[268, 299, 3, 309, 25, 68, 29],⟨areaIndex (1,6,8),true,(112753/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[269, 300, 4, 310, 66, 322, 315],⟨areaIndex (2,7,8),true,(273/2500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(273/2500)⟩, ⟨areaIndex (1,6,8),true,(112753/500000)⟩, ⟨areaIndex (1,5,8),true,(116553/200000)⟩,
   ⟨areaIndex (0,6,8),true,(28869/200000)⟩, ⟨areaIndex (0,5,8),true,(26597/50000)⟩, ⟨areaIndex (3,8,9),true,(19749/125000)⟩,
   ⟨areaIndex (5,6,7),false,(59893/200000)⟩, ⟨areaIndex (4,5,6),true,(13271/62500)⟩, ⟨areaIndex (1,4,6),false,(69329/250000)⟩,
   ⟨areaIndex (1,3,6),false,(451419/1000000)⟩, ⟨areaIndex (2,6,8),false,(539523/1000000)⟩, ⟨areaIndex (2,3,6),true,(19561/40000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,4,6, false⟩,[270, 301, 5, 311, 44, 38],⟨areaIndex (4,6,8),true,(147799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[271, 302, 6, 312, 111, 8, 38],⟨areaIndex (5,6,8),true,(56051/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,3, false⟩,[62, 0, 308, 309, 63, 89],⟨areaIndex (0,3,8),true,(160753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, false⟩,[63, 1, 309, 310, 55, 30],⟨areaIndex (1,3,8),true,(96307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,6, false⟩,[64, 2, 310, 311, 13, 337],⟨areaIndex (1,6,8),false,(141789/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[65, 3, 311, 312, 340, 53, 31],⟨areaIndex (1,7,8),true,(83779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,3, false⟩,[66, 4, 312, 313, 135, 17],⟨areaIndex (2,3,8),true,(201269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,7, true⟩,[67, 5, 313, 314, 47, 31],⟨areaIndex (3,7,8),true,(99961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,5,9, true⟩,[68, 6, 314, 315, 276, 45],⟨areaIndex (5,8,9),false,(471337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,2,6, true⟩,[31, 307, 85, 22, 54, 24],⟨areaIndex (2,6,7),true,(29813/250000)⟩⟩,
   .regular ⟨.polynomial 80,[24, 308],⟨areaIndex (0,5,9),true,(748463/1000000)⟩⟩, .regular ⟨.polynomial 82,[37, 309],⟨areaIndex (1,5,9),true,(784991/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(784991/1000000)⟩, ⟨areaIndex (0,5,9),true,(748463/1000000)⟩, ⟨areaIndex (2,6,7),true,(29813/250000)⟩,
   ⟨areaIndex (5,8,9),false,(471337/1000000)⟩, ⟨areaIndex (3,7,8),true,(99961/1000000)⟩, ⟨areaIndex (2,3,8),true,(201269/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(83779/500000)⟩, ⟨areaIndex (1,6,8),false,(141789/500000)⟩, ⟨areaIndex (1,3,8),true,(96307/500000)⟩,
   ⟨areaIndex (0,3,8),true,(160753/1000000)⟩, ⟨areaIndex (5,6,8),true,(56051/200000)⟩, ⟨areaIndex (4,6,8),true,(147799/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 83,[12, 4],⟨areaIndex (2,3,5),true,(716011/1000000)⟩⟩, .regular ⟨.polynomial 85,[10, 88, 324],⟨areaIndex (0,3,4),true,(236901/500000)⟩⟩,
   .regular ⟨.polynomial 137,[11, 18, 321],⟨areaIndex (0,3,5),true,(785693/1000000)⟩⟩, .regular ⟨.polynomial 86,[86, 80, 49],⟨areaIndex (0,3,9),true,(65637/125000)⟩⟩,
   .regular ⟨.polynomial 138,[362, 111, 23],⟨areaIndex (0,4,5),true,(419561/1000000)⟩⟩, .regular ⟨.polynomial 139,[112, 20, 15],⟨areaIndex (0,5,8),true,(21553/40000)⟩⟩,
   .regular ⟨.polynomial 140,[14, 20, 325],⟨areaIndex (1,3,5),true,(868379/1000000)⟩⟩, .regular ⟨.polynomial 95,[352, 20, 17],⟨areaIndex (1,5,8),true,(598761/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[14, 84, 37],⟨areaIndex (1,8,9),true,(524973/1000000)⟩⟩, .regular ⟨.polynomial 97,[14, 93, 332],⟨areaIndex (2,3,4),true,(418431/1000000)⟩⟩,
   .regular ⟨.polynomial 141,[12, 22, 34],⟨areaIndex (2,6,8),true,(389269/1000000)⟩⟩, .regular ⟨.polynomial 0,[334, 329, 22],⟨areaIndex (3,4,6),true,(333799/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(333799/1000000)⟩, ⟨areaIndex (2,6,8),true,(389269/1000000)⟩, ⟨areaIndex (2,3,4),true,(418431/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(524973/1000000)⟩, ⟨areaIndex (1,5,8),true,(598761/1000000)⟩, ⟨areaIndex (1,3,5),true,(868379/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(21553/40000)⟩, ⟨areaIndex (0,4,5),true,(419561/1000000)⟩, ⟨areaIndex (0,3,9),true,(65637/125000)⟩,
   ⟨areaIndex (0,3,5),true,(785693/1000000)⟩, ⟨areaIndex (0,3,4),true,(236901/500000)⟩, ⟨areaIndex (2,3,5),true,(716011/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 100,[331, 330, 22],⟨areaIndex (3,5,6),true,(93251/200000)⟩⟩, .regular ⟨.polynomial 105,[383, 371, 380, 11, 46],⟨areaIndex (0,1,4),true,(46259/250000)⟩⟩,
   .regular ⟨.polynomial 142,[9, 333, 8, 340, 319],⟨areaIndex (4,5,8),true,(25317/250000)⟩⟩, .regular ⟨.polynomial 143,[382, 4, 30, 55, 22],⟨areaIndex (0,2,6),true,(121563/500000)⟩⟩,
   .regular ⟨.polynomial 144,[383, 4, 374, 55, 36],⟨areaIndex (0,3,6),true,(112129/500000)⟩⟩, .regular ⟨.polynomial 111,[384, 4, 0, 362, 38],⟨areaIndex (0,5,6),true,(142257/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[376, 5, 0, 6, 51],⟨areaIndex (4,5,6),true,(70053/250000)⟩⟩, .regular ⟨.polynomial 145,[13, 337, 34, 338, 72],⟨areaIndex (0,3,8),true,(43423/250000)⟩⟩,
   .regular ⟨.polynomial 146,[12, 333, 11, 5, 23],⟨areaIndex (1,4,8),true,(115467/500000)⟩⟩, .regular ⟨.polynomial 19,[14, 379, 8, 7, 366, 19, 324],⟨areaIndex (1,3,6),true,(35769/100000)⟩⟩,
   .regular ⟨.polynomial 147,[7, 389, 14, 380, 1, 4, 314],⟨areaIndex (0,6,8),true,(146083/1000000)⟩⟩, .regular ⟨.polynomial 148,[13, 5, 349, 7, 22, 381, 67],⟨areaIndex (0,3,6),true,(124263/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(124263/500000)⟩, ⟨areaIndex (0,6,8),true,(146083/1000000)⟩, ⟨areaIndex (1,3,6),true,(35769/100000)⟩,
   ⟨areaIndex (1,4,8),true,(115467/500000)⟩, ⟨areaIndex (0,3,8),true,(43423/250000)⟩, ⟨areaIndex (4,5,6),true,(70053/250000)⟩,
   ⟨areaIndex (0,5,6),true,(142257/1000000)⟩, ⟨areaIndex (0,3,6),true,(112129/500000)⟩, ⟨areaIndex (0,2,6),true,(121563/500000)⟩,
   ⟨areaIndex (4,5,8),true,(25317/250000)⟩, ⟨areaIndex (0,1,4),true,(46259/250000)⟩, ⟨areaIndex (3,5,6),true,(93251/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 149,[350, 1, 343, 382, 347, 6, 57],⟨areaIndex (4,5,8),true,(27347/250000)⟩⟩, .regular ⟨.polynomial 26,[335, 18, 336, 3, 74, 372, 43],⟨areaIndex (1,3,9),true,(31111/62500)⟩⟩,
   .regular ⟨.polynomial 40,[23, 339, 27, 349, 22, 1, 306],⟨areaIndex (0,4,8),true,(124017/500000)⟩⟩, .regular ⟨.polynomial 41,[20, 340, 27, 350, 1, 2, 307],⟨areaIndex (1,4,8),true,(32259/125000)⟩⟩,
   .regular ⟨.polynomial 150,[0, 77, 341, 373, 19, 9, 319],⟨areaIndex (5,6,8),true,(147107/500000)⟩⟩, .regular ⟨.polynomial 52,[9, 2, 352],⟨areaIndex (0,3,4),true,(257363/500000)⟩⟩,
   .regular ⟨.polynomial 70,[349, 348, 1],⟨areaIndex (3,5,6),true,(240107/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,0,4, true⟩,[336, 0, 13, 7, 1, 334],⟨areaIndex (0,4,6),false,(4479/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,6),false,(4479/50000)⟩, ⟨areaIndex (3,5,6),true,(240107/500000)⟩, ⟨areaIndex (0,3,4),true,(257363/500000)⟩,
   ⟨areaIndex (5,6,8),true,(147107/500000)⟩, ⟨areaIndex (1,4,8),true,(32259/125000)⟩, ⟨areaIndex (0,4,8),true,(124017/500000)⟩,
   ⟨areaIndex (1,3,9),true,(31111/62500)⟩, ⟨areaIndex (4,5,8),true,(27347/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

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
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  exact false_of_endpoints (l := 390) (u := 0)
    (index := areaIndex (0,4,6)) (low := (93/1000))
    (high := (4479/50000)) hb26
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhlhpmmStage0
