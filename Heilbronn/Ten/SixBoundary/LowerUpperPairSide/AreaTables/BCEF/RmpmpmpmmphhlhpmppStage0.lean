module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmpmmpHHLHpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhlhpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(201211/500000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(670539/1000000)), ((813863/1000000),(1)), ((23667/200000),(382239/1000000)), ((57383/125000),(760277/1000000)), ((209057/500000),(148731/200000)), ((212863/1000000),(63189/125000)), ((150123/250000),(44981/50000)), ((504821/1000000),(163007/200000)), ((788513/1000000),(1)), ((119863/1000000),(239969/500000))]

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
   Bracket.fact (3,6,8) true, Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true,
   Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (6,7,8) true, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,6,7) false, Bracket.fact (0,8,9) false, Bracket.fact (1,6,7) false,
   Bracket.fact (1,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) true,
   Bracket.fact (5,6,8) true, Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,6,8) false,
   Bracket.fact (6,8,9) false, Bracket.fact (2,6,7) false, Bracket.fact (5,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,6,9),false,(138798228621/200000000000)⟩, ⟨areaIndex (3,5,9),false,(806805291/1000000000)⟩, ⟨areaIndex (3,4,9),false,(99530659713/200000000000)⟩,
   ⟨areaIndex (3,4,7),false,(95125324113/200000000000)⟩, ⟨areaIndex (2,4,6),false,(41647628223/62500000000)⟩, ⟨areaIndex (2,4,5),false,(354910490103/500000000000)⟩,
   ⟨areaIndex (2,3,8),false,(70292596961/200000000000)⟩, ⟨areaIndex (2,3,6),false,(782294777171/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩,
   ⟨areaIndex (2,3,4),false,(593364843/1000000000)⟩, ⟨areaIndex (1,6,9),false,(135680890833/200000000000)⟩, ⟨areaIndex (1,5,9),false,(94503204691/100000000000)⟩,
   ⟨areaIndex (1,5,6),false,(71380295503/200000000000)⟩, ⟨areaIndex (1,3,6),false,(355995859053/500000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,6,9),false,(320207/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,6),false,(58287975967/100000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(428140676103/500000000000)⟩,
   ⟨areaIndex (0,2,3),false,(835827777/1000000000)⟩, ⟨areaIndex (0,1,2),false,(59354973/250000000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,6),true,(105791279303/1000000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(279/1000)⟩,
   ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,6),true,(347/500)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(16966125639/50000000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(182559725889/250000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,6),true,(7448238141/62500000000)⟩, ⟨areaIndex (0,2,4),true,(248166903/500000000)⟩, ⟨areaIndex (0,2,3),true,(47923032599/125000000000)⟩,
   ⟨areaIndex (0,1,9),true,(94513533719/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(56332454203/500000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(7005143639/50000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,6,9) true false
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
   box_seed hbox hs (2,4,6) true false
      [((1),[4, 7]), ((-1),[2, 7]), ((-1),[6]), ((1),[2])] (41647628223/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (70292596961/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,6) true false
      [((1),[7]), ((-1),[2, 7]), ((-1),[3, 6]), ((1),[2, 3])] (782294777171/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,6,9) false false
      [((-1),[6, 13]), ((1),[1, 13]), ((1),[7, 12]), ((-1),[1, 7])] (135680890833/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,6) false false
      [((1),[1, 7]), ((1),[5, 6]), ((-1),[1, 5])] (71380295503/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,6) true false
      [((1),[7]), ((-1),[1, 7]), ((-1),[3, 6]), ((1),[1, 3])] (355995859053/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,6) true false
      [((1),[7]), ((-1),[0]), ((-1),[3, 6]), ((1),[0, 6])] (58287975967/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (59354973/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,6) true true
      [((-1),[4, 7]), ((1),[3, 4]), ((1),[7]), ((1),[6]), ((-1),[]), ((-1),[3, 6])] (105791279303/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (182559725889/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,6) true true
      [((-1),[2, 7]), ((1),[0, 2]), ((-1),[0, 6])] (7448238141/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,2,5) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,5) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,6,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,6,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,6,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,5,6,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,2,4,6,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,1,2,3,6⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,1,2,6,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨6,1,2,3,5⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,5,6,7⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 5 0 2 3 6

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 5 0 3 6 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 7 0 2 3 6

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 3 4 5 6 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 3 4 5 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 3 4 6 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 4 0 3 6 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 5 3 4 6 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 5 0 1 4 6

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 6 2 4 8 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 3 8 0 1 5 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 3 8 0 5 6 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 3 9 2 4 6 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 4 5 2 3 6 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 7 2 3 6 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 4 8 1 3 5 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 4 8 2 3 5 6

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 4 8 2 3 6 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 4 9 2 3 5 6

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 4 9 3 6 7 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 5 9 0 1 3 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 5 9 0 1 6 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 5 9 0 1 7 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 6 7 2 3 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 7 8 1 3 4 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 8 9 2 3 4 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,2,5,6)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,2,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,3,6,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,3,7,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,5,6,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,5,6,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,2,3,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,2,5,6)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,3,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,3,6,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,3,7,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,5,6,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,3,4,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,3,6,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (2,4,6,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (2,5,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,6,7,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (3,4,8,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (3,5,7,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (3,5,8,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (3,6,7,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (3,6,8,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def terms66 : SignedPoly := [((1),[(2,6,9),(0,6,9)]), ((1023/1000),[(2,6,9)]), ((1023/1000),[(0,2,9)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 6) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms67 : SignedPoly := [((1),[(0,3,6),(3,6,7)]), ((-1023/1000),[(0,3,6)]), ((-1023/1000),[(0,6,7)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 6) (b := 0) (c := 1) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms68 : SignedPoly := [((1),[(3,6,7),(0,3,6)]), ((-1023/1000),[(3,6,7)]), ((-1023/1000),[(0,3,7)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 1) (d := 0) (e := 6) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms69 : SignedPoly := [((1),[(3,6,7),(3,4,7)]), ((-1023/1000),[(3,6,7)]), ((1023/1000),[(4,6,7)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 6) (c := 5) (d := 4) (e := 3) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms70 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms71 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms72 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(3,6,8)]), ((-1),[(5,6,8)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 5 6 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms73 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms74 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,6)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 6 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation75 : Relation := .fan (0,2,3) 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (0,2,8) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (0,3,6) 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (0,3,9) 7

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (0,5,7) 6

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .fan (1,3,6) 8

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (1,3,9) 7

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .fan (1,5,7) 6

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .fan (2,4,5) 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (2,5,8) 7

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .fan (3,4,7) 8

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (3,5,7) 8

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .fan (3,6,7) 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .fan (3,6,9) 8

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨2,3,6,7,8⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨3,0,6,8,9⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 0 3 1 5 6 7

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 0 8 1 3 5 7

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 2 4 3 6 7 8

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .six 2 5 1 3 6 8

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 3 5 0 2 4 8

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 3 6 2 4 5 7

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 7 9 2 3 5 6

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 8 9 2 3 4 6

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .affine (0,2,3,7)

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .affine (0,3,5,8)

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .affine (1,2,7,8)

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .affine (2,3,5,8)

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .affine (2,4,5,7)

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .fan (0,3,4) 8

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .fan (0,6,9) 7

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .fan (1,2,8) 7

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .fan (2,3,4) 8

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .fan (2,3,5) 8

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .fan (2,3,6) 8

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .plucker ⟨3,0,1,6,7⟩

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .plucker ⟨3,0,4,6,8⟩

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .plucker ⟨5,0,3,6,7⟩

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .plucker ⟨5,0,6,7,9⟩

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .plucker ⟨6,0,2,3,5⟩

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .plucker ⟨8,0,2,3,6⟩

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .plucker ⟨8,1,2,3,6⟩

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .six 0 3 1 2 5 6

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .six 2 4 0 3 5 7

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .six 2 4 1 5 7 8

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .six 2 8 5 6 7 9

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .six 3 5 1 2 4 8

def clause124 : Clause := [(relation124.index facts false).getD []]

def relation125 : Relation := .six 6 9 0 1 3 7

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .affine (3,4,7,8)

def clause126 : Clause := [(relation126.index facts true).getD []]

def relation127 : Relation := .fan (1,3,5) 8

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .fan (2,4,6) 7

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .fan (2,5,9) 7

def clause129 : Clause := [(relation129.index facts false).getD []]

def relation130 : Relation := .fan (2,6,9) 7

def clause130 : Clause := [(relation130.index facts false).getD []]

def relation131 : Relation := .plucker ⟨2,3,5,6,7⟩

def clause131 : Clause := [(relation131.index facts false).getD []]

def relation132 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause132 : Clause := [(relation132.index facts false).getD []]

def relation133 : Relation := .plucker ⟨3,0,1,6,8⟩

def clause133 : Clause := [(relation133.index facts false).getD []]

def relation134 : Relation := .plucker ⟨3,2,4,6,8⟩

def clause134 : Clause := [(relation134.index facts true).getD []]

def relation135 : Relation := .plucker ⟨6,1,3,5,7⟩

def clause135 : Clause := [(relation135.index facts true).getD []]

def relation136 : Relation := .plucker ⟨6,3,5,7,9⟩

def clause136 : Clause := [(relation136.index facts false).getD []]

def relation137 : Relation := .six 0 7 2 3 4 5

def clause137 : Clause := [(relation137.index facts false).getD []]

def relation138 : Relation := .six 3 8 0 1 5 7

def clause138 : Clause := [(relation138.index facts false).getD []]

def relation139 : Relation := .six 4 8 0 2 3 5

def clause139 : Clause := [(relation139.index facts true).getD []]

def relation140 : Relation := .affine (0,2,4,7)

def clause140 : Clause := [(relation140.index facts true).getD []]

def relation141 : Relation := .affine (0,3,4,8)

def clause141 : Clause := [(relation141.index facts true).getD []]

def relation142 : Relation := .affine (0,3,5,6)

def clause142 : Clause := [(relation142.index facts true).getD []]

def relation143 : Relation := .affine (1,3,5,6)

def clause143 : Clause := [(relation143.index facts true).getD []]

def relation144 : Relation := .affine (2,6,7,9)

def clause144 : Clause := [(relation144.index facts true).getD []]

def relation145 : Relation := .fan (0,5,8) 6

def clause145 : Clause := [(relation145.index facts false).getD []]

def relation146 : Relation := .fan (1,2,3) 7

def clause146 : Clause := [(relation146.index facts true).getD []]

def relation147 : Relation := .fan (1,3,5) 6

def clause147 : Clause := [(relation147.index facts true).getD []]

def relation148 : Relation := .fan (1,5,8) 6

def clause148 : Clause := [(relation148.index facts false).getD []]

def relation149 : Relation := .plucker ⟨0,1,2,3,6⟩

def clause149 : Clause := [(relation149.index facts false).getD []]

def relation150 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause150 : Clause := [(relation150.index facts true).getD []]

def relation151 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause151 : Clause := [(relation151.index facts false).getD []]

def relation152 : Relation := .plucker ⟨5,1,3,6,7⟩

def clause152 : Clause := [(relation152.index facts false).getD []]

def relation153 : Relation := .plucker ⟨5,1,4,6,7⟩

def clause153 : Clause := [(relation153.index facts false).getD []]

def relation154 : Relation := .plucker ⟨6,0,1,3,5⟩

def clause154 : Clause := [(relation154.index facts false).getD []]

def relation155 : Relation := .plucker ⟨7,2,3,5,6⟩

def clause155 : Clause := [(relation155.index facts false).getD []]

def relation156 : Relation := .plucker ⟨7,3,5,6,9⟩

def clause156 : Clause := [(relation156.index facts true).getD []]

def relation157 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause157 : Clause := [(relation157.index facts false).getD []]

def relation158 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause158 : Clause := [(relation158.index facts false).getD []]

def relation159 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause159 : Clause := [(relation159.index facts true).getD []]

def relation160 : Relation := .six 0 3 2 5 7 8

def clause160 : Clause := [(relation160.index facts true).getD []]

def relation161 : Relation := .six 0 6 1 2 3 5

def clause161 : Clause := [(relation161.index facts false).getD []]

def relation162 : Relation := .six 0 6 1 3 5 7

def clause162 : Clause := [(relation162.index facts false).getD []]

def relation163 : Relation := .six 0 6 5 7 8 9

def clause163 : Clause := [(relation163.index facts false).getD []]

def relation164 : Relation := .six 0 8 1 3 6 7

def clause164 : Clause := [(relation164.index facts false).getD []]

def relation165 : Relation := .six 2 3 0 5 8 9

def clause165 : Clause := [(relation165.index facts false).getD []]

def relation166 : Relation := .six 2 3 5 6 7 9

def clause166 : Clause := [(relation166.index facts true).getD []]

def relation167 : Relation := .six 2 3 5 7 8 9

def clause167 : Clause := [(relation167.index facts true).getD []]

def relation168 : Relation := .six 2 4 0 5 7 8

def clause168 : Clause := [(relation168.index facts false).getD []]

def relation169 : Relation := .six 2 5 3 4 6 8

def clause169 : Clause := [(relation169.index facts true).getD []]

def relation170 : Relation := .six 2 5 3 4 8 9

def clause170 : Clause := [(relation170.index facts true).getD []]

def relation171 : Relation := .six 2 5 6 7 8 9

def clause171 : Clause := [(relation171.index facts false).getD []]

def relation172 : Relation := .six 2 7 0 3 6 8

def clause172 : Clause := [(relation172.index facts true).getD []]

def relation173 : Relation := .six 3 8 1 5 6 7

def clause173 : Clause := [(relation173.index facts true).getD []]

def relation174 : Relation := .six 4 6 2 5 8 9

def clause174 : Clause := [(relation174.index facts false).getD []]

def relation175 : Relation := .six 4 9 0 3 5 7

def clause175 : Clause := [(relation175.index facts true).getD []]

def relation176 : Relation := .six 4 9 0 3 6 8

def clause176 : Clause := [(relation176.index facts false).getD []]

def relation177 : Relation := .six 6 7 0 5 8 9

def clause177 : Clause := [(relation177.index facts true).getD []]

def relation178 : Relation := .six 6 9 2 5 7 8

def clause178 : Clause := [(relation178.index facts true).getD []]

def relation179 : Relation := .six 7 9 0 1 2 4

def clause179 : Clause := [(relation179.index facts false).getD []]

def relation180 : Relation := .affine (0,2,3,8)

def clause180 : Clause := [(relation180.index facts false).getD []]

def relation181 : Relation := .affine (0,5,6,9)

def clause181 : Clause := [(relation181.index facts true).getD []]

def relation182 : Relation := .affine (1,5,6,8)

def clause182 : Clause := [(relation182.index facts true).getD []]

def relation183 : Relation := .affine (2,3,6,8)

def clause183 : Clause := [(relation183.index facts true).getD []]

def relation184 : Relation := .affine (2,5,8,9)

def clause184 : Clause := [(relation184.index facts false).getD []]

def terms185 : SignedPoly := [((1),[(3,4,7),(3,6,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,4,6)])]

def clause185 : Clause := [(terms185.index facts).getD []]

theorem clause185_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause185).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms185 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 6) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms185,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation186 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause186 : Clause := [(relation186.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148, clause149, clause150, clause151, clause152, clause153, clause154, clause155, clause156, clause157, clause158, clause159, clause160, clause161, clause162, clause163, clause164, clause165, clause166, clause167, clause168, clause169, clause170, clause171, clause172, clause173, clause174, clause175, clause176, clause177, clause178, clause179, clause180, clause181, clause182, clause183, clause184, clause185, clause186]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   clause66_holds S hs,
   clause67_holds S hs,
   clause68_holds S hs,
   clause69_holds S hs,
   clause70_holds S hs,
   clause71_holds S hs,
   clause72_holds S hs,
   clause73_holds S hs,
   clause74_holds S hs,
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation139 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation140 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation141 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation142 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation143 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation144 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation145 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation146 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation147 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation148 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation149 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation150 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation151 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation152 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation153 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation154 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation155 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation156 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation157 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation158 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation159 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation160 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation161 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation162 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation163 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation164 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation165 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation166 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation167 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation168 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation169 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation170 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation171 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation172 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation173 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation174 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation175 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation176 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation177 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation178 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation179 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation180 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation181 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation182 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation183 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation184 false (by decide) (by decide +kernel),
   clause185_holds S hs,
   UpperPairSidePair.equation_clause hs relation186 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[81, 75, 52],⟨areaIndex (0,2,5),true,(305171/1000000)⟩⟩, .regular ⟨.polynomial 1,[22, 80, 76],⟨areaIndex (3,5,6),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[18, 66, 54],⟨areaIndex (1,2,6),false,(294941/500000)⟩⟩, .regular ⟨.polynomial 3,[85, 54, 2, 57, 8],⟨areaIndex (0,2,7),true,(26253/250000)⟩⟩,
   .regular ⟨.polynomial 4,[63, 56, 61, 59, 12],⟨areaIndex (2,4,6),true,(78591/250000)⟩⟩, .regular ⟨.polynomial 5,[64, 54, 62, 59, 9],⟨areaIndex (2,3,7),true,(27159/200000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 53, 62, 1, 13],⟨areaIndex (2,4,9),true,(219/1600)⟩⟩, .regular ⟨.polynomial 7,[97, 44, 87, 74, 21],⟨areaIndex (0,3,7),true,(28359/250000)⟩⟩,
   .regular ⟨.polynomial 8,[91, 43, 86, 65, 14],⟨areaIndex (0,3,6),true,(71271/250000)⟩⟩, .regular ⟨.polynomial 8,[92, 44, 87, 66, 29],⟨areaIndex (2,3,8),true,(171899/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[90, 45, 88, 48, 30],⟨areaIndex (3,5,8),true,(125567/1000000)⟩⟩, .regular ⟨.polynomial 10,[69, 50, 67, 54, 20],⟨areaIndex (3,5,9),true,(170447/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(170447/500000)⟩, ⟨areaIndex (3,5,8),true,(125567/1000000)⟩, ⟨areaIndex (2,3,8),true,(171899/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(71271/250000)⟩, ⟨areaIndex (0,3,7),true,(28359/250000)⟩, ⟨areaIndex (2,4,9),true,(219/1600)⟩,
   ⟨areaIndex (2,3,7),true,(27159/200000)⟩, ⟨areaIndex (2,4,6),true,(78591/250000)⟩, ⟨areaIndex (0,2,7),true,(26253/250000)⟩,
   ⟨areaIndex (1,2,6),false,(294941/500000)⟩, ⟨areaIndex (3,5,6),false,(508137/1000000)⟩, ⟨areaIndex (0,2,5),true,(305171/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[69, 51, 68, 54, 12],⟨areaIndex (2,3,4),true,(14659/50000)⟩⟩, .regular ⟨.polynomial 11,[70, 52, 69, 55, 22],⟨areaIndex (3,6,9),true,(342899/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 53, 70, 54, 23],⟨areaIndex (3,8,9),true,(95403/1000000)⟩⟩, .regular ⟨.polynomial 13,[70, 54, 8, 58, 24],⟨areaIndex (4,5,9),true,(103063/500000)⟩⟩,
   .regular ⟨.polynomial 14,[85, 68, 80, 74, 32],⟨areaIndex (3,5,6),true,(85357/500000)⟩⟩, .regular ⟨.polynomial 15,[81, 67, 79, 69, 33],⟨areaIndex (5,6,9),true,(116627/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[86, 70, 82, 75, 16],⟨areaIndex (1,2,6),true,(178079/1000000)⟩⟩, .regular ⟨.polynomial 17,[93, 45, 92, 1, 37],⟨areaIndex (5,7,9),true,(58859/500000)⟩⟩,
   .regular ⟨.polynomial 18,[103, 84, 77, 108, 11, 92, 34],⟨areaIndex (0,2,6),true,(181519/1000000)⟩⟩, .regular ⟨.polynomial 19,[12, 84, 57, 109, 13, 85, 35],⟨areaIndex (0,6,7),true,(58593/500000)⟩⟩,
   .regular ⟨.polynomial 20,[79, 108, 13, 93, 1, 89, 46],⟨areaIndex (1,6,7),true,(8071/62500)⟩⟩, .regular ⟨.polynomial 21,[56, 79, 5, 10, 7, 80, 31],⟨areaIndex (4,6,9),true,(2447/12500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(2447/12500)⟩, ⟨areaIndex (1,6,7),true,(8071/62500)⟩, ⟨areaIndex (0,6,7),true,(58593/500000)⟩,
   ⟨areaIndex (0,2,6),true,(181519/1000000)⟩, ⟨areaIndex (5,7,9),true,(58859/500000)⟩, ⟨areaIndex (1,2,6),true,(178079/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(116627/1000000)⟩, ⟨areaIndex (3,5,6),true,(85357/500000)⟩, ⟨areaIndex (4,5,9),true,(103063/500000)⟩,
   ⟨areaIndex (3,8,9),true,(95403/1000000)⟩, ⟨areaIndex (3,6,9),true,(342899/1000000)⟩, ⟨areaIndex (2,3,4),true,(14659/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[56, 80, 53, 82, 8, 14, 33],⟨areaIndex (5,8,9),true,(22883/125000)⟩⟩, .regular ⟨.polynomial 23,[56, 81, 54, 82, 1, 15, 34],⟨areaIndex (6,8,9),true,(180061/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[17, 79, 61, 108, 104, 21, 35],⟨areaIndex (0,6,8),true,(34349/200000)⟩⟩, .regular ⟨.polynomial 25,[69, 78, 63, 82, 68, 79, 35],⟨areaIndex (4,6,7),true,(3827/25000)⟩⟩,
   .regular ⟨.polynomial 26,[117, 11, 104, 97, 115, 71, 49],⟨areaIndex (1,4,6),true,(57081/500000)⟩⟩, .regular ⟨.polynomial 27,[58, 86, 73, 71, 22, 64, 29],⟨areaIndex (2,4,8),true,(1569/12500)⟩⟩,
   .regular ⟨.polynomial 28,[118, 15, 92, 108, 114, 19, 49],⟨areaIndex (1,3,8),true,(1514/15625)⟩⟩, .regular ⟨.polynomial 29,[106, 16, 13, 109, 105, 66, 49],⟨areaIndex (3,5,8),true,(32893/250000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 88, 81, 71, 86, 18, 36],⟨areaIndex (3,7,9),true,(54079/500000)⟩⟩, .regular ⟨.polynomial 31,[68, 88, 81, 76, 23, 66, 40],⟨areaIndex (4,5,8),true,(50147/500000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 88, 81, 75, 90, 6, 41],⟨areaIndex (4,7,9),true,(31693/200000)⟩⟩, .regular ⟨.polynomial 33,[104, 64, 97, 75, 101, 1, 36],⟨areaIndex (1,4,8),true,(198853/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(198853/1000000)⟩, ⟨areaIndex (4,7,9),true,(31693/200000)⟩, ⟨areaIndex (4,5,8),true,(50147/500000)⟩,
   ⟨areaIndex (3,7,9),true,(54079/500000)⟩, ⟨areaIndex (3,5,8),true,(32893/250000)⟩, ⟨areaIndex (1,3,8),true,(1514/15625)⟩,
   ⟨areaIndex (2,4,8),true,(1569/12500)⟩, ⟨areaIndex (1,4,6),true,(57081/500000)⟩, ⟨areaIndex (4,6,7),true,(3827/25000)⟩,
   ⟨areaIndex (0,6,8),true,(34349/200000)⟩, ⟨areaIndex (6,8,9),true,(180061/1000000)⟩, ⟨areaIndex (5,8,9),true,(22883/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[19, 6, 88, 76, 93, 2, 44],⟨areaIndex (4,6,8),true,(26243/250000)⟩⟩, .regular ⟨.polynomial 35,[94, 66, 84, 77, 93, 0, 37],⟨areaIndex (2,4,8),true,(18057/125000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 31, 90, 77, 95, 22, 46],⟨areaIndex (4,6,9),true,(12661/62500)⟩⟩, .regular ⟨.polynomial 37,[75, 68, 73, 0, 74, 4, 41],⟨areaIndex (6,7,8),true,(14951/125000)⟩⟩,
   .regular ⟨.polynomial 38,[130, 20, 107, 114, 126, 28, 51],⟨areaIndex (0,3,7),true,(4927/40000)⟩⟩, .regular ⟨.polynomial 39,[128, 16, 14, 103, 126, 23, 60],⟨areaIndex (1,6,8),true,(5303/31250)⟩⟩,
   .regular ⟨.polynomial 40,[128, 17, 103, 116, 127, 22, 53],⟨areaIndex (0,7,8),true,(20069/200000)⟩⟩, .regular ⟨.polynomial 41,[30, 71, 86, 92, 98, 79, 51],⟨areaIndex (4,6,7),true,(2394/15625)⟩⟩,
   .regular ⟨.polynomial 42,[87, 105, 109, 78, 113, 74, 59],⟨areaIndex (5,7,8),true,(30019/200000)⟩⟩, .regular ⟨.polynomial 43,[88, 89, 100, 30, 103, 74, 54],⟨areaIndex (5,8,9),true,(186497/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[25, 121, 98],⟨areaIndex (0,2,5),true,(367519/1000000)⟩⟩, .regular ⟨.polynomial 45,[43, 4, 93],⟨areaIndex (0,2,8),true,(298357/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(298357/1000000)⟩, ⟨areaIndex (0,2,5),true,(367519/1000000)⟩, ⟨areaIndex (5,8,9),true,(186497/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(30019/200000)⟩, ⟨areaIndex (4,6,7),true,(2394/15625)⟩, ⟨areaIndex (0,7,8),true,(20069/200000)⟩,
   ⟨areaIndex (1,6,8),true,(5303/31250)⟩, ⟨areaIndex (0,3,7),true,(4927/40000)⟩, ⟨areaIndex (6,7,8),true,(14951/125000)⟩,
   ⟨areaIndex (4,6,9),true,(12661/62500)⟩, ⟨areaIndex (2,4,8),true,(18057/125000)⟩, ⟨areaIndex (4,6,8),true,(26243/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[126, 21, 83],⟨areaIndex (0,3,6),true,(71549/200000)⟩⟩, .regular ⟨.polynomial 47,[8, 122, 16],⟨areaIndex (0,3,9),true,(324333/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[125, 28, 78],⟨areaIndex (0,5,7),true,(151593/500000)⟩⟩, .regular ⟨.polynomial 49,[126, 24, 78],⟨areaIndex (0,5,8),true,(71549/200000)⟩⟩,
   .regular ⟨.polynomial 50,[123, 119, 46],⟨areaIndex (1,2,3),true,(64359/200000)⟩⟩, .regular ⟨.polynomial 51,[34, 117, 105],⟨areaIndex (1,2,5),true,(364079/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[23, 18, 94],⟨areaIndex (1,3,4),true,(388749/1000000)⟩⟩, .regular ⟨.polynomial 53,[24, 13, 90],⟨areaIndex (1,3,6),true,(44949/125000)⟩⟩,
   .regular ⟨.polynomial 54,[123, 116, 23],⟨areaIndex (1,3,9),true,(147079/500000)⟩⟩, .regular ⟨.polynomial 55,[121, 34, 85],⟨areaIndex (1,5,7),true,(4924/15625)⟩⟩,
   .regular ⟨.polynomial 56,[48, 20, 98],⟨areaIndex (2,3,4),true,(81871/200000)⟩⟩, .regular ⟨.polynomial 57,[66, 53, 108],⟨areaIndex (3,6,7),false,(1107/2000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,6,7),false,(1107/2000)⟩, ⟨areaIndex (2,3,4),true,(81871/200000)⟩, ⟨areaIndex (1,5,7),true,(4924/15625)⟩,
   ⟨areaIndex (1,3,9),true,(147079/500000)⟩, ⟨areaIndex (1,3,6),true,(44949/125000)⟩, ⟨areaIndex (1,3,4),true,(388749/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(364079/1000000)⟩, ⟨areaIndex (1,2,3),true,(64359/200000)⟩, ⟨areaIndex (0,5,8),true,(71549/200000)⟩,
   ⟨areaIndex (0,5,7),true,(151593/500000)⟩, ⟨areaIndex (0,3,9),true,(324333/1000000)⟩, ⟨areaIndex (0,3,6),true,(71549/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 58,[114, 109, 16],⟨areaIndex (2,4,6),true,(21201/62500)⟩⟩, .regular ⟨.polynomial 59,[112, 106, 41],⟨areaIndex (2,5,9),true,(151859/500000)⟩⟩,
   .regular ⟨.polynomial 60,[111, 108, 22],⟨areaIndex (2,6,8),true,(38201/125000)⟩⟩, .regular ⟨.polynomial 61,[103, 48, 92],⟨areaIndex (3,4,9),true,(281403/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[32, 98, 19],⟨areaIndex (3,5,7),true,(374667/1000000)⟩⟩, .regular ⟨.polynomial 63,[33, 50, 19],⟨areaIndex (3,5,9),true,(12921/31250)⟩⟩,
   .regular ⟨.polynomial 64,[101, 100, 26],⟨areaIndex (3,6,7),true,(38201/125000)⟩⟩, .regular ⟨.polynomial 65,[102, 52, 41],⟨areaIndex (3,6,9),true,(23029/62500)⟩⟩,
   .support 66 ⟨areaIndex (2,6,9), areaIndex (0,6,9), areaIndex (0,2,9), (1023/1000)⟩ [115, 86] ⟨areaIndex (0,2,9),true,(104341/1000000)⟩, .support 67 ⟨areaIndex (0,3,6), areaIndex (3,6,7), areaIndex (0,6,7), (1023/1000)⟩ [20, 9] ⟨areaIndex (0,6,7),true,(32837/200000)⟩,
   .support 68 ⟨areaIndex (3,6,7), areaIndex (0,3,6), areaIndex (0,3,7), (1023/1000)⟩ [3, 90] ⟨areaIndex (0,3,7),true,(3287/25000)⟩, .support 69 ⟨areaIndex (3,6,7), areaIndex (3,4,7), areaIndex (4,6,7), (1023/1000)⟩ [4, 74] ⟨areaIndex (4,6,7),true,(511/3125)⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(511/3125)⟩, ⟨areaIndex (0,3,7),true,(3287/25000)⟩, ⟨areaIndex (0,6,7),true,(32837/200000)⟩,
   ⟨areaIndex (0,2,9),true,(104341/1000000)⟩, ⟨areaIndex (3,6,9),true,(23029/62500)⟩, ⟨areaIndex (3,6,7),true,(38201/125000)⟩,
   ⟨areaIndex (3,5,9),true,(12921/31250)⟩, ⟨areaIndex (3,5,7),true,(374667/1000000)⟩, ⟨areaIndex (3,4,9),true,(281403/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(38201/125000)⟩, ⟨areaIndex (2,5,9),true,(151859/500000)⟩, ⟨areaIndex (2,4,6),true,(21201/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 70,[115],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 70,[131],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 71,[15],⟨areaIndex (2,4,5),false,(118129/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,5,9, true⟩,[97, 127, 150, 54, 149, 13],⟨areaIndex (5,6,9),true,(23917/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,0,9, false⟩,[97, 59, 151, 27, 26, 150],⟨areaIndex (0,6,9),true,(316357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[98, 60, 152, 28, 168, 24, 23],⟨areaIndex (1,2,6),true,(227359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[99, 61, 153, 29, 164, 145, 20],⟨areaIndex (1,6,7),true,(18329/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,9, false⟩,[100, 62, 154, 30, 163, 22, 141],⟨areaIndex (1,6,9),true,(359279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,3,5, true⟩,[101, 63, 155, 31, 101],⟨areaIndex (3,5,6),false,(26837/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[102, 49, 29, 159, 171, 150],⟨areaIndex (1,3,8),true,(102761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[103, 50, 30, 160, 168, 149, 24],⟨areaIndex (1,7,8),true,(14559/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,1,2, true⟩,[103, 118, 56, 161, 108, 100, 80],⟨areaIndex (1,2,8),false,(30227/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(30227/50000)⟩, ⟨areaIndex (1,7,8),true,(14559/125000)⟩, ⟨areaIndex (1,3,8),true,(102761/1000000)⟩,
   ⟨areaIndex (3,5,6),false,(26837/62500)⟩, ⟨areaIndex (1,6,9),true,(359279/1000000)⟩, ⟨areaIndex (1,6,7),true,(18329/100000)⟩,
   ⟨areaIndex (1,2,6),true,(227359/1000000)⟩, ⟨areaIndex (0,6,9),true,(316357/1000000)⟩, ⟨areaIndex (5,6,9),true,(23917/200000)⟩,
   ⟨areaIndex (2,4,5),false,(118129/200000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,6), 8,1,5, false⟩,[104, 119, 57, 162, 172, 98, 96],⟨areaIndex (1,5,8),false,(179077/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,2,5, false⟩,[105, 120, 58, 163, 38, 12, 137],⟨areaIndex (2,5,8),false,(108819/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,6), 8,2,9, false⟩,[106, 121, 59, 164, 17, 142, 133],⟨areaIndex (2,8,9),true,(62243/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,3,5, false⟩,[107, 122, 60, 165, 167, 70],⟨areaIndex (3,5,8),true,(137967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,6), 8,3,9, true⟩,[108, 123, 61, 166, 38, 20],⟨areaIndex (3,8,9),true,(110537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,4,5, false⟩,[109, 124, 62, 167, 166, 132, 122],⟨areaIndex (4,5,8),true,(30669/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[109, 70, 163, 39, 181, 36, 160],⟨areaIndex (1,2,7),true,(121643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[109, 117, 164, 21, 165, 15],⟨areaIndex (5,7,9),true,(118147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[109, 86, 159, 1, 177, 44, 170],⟨areaIndex (0,7,8),true,(62183/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,0,2, true⟩,[109, 145, 157, 15, 184, 115],⟨areaIndex (0,2,6),false,(115751/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,2,3, true⟩,[110, 146, 158, 16, 111, 21],⟨areaIndex (2,3,6),false,(772753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[111, 147, 159, 17, 40, 36, 138],⟨areaIndex (3,4,6),true,(5199/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(5199/31250)⟩, ⟨areaIndex (2,3,6),false,(772753/1000000)⟩, ⟨areaIndex (0,2,6),false,(115751/200000)⟩,
   ⟨areaIndex (0,7,8),true,(62183/500000)⟩, ⟨areaIndex (5,7,9),true,(118147/1000000)⟩, ⟨areaIndex (1,2,7),true,(121643/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(30669/250000)⟩, ⟨areaIndex (3,8,9),true,(110537/1000000)⟩, ⟨areaIndex (3,5,8),true,(137967/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(62243/500000)⟩, ⟨areaIndex (2,5,8),false,(108819/200000)⟩, ⟨areaIndex (1,5,8),false,(179077/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,4,8, true⟩,[112, 148, 160, 18, 60, 58, 6],⟨areaIndex (4,6,8),true,(134417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,5,9, true⟩,[113, 149, 161, 19, 159, 35],⟨areaIndex (5,6,9),true,(11959/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,5, false⟩,[14, 144, 15, 7, 114, 13],⟨areaIndex (1,5,7),false,(644537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,6), 8,1,2, true⟩,[112, 134, 57, 17, 116, 96],⟨areaIndex (1,2,8),false,(588323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,3, true⟩,[1, 128, 21, 164, 190, 121, 29],⟨areaIndex (0,3,6),false,(582467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,3, true⟩,[2, 129, 22, 165, 115, 168],⟨areaIndex (1,3,6),false,(691009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,2,8, true⟩,[113, 4, 22, 166, 2, 16, 15],⟨areaIndex (2,6,8),false,(250681/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 7,4,8, true⟩,[113, 129, 163, 24, 67, 6, 132],⟨areaIndex (4,7,8),true,(28297/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[9, 37, 153, 98, 195, 194, 191],⟨areaIndex (0,1,7),true,(102417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[10, 38, 154, 99, 160, 148, 138],⟨areaIndex (4,5,7),true,(105773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 8,1,2, true⟩,[11, 141, 43, 96, 123, 103],⟨areaIndex (1,2,8),false,(587317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 8,4,5, false⟩,[12, 142, 44, 97, 162, 150, 140],⟨areaIndex (4,5,8),true,(5163/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(5163/40000)⟩, ⟨areaIndex (1,2,8),false,(587317/1000000)⟩, ⟨areaIndex (4,5,7),true,(105773/500000)⟩,
   ⟨areaIndex (0,1,7),true,(102417/1000000)⟩, ⟨areaIndex (4,7,8),true,(28297/250000)⟩, ⟨areaIndex (2,6,8),false,(250681/500000)⟩,
   ⟨areaIndex (1,3,6),false,(691009/1000000)⟩, ⟨areaIndex (0,3,6),false,(582467/1000000)⟩, ⟨areaIndex (1,2,8),false,(588323/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(644537/1000000)⟩, ⟨areaIndex (5,6,9),true,(11959/100000)⟩, ⟨areaIndex (4,6,8),true,(134417/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[33, 2, 159, 162, 190, 61],⟨areaIndex (0,2,7),true,(136017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[34, 3, 160, 163, 50, 167],⟨areaIndex (2,3,7),true,(5429/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[35, 4, 161, 164, 119, 36],⟨areaIndex (3,4,7),false,(45469/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,6, true⟩,[36, 5, 162, 165, 16, 15, 94],⟨areaIndex (3,6,7),false,(476331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[37, 6, 163, 166, 168, 48, 46],⟨areaIndex (3,7,9),true,(43281/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[2, 9, 147, 153, 203, 202, 8],⟨areaIndex (0,1,8),true,(6363/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[116, 143, 25, 154, 194, 191, 188],⟨areaIndex (0,5,8),true,(434107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,6, true⟩,[117, 144, 26, 155, 66, 191, 38],⟨areaIndex (0,6,8),true,(36843/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[118, 145, 27, 156, 185, 181, 178],⟨areaIndex (1,5,8),true,(7479/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,6, true⟩,[119, 146, 28, 157, 61, 88, 37],⟨areaIndex (1,6,8),true,(205833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[120, 147, 29, 158, 176, 173, 56],⟨areaIndex (2,5,8),true,(396429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,6, true⟩,[121, 148, 30, 159, 176, 58, 166],⟨areaIndex (2,6,8),true,(46241/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(46241/125000)⟩, ⟨areaIndex (2,5,8),true,(396429/1000000)⟩, ⟨areaIndex (1,6,8),true,(205833/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(7479/15625)⟩, ⟨areaIndex (0,6,8),true,(36843/200000)⟩, ⟨areaIndex (0,5,8),true,(434107/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(6363/50000)⟩, ⟨areaIndex (3,7,9),true,(43281/250000)⟩, ⟨areaIndex (3,6,7),false,(476331/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(45469/100000)⟩, ⟨areaIndex (2,3,7),true,(5429/31250)⟩, ⟨areaIndex (0,2,7),true,(136017/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[122, 149, 31, 160, 10, 174, 165],⟨areaIndex (2,7,8),true,(54043/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[123, 150, 32, 161, 104, 154, 23],⟨areaIndex (5,6,8),true,(28123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[124, 151, 33, 162, 57, 16, 30],⟨areaIndex (5,7,8),true,(18683/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,6,7, false⟩,[125, 152, 34, 163, 56, 51, 149],⟨areaIndex (6,7,8),true,(29679/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,7), 8,2,9, false⟩,[12, 0, 158, 159, 180, 171, 169],⟨areaIndex (2,8,9),true,(25863/200000)⟩⟩, .regular ⟨.polynomial 72,[160, 3],⟨areaIndex (0,3,5),true,(356171/500000)⟩⟩,
   .regular ⟨.polynomial 73,[5, 160],⟨areaIndex (2,3,5),true,(22123/31250)⟩⟩, .regular ⟨.polynomial 74,[6, 161],⟨areaIndex (2,3,6),true,(22123/31250)⟩⟩,
   .regular ⟨.polynomial 75,[19, 57, 18],⟨areaIndex (0,2,3),true,(17649/40000)⟩⟩, .regular ⟨.polynomial 76,[20, 36, 8],⟨areaIndex (0,2,8),true,(368469/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[208, 14, 165],⟨areaIndex (0,3,6),true,(74043/200000)⟩⟩, .regular ⟨.polynomial 78,[60, 204, 18],⟨areaIndex (0,3,9),true,(99401/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(99401/250000)⟩, ⟨areaIndex (0,3,6),true,(74043/200000)⟩, ⟨areaIndex (0,2,8),true,(368469/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(17649/40000)⟩, ⟨areaIndex (2,3,6),true,(22123/31250)⟩, ⟨areaIndex (2,3,5),true,(22123/31250)⟩,
   ⟨areaIndex (0,3,5),true,(356171/500000)⟩, ⟨areaIndex (2,8,9),true,(25863/200000)⟩, ⟨areaIndex (6,7,8),true,(29679/200000)⟩,
   ⟨areaIndex (5,7,8),true,(18683/100000)⟩, ⟨areaIndex (5,6,8),true,(28123/250000)⟩, ⟨areaIndex (2,7,8),true,(54043/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 79,[207, 62, 160],⟨areaIndex (0,5,7),true,(70037/200000)⟩⟩, .regular ⟨.polynomial 2,[55, 197, 185],⟨areaIndex (1,2,5),true,(413359/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[52, 16, 169],⟨areaIndex (1,3,6),true,(200797/500000)⟩⟩, .regular ⟨.polynomial 81,[202, 195, 22],⟨areaIndex (1,3,9),true,(89781/250000)⟩⟩,
   .regular ⟨.polynomial 82,[200, 57, 164],⟨areaIndex (1,5,7),true,(36929/100000)⟩⟩, .regular ⟨.polynomial 83,[191, 188, 31],⟨areaIndex (2,4,5),true,(198773/500000)⟩⟩,
   .regular ⟨.polynomial 84,[52, 189, 17],⟨areaIndex (5,7,8),false,(343009/1000000)⟩⟩, .regular ⟨.polynomial 85,[179, 173, 35],⟨areaIndex (3,4,7),true,(74797/250000)⟩⟩,
   .regular ⟨.polynomial 86,[52, 174, 17],⟨areaIndex (3,5,7),true,(417797/1000000)⟩⟩, .regular ⟨.polynomial 87,[176, 175, 17],⟨areaIndex (3,6,7),true,(66879/200000)⟩⟩,
   .regular ⟨.polynomial 88,[177, 53, 116],⟨areaIndex (3,6,9),true,(191799/500000)⟩⟩, .regular ⟨.polynomial 4,[84, 195, 15, 5, 70],⟨areaIndex (2,4,6),true,(88067/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(88067/250000)⟩, ⟨areaIndex (3,6,9),true,(191799/500000)⟩, ⟨areaIndex (3,6,7),true,(66879/200000)⟩,
   ⟨areaIndex (3,5,7),true,(417797/1000000)⟩, ⟨areaIndex (3,4,7),true,(74797/250000)⟩, ⟨areaIndex (5,7,8),false,(343009/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(198773/500000)⟩, ⟨areaIndex (1,5,7),true,(36929/100000)⟩, ⟨areaIndex (1,3,9),true,(89781/250000)⟩,
   ⟨areaIndex (1,3,6),true,(200797/500000)⟩, ⟨areaIndex (1,2,5),true,(413359/1000000)⟩, ⟨areaIndex (0,5,7),true,(70037/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 6,[85, 191, 200, 0, 49],⟨areaIndex (2,4,9),true,(190191/1000000)⟩⟩, .regular ⟨.polynomial 89,[17, 24, 135, 194, 42],⟨areaIndex (2,3,7),true,(92253/500000)⟩⟩,
   .regular ⟨.polynomial 7,[236, 5, 20, 213, 160],⟨areaIndex (0,3,7),true,(34791/250000)⟩⟩, .regular ⟨.polynomial 90,[237, 59, 225, 216, 168],⟨areaIndex (1,3,8),true,(20801/200000)⟩⟩,
   .regular ⟨.polynomial 8,[19, 183, 226, 20, 47],⟨areaIndex (2,3,8),true,(183481/1000000)⟩⟩, .regular ⟨.polynomial 9,[23, 184, 227, 132, 48],⟨areaIndex (3,5,8),true,(140993/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[228, 7, 18, 185, 49],⟨areaIndex (3,8,9),true,(124731/1000000)⟩⟩, .regular ⟨.polynomial 16,[16, 203, 215, 23, 70],⟨areaIndex (1,2,6),true,(240307/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 204, 216, 24, 149],⟨areaIndex (3,5,6),true,(174927/1000000)⟩⟩, .regular ⟨.polynomial 16,[150, 72, 18, 205, 25],⟨areaIndex (1,5,6),false,(305031/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[21, 33, 61, 205, 15],⟨areaIndex (0,2,7),true,(72033/500000)⟩⟩, .regular ⟨.polynomial 93,[18, 34, 72, 206, 16],⟨areaIndex (1,2,7),true,(73973/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(73973/500000)⟩, ⟨areaIndex (0,2,7),true,(72033/500000)⟩, ⟨areaIndex (1,5,6),false,(305031/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(174927/1000000)⟩, ⟨areaIndex (1,2,6),true,(240307/1000000)⟩, ⟨areaIndex (3,8,9),true,(124731/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(140993/1000000)⟩, ⟨areaIndex (2,3,8),true,(183481/1000000)⟩, ⟨areaIndex (1,3,8),true,(20801/200000)⟩,
   ⟨areaIndex (0,3,7),true,(34791/250000)⟩, ⟨areaIndex (2,3,7),true,(92253/500000)⟩, ⟨areaIndex (2,4,9),true,(190191/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 94,[220, 9, 184, 246, 19, 25, 177],⟨areaIndex (1,6,7),true,(37627/200000)⟩⟩, .regular ⟨.polynomial 95,[16, 43, 20, 235, 224, 42, 171],⟨areaIndex (0,7,8),true,(64577/500000)⟩⟩,
   .regular ⟨.polynomial 18,[29, 222, 30, 246, 27, 24, 172],⟨areaIndex (0,2,6),true,(262483/1000000)⟩⟩, .regular ⟨.polynomial 24,[28, 121, 194, 241, 237, 15, 168],⟨areaIndex (0,6,8),true,(223133/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[18, 122, 194, 16, 195, 214, 169],⟨areaIndex (6,7,8),true,(151197/1000000)⟩⟩, .regular ⟨.polynomial 97,[26, 42, 196, 27, 13, 213, 88],⟨areaIndex (1,6,8),true,(9143/40000)⟩⟩,
   .regular ⟨.polynomial 98,[244, 12, 124, 36, 32, 205, 89],⟨areaIndex (0,4,8),true,(228389/1000000)⟩⟩, .regular ⟨.polynomial 99,[25, 21, 214, 67, 217, 10, 68],⟨areaIndex (4,5,7),true,(42621/200000)⟩⟩,
   .regular ⟨.polynomial 27,[193, 36, 39, 68, 19, 199, 164],⟨areaIndex (2,4,8),true,(30271/200000)⟩⟩, .regular ⟨.polynomial 33,[234, 194, 227, 205, 29, 57, 166],⟨areaIndex (1,4,8),true,(27703/125000)⟩⟩,
   .regular ⟨.polynomial 41,[107, 194, 209, 215, 28, 24, 93],⟨areaIndex (4,6,7),true,(198077/1000000)⟩⟩, .regular ⟨.polynomial 100,[40, 193, 14, 212, 219, 54, 72],⟨areaIndex (5,7,9),true,(63543/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(63543/500000)⟩, ⟨areaIndex (4,6,7),true,(198077/1000000)⟩, ⟨areaIndex (1,4,8),true,(27703/125000)⟩,
   ⟨areaIndex (2,4,8),true,(30271/200000)⟩, ⟨areaIndex (4,5,7),true,(42621/200000)⟩, ⟨areaIndex (0,4,8),true,(228389/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(9143/40000)⟩, ⟨areaIndex (6,7,8),true,(151197/1000000)⟩, ⟨areaIndex (0,6,8),true,(223133/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(262483/1000000)⟩, ⟨areaIndex (0,7,8),true,(64577/500000)⟩, ⟨areaIndex (1,6,7),true,(37627/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 43,[211, 43, 30, 17, 41, 197, 177],⟨areaIndex (5,8,9),true,(214793/1000000)⟩⟩, .regular ⟨.polynomial 101,[73, 44, 25, 18, 41, 198, 178],⟨areaIndex (6,8,9),true,(13829/62500)⟩⟩,
   .regular ⟨.polynomial 102,[15, 23, 24],⟨areaIndex (0,2,3),true,(58467/125000)⟩⟩, .regular ⟨.polynomial 44,[12, 246, 223],⟨areaIndex (0,2,5),true,(448483/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 14, 51],⟨areaIndex (0,2,8),true,(190653/500000)⟩⟩, .regular ⟨.polynomial 103,[194, 251, 23],⟨areaIndex (0,5,8),false,(10096/15625)⟩⟩,
   .regular ⟨.polynomial 46,[252, 14, 209],⟨areaIndex (0,3,6),true,(409133/1000000)⟩⟩, .regular ⟨.polynomial 47,[28, 248, 62],⟨areaIndex (0,3,9),true,(50661/125000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 243, 30],⟨areaIndex (1,2,3),true,(106363/250000)⟩⟩, .regular ⟨.polynomial 51,[25, 241, 229],⟨areaIndex (1,2,5),true,(426307/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[22, 95, 57],⟨areaIndex (1,2,8),true,(46563/125000)⟩⟩, .regular ⟨.polynomial 52,[31, 13, 219],⟨areaIndex (1,3,4),true,(418629/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(418629/1000000)⟩, ⟨areaIndex (1,2,8),true,(46563/125000)⟩, ⟨areaIndex (1,2,5),true,(426307/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(106363/250000)⟩, ⟨areaIndex (0,3,9),true,(50661/125000)⟩, ⟨areaIndex (0,3,6),true,(409133/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(10096/15625)⟩, ⟨areaIndex (0,2,8),true,(190653/500000)⟩, ⟨areaIndex (0,2,5),true,(448483/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(58467/125000)⟩, ⟨areaIndex (6,8,9),true,(13829/62500)⟩, ⟨areaIndex (5,8,9),true,(214793/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 53,[32, 18, 215],⟨areaIndex (1,3,6),true,(21279/50000)⟩⟩, .regular ⟨.polynomial 55,[245, 24, 209],⟨areaIndex (1,5,7),true,(74827/200000)⟩⟩,
   .regular ⟨.polynomial 56,[33, 17, 222],⟨areaIndex (2,3,4),true,(106959/250000)⟩⟩, .regular ⟨.polynomial 105,[34, 64, 33],⟨areaIndex (2,3,5),true,(720903/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[238, 235, 20],⟨areaIndex (2,4,5),true,(79821/200000)⟩⟩, .regular ⟨.polynomial 58,[239, 234, 18],⟨areaIndex (2,4,6),true,(384077/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[237, 231, 18],⟨areaIndex (2,5,9),true,(156543/500000)⟩⟩, .regular ⟨.polynomial 61,[227, 36, 216],⟨areaIndex (3,4,9),true,(310731/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[38, 222, 65],⟨areaIndex (3,5,7),true,(420823/1000000)⟩⟩, .regular ⟨.polynomial 63,[39, 38, 20],⟨areaIndex (3,5,9),true,(480517/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[225, 224, 29],⟨areaIndex (3,6,7),true,(337197/1000000)⟩⟩, .regular ⟨.polynomial 65,[226, 40, 21],⟨areaIndex (3,6,9),true,(87799/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(87799/200000)⟩, ⟨areaIndex (3,6,7),true,(337197/1000000)⟩, ⟨areaIndex (3,5,9),true,(480517/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(420823/1000000)⟩, ⟨areaIndex (3,4,9),true,(310731/1000000)⟩, ⟨areaIndex (2,5,9),true,(156543/500000)⟩,
   ⟨areaIndex (2,4,6),true,(384077/1000000)⟩, ⟨areaIndex (2,4,5),true,(79821/200000)⟩, ⟨areaIndex (2,3,5),true,(720903/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(106959/250000)⟩, ⟨areaIndex (1,5,7),true,(74827/200000)⟩, ⟨areaIndex (1,3,6),true,(21279/50000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.support 67 ⟨areaIndex (0,3,6), areaIndex (3,6,7), areaIndex (0,6,7), (1023/1000)⟩ [17, 80] ⟨areaIndex (0,6,7),true,(218631/1000000)⟩, .support 68 ⟨areaIndex (3,6,7), areaIndex (0,3,6), areaIndex (0,3,7), (1023/1000)⟩ [2, 92] ⟨areaIndex (0,3,7),true,(72603/500000)⟩,
   .regular ⟨.polynomial 70,[10],⟨areaIndex (3,4,5),false,(279097/1000000)⟩⟩, .regular ⟨.polynomial 71,[12],⟨areaIndex (2,4,5),false,(143041/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[218, 248, 271, 37, 33, 31, 88],⟨areaIndex (4,6,8),true,(143649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[218, 44, 272, 22, 288, 20, 19],⟨areaIndex (1,2,6),true,(141533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[219, 45, 273, 23, 93, 265, 16],⟨areaIndex (1,6,7),true,(225557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,3,5, true⟩,[220, 46, 274, 24, 220],⟨areaIndex (3,5,6),false,(94501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[221, 50, 85, 278, 290, 269],⟨areaIndex (1,3,8),true,(52297/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[222, 51, 86, 279, 96, 268, 19],⟨areaIndex (1,7,8),true,(62107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,6), 8,1,5, false⟩,[101, 237, 42, 280, 290, 216, 48],⟨areaIndex (1,5,8),false,(88479/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,2,3, false⟩,[102, 238, 43, 281, 32, 75],⟨areaIndex (2,3,8),true,(93857/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(93857/500000)⟩, ⟨areaIndex (1,5,8),false,(88479/125000)⟩, ⟨areaIndex (1,7,8),true,(62107/500000)⟩,
   ⟨areaIndex (1,3,8),true,(52297/500000)⟩, ⟨areaIndex (3,5,6),false,(94501/250000)⟩, ⟨areaIndex (1,6,7),true,(225557/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(141533/500000)⟩, ⟨areaIndex (4,6,8),true,(143649/1000000)⟩, ⟨areaIndex (2,4,5),false,(143041/250000)⟩,
   ⟨areaIndex (3,4,5),false,(279097/1000000)⟩, ⟨areaIndex (0,3,7),true,(72603/500000)⟩, ⟨areaIndex (0,6,7),true,(218631/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,6), 8,2,5, false⟩,[103, 239, 44, 282, 32, 131, 256],⟨areaIndex (2,5,8),false,(530911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,2,6, false⟩,[104, 240, 45, 283, 46, 110],⟨areaIndex (2,6,8),false,(6051/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,6), 8,3,5, false⟩,[105, 241, 46, 284, 80, 53],⟨areaIndex (3,5,8),true,(70833/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,3,9, true⟩,[106, 242, 47, 285, 31, 15],⟨areaIndex (3,8,9),true,(134803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,8, true⟩,[226, 234, 281, 15, 45, 11, 237],⟨areaIndex (4,7,8),true,(7501/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[226, 63, 276, 53, 95, 36, 287],⟨areaIndex (0,7,8),true,(70371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,5, false⟩,[103, 89, 8, 54, 226, 7],⟨areaIndex (1,5,7),false,(38497/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,6), 8,1,2, true⟩,[109, 246, 49, 10, 228, 208],⟨areaIndex (1,2,8),false,(292419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,3, true⟩,[1, 240, 13, 276, 302, 233, 18],⟨areaIndex (0,3,6),false,(566581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,3, true⟩,[2, 241, 14, 277, 227, 280],⟨areaIndex (1,3,6),false,(338563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,3,4, false⟩,[3, 242, 15, 278, 34, 257, 74],⟨areaIndex (3,4,6),true,(10831/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 7,5,8, true⟩,[225, 241, 275, 16, 98, 93, 46],⟨areaIndex (5,7,8),true,(196701/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(196701/1000000)⟩, ⟨areaIndex (3,4,6),true,(10831/62500)⟩, ⟨areaIndex (1,3,6),false,(338563/500000)⟩,
   ⟨areaIndex (0,3,6),false,(566581/1000000)⟩, ⟨areaIndex (1,2,8),false,(292419/500000)⟩, ⟨areaIndex (1,5,7),false,(38497/62500)⟩,
   ⟨areaIndex (0,7,8),true,(70371/500000)⟩, ⟨areaIndex (4,7,8),true,(7501/62500)⟩, ⟨areaIndex (3,8,9),true,(134803/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(70833/500000)⟩, ⟨areaIndex (2,6,8),false,(6051/12500)⟩, ⟨areaIndex (2,5,8),false,(530911/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[121, 25, 265, 70, 31, 259, 249],⟨areaIndex (4,5,7),true,(226571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 8,0,1, false⟩,[122, 252, 97, 13, 308, 307, 304],⟨areaIndex (0,1,8),true,(6523/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 8,0,6, true⟩,[123, 253, 98, 14, 59, 43],⟨areaIndex (0,6,8),true,(227447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 8,1,6, true⟩,[124, 254, 99, 15, 21, 38],⟨areaIndex (1,6,8),true,(237797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 8,3,4, false⟩,[125, 255, 100, 16, 37, 5],⟨areaIndex (3,4,8),true,(18717/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 8,4,5, false⟩,[126, 256, 101, 17, 36, 264, 254],⟨areaIndex (4,5,8),true,(129839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[26, 5, 273, 276, 231, 27],⟨areaIndex (3,4,7),false,(222919/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[27, 6, 274, 277, 150, 266],⟨areaIndex (3,5,7),false,(119407/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,6, true⟩,[28, 7, 275, 278, 129, 9, 71],⟨areaIndex (3,6,7),false,(92989/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[29, 8, 276, 279, 281, 37, 35],⟨areaIndex (3,7,9),true,(191377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[21, 10, 105, 277, 54, 53],⟨areaIndex (0,2,7),true,(79049/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[22, 11, 106, 278, 249, 53],⟨areaIndex (0,5,7),false,(297607/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(297607/500000)⟩, ⟨areaIndex (0,2,7),true,(79049/500000)⟩, ⟨areaIndex (3,7,9),true,(191377/1000000)⟩,
   ⟨areaIndex (3,6,7),false,(92989/200000)⟩, ⟨areaIndex (3,5,7),false,(119407/200000)⟩, ⟨areaIndex (3,4,7),false,(222919/500000)⟩,
   ⟨areaIndex (4,5,8),true,(129839/1000000)⟩, ⟨areaIndex (3,4,8),true,(18717/200000)⟩, ⟨areaIndex (1,6,8),true,(237797/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(227447/1000000)⟩, ⟨areaIndex (0,1,8),true,(6523/50000)⟩, ⟨areaIndex (4,5,7),true,(226571/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[23, 12, 107, 279, 50, 49],⟨areaIndex (1,2,7),true,(152041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,2,3, false⟩,[23, 68, 108, 278, 101, 25],⟨areaIndex (2,3,7),true,(194131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,5,6, false⟩,[7, 21, 264, 9, 77, 263, 258],⟨areaIndex (5,6,8),true,(57527/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[233, 260, 23, 10, 300, 296, 293],⟨areaIndex (1,5,8),true,(479073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[234, 261, 24, 11, 48, 47, 45],⟨areaIndex (2,5,8),true,(206299/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,6, true⟩,[235, 262, 25, 12, 105, 47, 280],⟨areaIndex (2,6,8),true,(387621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[236, 263, 26, 13, 4, 288, 279],⟨areaIndex (2,7,8),true,(111899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[237, 264, 27, 14, 46, 18, 67],⟨areaIndex (5,7,8),true,(104463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,6,7, false⟩,[238, 265, 28, 15, 45, 69, 262],⟨areaIndex (6,7,8),true,(167097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,7), 8,2,9, false⟩,[12, 0, 271, 272, 293, 284, 282],⟨areaIndex (2,8,9),true,(32551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,7), 8,3,4, false⟩,[13, 1, 272, 273, 23, 98],⟨areaIndex (3,4,8),true,(94507/1000000)⟩⟩, .regular ⟨.polynomial 72,[274, 8],⟨areaIndex (0,3,5),true,(89363/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(89363/125000)⟩, ⟨areaIndex (3,4,8),true,(94507/1000000)⟩, ⟨areaIndex (2,8,9),true,(32551/250000)⟩,
   ⟨areaIndex (6,7,8),true,(167097/1000000)⟩, ⟨areaIndex (5,7,8),true,(104463/500000)⟩, ⟨areaIndex (2,7,8),true,(111899/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(387621/1000000)⟩, ⟨areaIndex (2,5,8),true,(206299/500000)⟩, ⟨areaIndex (1,5,8),true,(479073/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(57527/500000)⟩, ⟨areaIndex (2,3,7),true,(194131/1000000)⟩, ⟨areaIndex (1,2,7),true,(152041/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 74,[5, 274],⟨areaIndex (2,3,6),true,(711749/1000000)⟩⟩, .regular ⟨.polynomial 75,[14, 47, 11],⟨areaIndex (0,2,3),true,(99487/200000)⟩⟩,
   .regular ⟨.polynomial 76,[15, 32, 7],⟨areaIndex (0,2,8),true,(410739/1000000)⟩⟩, .regular ⟨.polynomial 107,[321, 80, 4],⟨areaIndex (0,3,4),true,(51987/125000)⟩⟩,
   .regular ⟨.polynomial 77,[322, 25, 279],⟨areaIndex (0,3,6),true,(413447/1000000)⟩⟩, .regular ⟨.polynomial 78,[51, 318, 19],⟨areaIndex (0,3,9),true,(429583/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[321, 53, 274],⟨areaIndex (0,5,7),true,(404631/1000000)⟩⟩, .regular ⟨.polynomial 108,[54, 320, 273],⟨areaIndex (0,6,9),true,(404631/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 312, 300],⟨areaIndex (1,2,5),true,(234533/500000)⟩⟩, .regular ⟨.polynomial 109,[20, 47, 14],⟨areaIndex (1,2,8),true,(194077/500000)⟩⟩,
   .regular ⟨.polynomial 80,[49, 30, 285],⟨areaIndex (1,3,6),true,(435391/1000000)⟩⟩, .regular ⟨.polynomial 82,[315, 52, 279],⟨areaIndex (1,5,7),true,(411557/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(411557/1000000)⟩, ⟨areaIndex (1,3,6),true,(435391/1000000)⟩, ⟨areaIndex (1,2,8),true,(194077/500000)⟩,
   ⟨areaIndex (1,2,5),true,(234533/500000)⟩, ⟨areaIndex (0,6,9),true,(404631/1000000)⟩, ⟨areaIndex (0,5,7),true,(404631/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(429583/1000000)⟩, ⟨areaIndex (0,3,6),true,(413447/1000000)⟩, ⟨areaIndex (0,3,4),true,(51987/125000)⟩,
   ⟨areaIndex (0,2,8),true,(410739/1000000)⟩, ⟨areaIndex (0,2,3),true,(99487/200000)⟩, ⟨areaIndex (2,3,6),true,(711749/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 110,[48, 87, 13],⟨areaIndex (2,3,4),true,(54197/125000)⟩⟩, .regular ⟨.polynomial 111,[49, 20, 46],⟨areaIndex (2,3,5),true,(370989/500000)⟩⟩,
   .regular ⟨.polynomial 112,[159, 20, 289],⟨areaIndex (2,3,8),false,(73033/250000)⟩⟩, .regular ⟨.polynomial 83,[309, 306, 38],⟨areaIndex (2,4,5),true,(412571/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[307, 21, 20],⟨areaIndex (2,5,8),true,(16553/40000)⟩⟩, .regular ⟨.polynomial 84,[52, 308, 22],⟨areaIndex (5,7,8),false,(81503/250000)⟩⟩,
   .regular ⟨.polynomial 86,[51, 292, 22],⟨areaIndex (3,5,7),true,(55449/125000)⟩⟩, .regular ⟨.polynomial 87,[294, 293, 22],⟨areaIndex (3,6,7),true,(353097/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[295, 52, 90],⟨areaIndex (3,6,9),true,(449067/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 308, 317, 75, 166],⟨areaIndex (2,4,9),true,(50691/250000)⟩⟩,
   .regular ⟨.polynomial 89,[21, 27, 58, 311, 56],⟨areaIndex (2,3,7),true,(200589/1000000)⟩⟩, .regular ⟨.polynomial 90,[353, 56, 341, 332, 284],⟨areaIndex (1,3,8),true,(4189/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(4189/40000)⟩, ⟨areaIndex (2,3,7),true,(200589/1000000)⟩, ⟨areaIndex (2,4,9),true,(50691/250000)⟩,
   ⟨areaIndex (3,6,9),true,(449067/1000000)⟩, ⟨areaIndex (3,6,7),true,(353097/1000000)⟩, ⟨areaIndex (3,5,7),true,(55449/125000)⟩,
   ⟨areaIndex (5,7,8),false,(81503/250000)⟩, ⟨areaIndex (2,5,8),true,(16553/40000)⟩, ⟨areaIndex (2,4,5),true,(412571/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(73033/250000)⟩, ⟨areaIndex (2,3,5),true,(370989/500000)⟩, ⟨areaIndex (2,3,4),true,(54197/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 113,[354, 4, 19, 331, 50],⟨areaIndex (0,3,7),true,(73043/500000)⟩⟩, .regular ⟨.polynomial 8,[23, 300, 343, 24, 52],⟨areaIndex (2,3,8),true,(99239/500000)⟩⟩,
   .regular ⟨.polynomial 114,[22, 301, 344, 51, 53],⟨areaIndex (3,4,8),true,(96711/1000000)⟩⟩, .regular ⟨.polynomial 9,[27, 302, 345, 114, 54],⟨areaIndex (3,5,8),true,(146059/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[346, 7, 22, 303, 55],⟨areaIndex (3,8,9),true,(144223/1000000)⟩⟩, .regular ⟨.polynomial 115,[29, 297, 344, 10, 41],⟨areaIndex (3,5,6),true,(18101/100000)⟩⟩,
   .regular ⟨.polynomial 116,[345, 102, 344, 298, 42],⟨areaIndex (5,6,9),true,(128291/1000000)⟩⟩, .regular ⟨.polynomial 117,[177, 71, 26, 323, 30],⟨areaIndex (0,5,6),false,(5067/20000)⟩⟩,
   .regular ⟨.polynomial 16,[269, 72, 21, 324, 31],⟨areaIndex (1,5,6),false,(32049/125000)⟩⟩, .regular ⟨.polynomial 92,[26, 38, 63, 324, 15],⟨areaIndex (0,2,7),true,(22379/125000)⟩⟩,
   .regular ⟨.polynomial 93,[22, 39, 72, 325, 16],⟨areaIndex (1,2,7),true,(35339/200000)⟩⟩, .regular ⟨.polynomial 118,[32, 310, 353, 41, 20],⟨areaIndex (0,6,8),true,(254157/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(254157/1000000)⟩, ⟨areaIndex (1,2,7),true,(35339/200000)⟩, ⟨areaIndex (0,2,7),true,(22379/125000)⟩,
   ⟨areaIndex (1,5,6),false,(32049/125000)⟩, ⟨areaIndex (0,5,6),false,(5067/20000)⟩, ⟨areaIndex (5,6,9),true,(128291/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(18101/100000)⟩, ⟨areaIndex (3,8,9),true,(144223/1000000)⟩, ⟨areaIndex (3,5,8),true,(146059/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(96711/1000000)⟩, ⟨areaIndex (2,3,8),true,(99239/500000)⟩, ⟨areaIndex (0,3,7),true,(73043/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 119,[26, 311, 12, 42, 21],⟨areaIndex (1,6,8),true,(65631/250000)⟩⟩, .regular ⟨.polynomial 120,[28, 32, 329, 367, 341, 35, 298],⟨areaIndex (1,2,6),true,(145501/500000)⟩⟩,
   .regular ⟨.polynomial 94,[342, 13, 306, 368, 26, 33, 299],⟨areaIndex (1,6,7),true,(226861/1000000)⟩⟩, .regular ⟨.polynomial 18,[37, 343, 38, 367, 34, 30, 293],⟨areaIndex (0,2,6),true,(309429/1000000)⟩⟩,
   .regular ⟨.polynomial 121,[40, 334, 33, 27, 15, 24, 56],⟨areaIndex (0,2,4),true,(506159/1000000)⟩⟩, .regular ⟨.polynomial 122,[29, 116, 79, 25, 49, 335, 23],⟨areaIndex (1,2,4),true,(484927/1000000)⟩⟩,
   .regular ⟨.polynomial 123,[310, 44, 308, 25, 11, 47, 76],⟨areaIndex (5,7,9),true,(33543/250000)⟩⟩, .regular ⟨.polynomial 98,[2, 15, 118, 43, 40, 326, 210],⟨areaIndex (0,4,8),true,(60731/250000)⟩⟩,
   .regular ⟨.polynomial 124,[2, 16, 119, 353, 34, 327, 211],⟨areaIndex (1,4,8),true,(59937/250000)⟩⟩, .regular ⟨.polynomial 99,[29, 25, 336, 70, 339, 15, 190],⟨areaIndex (4,5,7),true,(115579/500000)⟩⟩,
   .regular ⟨.polynomial 27,[315, 45, 48, 71, 24, 321, 286],⟨areaIndex (2,4,8),true,(19383/125000)⟩⟩, .regular ⟨.polynomial 41,[34, 315, 330, 336, 31, 27, 214],⟨areaIndex (4,6,7),true,(214607/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(214607/1000000)⟩, ⟨areaIndex (2,4,8),true,(19383/125000)⟩, ⟨areaIndex (4,5,7),true,(115579/500000)⟩,
   ⟨areaIndex (1,4,8),true,(59937/250000)⟩, ⟨areaIndex (0,4,8),true,(60731/250000)⟩, ⟨areaIndex (5,7,9),true,(33543/250000)⟩,
   ⟨areaIndex (1,2,4),true,(484927/1000000)⟩, ⟨areaIndex (0,2,4),true,(506159/1000000)⟩, ⟨areaIndex (0,2,6),true,(309429/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(226861/1000000)⟩, ⟨areaIndex (1,2,6),true,(145501/500000)⟩, ⟨areaIndex (1,6,8),true,(65631/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 125,[378, 314, 355, 40, 183, 27, 298],⟨areaIndex (0,3,7),true,(7337/50000)⟩⟩, .regular ⟨.polynomial 43,[332, 51, 33, 20, 35, 318, 298],⟨areaIndex (5,8,9),true,(236979/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[75, 52, 104, 21, 49, 319, 299],⟨areaIndex (6,8,9),true,(48587/200000)⟩⟩, .regular ⟨.polynomial 102,[17, 2, 28],⟨areaIndex (0,2,3),true,(526361/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 367, 344],⟨areaIndex (0,2,5),true,(495429/1000000)⟩⟩, .regular ⟨.polynomial 45,[19, 83, 58],⟨areaIndex (0,2,8),true,(431673/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[372, 18, 329],⟨areaIndex (0,3,6),true,(440157/1000000)⟩⟩, .regular ⟨.polynomial 47,[6, 368, 69],⟨areaIndex (0,3,9),true,(431117/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[371, 20, 65],⟨areaIndex (0,5,8),true,(462211/1000000)⟩⟩, .regular ⟨.polynomial 50,[22, 364, 34],⟨areaIndex (1,2,3),true,(117571/250000)⟩⟩,
   .regular ⟨.polynomial 51,[20, 362, 350],⟨areaIndex (1,2,5),true,(238501/500000)⟩⟩, .regular ⟨.polynomial 104,[24, 97, 64],⟨areaIndex (1,2,8),true,(51601/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(51601/125000)⟩, ⟨areaIndex (1,2,5),true,(238501/500000)⟩, ⟨areaIndex (1,2,3),true,(117571/250000)⟩,
   ⟨areaIndex (0,5,8),true,(462211/1000000)⟩, ⟨areaIndex (0,3,9),true,(431117/1000000)⟩, ⟨areaIndex (0,3,6),true,(440157/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(431673/1000000)⟩, ⟨areaIndex (0,2,5),true,(495429/1000000)⟩, ⟨areaIndex (0,2,3),true,(526361/1000000)⟩,
   ⟨areaIndex (6,8,9),true,(48587/200000)⟩, ⟨areaIndex (5,8,9),true,(236979/1000000)⟩, ⟨areaIndex (0,3,7),true,(7337/50000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 52,[36, 15, 33],⟨areaIndex (1,3,4),true,(13787/31250)⟩⟩, .regular ⟨.polynomial 53,[37, 24, 336],⟨areaIndex (1,3,6),true,(460249/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[366, 23, 330],⟨areaIndex (1,5,7),true,(412861/1000000)⟩⟩, .regular ⟨.polynomial 56,[37, 16, 36],⟨areaIndex (2,3,4),true,(450253/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[38, 47, 36],⟨areaIndex (2,3,5),true,(379181/500000)⟩⟩, .regular ⟨.polynomial 106,[359, 356, 19],⟨areaIndex (2,4,5),true,(208579/500000)⟩⟩,
   .regular ⟨.polynomial 58,[360, 355, 18],⟨areaIndex (2,4,6),true,(400607/1000000)⟩⟩, .regular ⟨.polynomial 59,[358, 352, 24],⟨areaIndex (2,5,9),true,(80043/250000)⟩⟩,
   .regular ⟨.polynomial 126,[41, 342, 99],⟨areaIndex (3,4,7),true,(309727/1000000)⟩⟩, .regular ⟨.polynomial 61,[42, 40, 338],⟨areaIndex (3,4,9),true,(166967/500000)⟩⟩,
   .regular ⟨.polynomial 62,[42, 344, 74],⟨areaIndex (3,5,7),true,(89597/200000)⟩⟩, .regular ⟨.polynomial 63,[43, 42, 21],⟨areaIndex (3,5,9),true,(527261/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(527261/1000000)⟩, ⟨areaIndex (3,5,7),true,(89597/200000)⟩, ⟨areaIndex (3,4,9),true,(166967/500000)⟩,
   ⟨areaIndex (3,4,7),true,(309727/1000000)⟩, ⟨areaIndex (2,5,9),true,(80043/250000)⟩, ⟨areaIndex (2,4,6),true,(400607/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(208579/500000)⟩, ⟨areaIndex (2,3,5),true,(379181/500000)⟩, ⟨areaIndex (2,3,4),true,(450253/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(412861/1000000)⟩, ⟨areaIndex (1,3,6),true,(460249/1000000)⟩, ⟨areaIndex (1,3,4),true,(13787/31250)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 65,[347, 43, 21],⟨areaIndex (3,6,9),true,(240079/500000)⟩⟩, .support 67 ⟨areaIndex (0,3,6), areaIndex (3,6,7), areaIndex (0,6,7), (1023/1000)⟩ [18, 88] ⟨areaIndex (0,6,7),true,(240109/1000000)⟩,
   .support 68 ⟨areaIndex (3,6,7), areaIndex (0,3,6), areaIndex (0,3,7), (1023/1000)⟩ [54, 101] ⟨areaIndex (0,3,7),true,(4923/31250)⟩, .regular ⟨.polynomial 70,[10],⟨areaIndex (3,4,5),false,(120819/500000)⟩⟩,
   .regular ⟨.polynomial 71,[12],⟨areaIndex (2,4,5),false,(549747/1000000)⟩⟩, .regular ⟨.polynomial 71,[11],⟨areaIndex (2,3,4),false,(291421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[340, 370, 393, 38, 34, 31, 96],⟨areaIndex (4,6,8),true,(9151/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[340, 49, 394, 24, 410, 21, 20],⟨areaIndex (1,2,6),true,(64981/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[341, 50, 395, 25, 215, 387, 17],⟨areaIndex (1,6,7),true,(254899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,3,5, true⟩,[342, 51, 396, 26, 342],⟨areaIndex (3,5,6),false,(17349/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[343, 54, 25, 400, 412, 391],⟨areaIndex (1,3,8),true,(5279/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[344, 55, 26, 401, 218, 390, 20],⟨areaIndex (1,7,8),true,(3209/25000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(3209/25000)⟩, ⟨areaIndex (1,3,8),true,(5279/50000)⟩, ⟨areaIndex (3,5,6),false,(17349/50000)⟩,
   ⟨areaIndex (1,6,7),true,(254899/1000000)⟩, ⟨areaIndex (1,2,6),true,(64981/200000)⟩, ⟨areaIndex (4,6,8),true,(9151/62500)⟩,
   ⟨areaIndex (2,3,4),false,(291421/500000)⟩, ⟨areaIndex (2,4,5),false,(549747/1000000)⟩, ⟨areaIndex (3,4,5),false,(120819/500000)⟩,
   ⟨areaIndex (0,3,7),true,(4923/31250)⟩, ⟨areaIndex (0,6,7),true,(240109/1000000)⟩, ⟨areaIndex (3,6,9),true,(240079/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,6), 8,0,5, false⟩,[111, 359, 48, 402, 345, 52],⟨areaIndex (0,5,8),false,(632787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,1,5, false⟩,[112, 360, 49, 403, 413, 339, 52],⟨areaIndex (1,5,8),false,(172983/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,6), 8,2,3, false⟩,[113, 361, 50, 404, 34, 85],⟨areaIndex (2,3,8),true,(101613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,2,5, false⟩,[114, 362, 51, 405, 34, 254, 379],⟨areaIndex (2,5,8),false,(25633/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,6), 8,2,6, false⟩,[115, 363, 52, 406, 48, 233],⟨areaIndex (2,6,8),false,(11707/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,3,5, false⟩,[116, 364, 53, 407, 89, 59],⟨areaIndex (3,5,8),true,(147057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,6), 8,3,9, true⟩,[117, 365, 54, 408, 34, 17],⟨areaIndex (3,8,9),true,(74789/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,8, true⟩,[349, 357, 404, 17, 47, 12, 360],⟨areaIndex (4,7,8),true,(3829/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[350, 358, 405, 18, 35, 101, 42],⟨areaIndex (5,7,8),true,(10559/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[350, 70, 400, 58, 115, 39, 411],⟨areaIndex (0,7,8),true,(149211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,2, true⟩,[122, 99, 10, 59, 122],⟨areaIndex (1,2,7),false,(344579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,1,5, false⟩,[123, 100, 11, 60, 351, 9],⟨areaIndex (1,5,7),false,(602067/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(602067/1000000)⟩, ⟨areaIndex (1,2,7),false,(344579/1000000)⟩, ⟨areaIndex (0,7,8),true,(149211/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(10559/50000)⟩, ⟨areaIndex (4,7,8),true,(3829/31250)⟩, ⟨areaIndex (3,8,9),true,(74789/500000)⟩,
   ⟨areaIndex (3,5,8),true,(147057/1000000)⟩, ⟨areaIndex (2,6,8),false,(11707/25000)⟩, ⟨areaIndex (2,5,8),false,(25633/50000)⟩,
   ⟨areaIndex (2,3,8),true,(101613/500000)⟩, ⟨areaIndex (1,5,8),false,(172983/250000)⟩, ⟨areaIndex (0,5,8),false,(632787/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,6), 8,1,2, true⟩,[122, 371, 59, 13, 353, 333],⟨areaIndex (1,2,8),false,(36403/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,3, true⟩,[1, 365, 16, 401, 427, 358, 22],⟨areaIndex (0,3,6),false,(111489/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,2, true⟩,[2, 366, 17, 402, 354, 3],⟨areaIndex (1,2,6),false,(589411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,3,4, false⟩,[3, 367, 18, 403, 38, 382, 30],⟨areaIndex (3,4,6),true,(9013/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,3,5, false⟩,[4, 368, 19, 404, 409, 29],⟨areaIndex (3,5,6),true,(181997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,6, true⟩,[268, 30, 392, 78, 100, 393],⟨areaIndex (2,6,7),true,(93547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[247, 82, 0, 79, 433, 432, 429],⟨areaIndex (0,1,7),true,(12809/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[248, 83, 1, 80, 37, 386, 376],⟨areaIndex (4,5,7),true,(120559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 8,0,1, false⟩,[249, 379, 110, 17, 435, 434, 431],⟨areaIndex (0,1,8),true,(132251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 8,0,6, true⟩,[250, 380, 111, 18, 65, 50],⟨areaIndex (0,6,8),true,(129013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 8,1,6, true⟩,[251, 381, 112, 19, 26, 44],⟨areaIndex (1,6,8),true,(269967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 8,3,4, false⟩,[252, 382, 113, 20, 43, 7],⟨areaIndex (3,4,8),true,(101593/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(101593/1000000)⟩, ⟨areaIndex (1,6,8),true,(269967/1000000)⟩, ⟨areaIndex (0,6,8),true,(129013/500000)⟩,
   ⟨areaIndex (0,1,8),true,(132251/1000000)⟩, ⟨areaIndex (4,5,7),true,(120559/500000)⟩, ⟨areaIndex (0,1,7),true,(12809/125000)⟩,
   ⟨areaIndex (2,6,7),true,(93547/1000000)⟩, ⟨areaIndex (3,5,6),true,(181997/1000000)⟩, ⟨areaIndex (3,4,6),true,(9013/50000)⟩,
   ⟨areaIndex (1,2,6),false,(589411/1000000)⟩, ⟨areaIndex (0,3,6),false,(111489/200000)⟩, ⟨areaIndex (1,2,8),false,(36403/62500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 8,4,5, false⟩,[253, 383, 114, 21, 42, 391, 381],⟨areaIndex (4,5,8),true,(33003/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[32, 5, 400, 403, 31, 33],⟨areaIndex (3,4,7),false,(426523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,6, true⟩,[33, 6, 401, 404, 255, 10, 9],⟨areaIndex (3,6,7),false,(22501/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[34, 7, 402, 405, 407, 41, 39],⟨areaIndex (3,7,9),true,(207221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[24, 19, 117, 403, 59, 58],⟨areaIndex (0,2,7),true,(93223/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[25, 20, 118, 404, 375, 28],⟨areaIndex (0,5,7),false,(580587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[26, 21, 119, 405, 55, 54],⟨areaIndex (1,2,7),true,(89501/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,5, false⟩,[27, 22, 120, 406, 371, 29],⟨areaIndex (1,5,7),false,(591301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[28, 23, 121, 407, 48, 118],⟨areaIndex (2,7,9),true,(1461/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,2,3, false⟩,[28, 120, 122, 15, 116, 30],⟨areaIndex (2,3,7),true,(8427/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,5,6, false⟩,[8, 26, 392, 10, 17, 391, 386],⟨areaIndex (5,6,8),true,(59283/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[361, 388, 28, 11, 428, 424, 421],⟨areaIndex (1,5,8),true,(484781/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(484781/1000000)⟩, ⟨areaIndex (5,6,8),true,(59283/500000)⟩, ⟨areaIndex (2,3,7),true,(8427/40000)⟩,
   ⟨areaIndex (2,7,9),true,(1461/15625)⟩, ⟨areaIndex (1,5,7),false,(591301/1000000)⟩, ⟨areaIndex (1,2,7),true,(89501/500000)⟩,
   ⟨areaIndex (0,5,7),false,(580587/1000000)⟩, ⟨areaIndex (0,2,7),true,(93223/500000)⟩, ⟨areaIndex (3,7,9),true,(207221/1000000)⟩,
   ⟨areaIndex (3,6,7),false,(22501/50000)⟩, ⟨areaIndex (3,4,7),false,(426523/1000000)⟩, ⟨areaIndex (4,5,8),true,(33003/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[362, 389, 29, 12, 55, 54, 52],⟨areaIndex (2,5,8),true,(43121/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,6, true⟩,[363, 390, 30, 13, 120, 54, 408],⟨areaIndex (2,6,8),true,(396421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[364, 391, 31, 14, 4, 416, 5],⟨areaIndex (2,7,8),true,(115093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[365, 392, 32, 15, 52, 19, 80],⟨areaIndex (5,7,8),true,(703/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,6,7, false⟩,[366, 393, 33, 16, 104, 76, 390],⟨areaIndex (6,7,8),true,(178157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,7), 8,2,9, false⟩,[14, 0, 399, 400, 421, 412, 8],⟨areaIndex (2,8,9),true,(65771/500000)⟩⟩,
   .regular ⟨.polynomial 72,[401, 7],⟨areaIndex (0,3,5),true,(44901/62500)⟩⟩, .regular ⟨.polynomial 74,[4, 401],⟨areaIndex (2,3,6),true,(714943/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[15, 53, 10],⟨areaIndex (0,2,3),true,(554657/1000000)⟩⟩, .regular ⟨.polynomial 76,[16, 35, 6],⟨areaIndex (0,2,8),true,(1803/4000)⟩⟩,
   .regular ⟨.polynomial 77,[448, 24, 405],⟨areaIndex (0,3,6),true,(222013/500000)⟩⟩, .regular ⟨.polynomial 77,[33, 449, 406],⟨areaIndex (0,6,8),false,(74289/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,6,8),false,(74289/200000)⟩, ⟨areaIndex (0,3,6),true,(222013/500000)⟩, ⟨areaIndex (0,2,8),true,(1803/4000)⟩,
   ⟨areaIndex (0,2,3),true,(554657/1000000)⟩, ⟨areaIndex (2,3,6),true,(714943/1000000)⟩, ⟨areaIndex (0,3,5),true,(44901/62500)⟩,
   ⟨areaIndex (2,8,9),true,(65771/500000)⟩, ⟨areaIndex (6,7,8),true,(178157/1000000)⟩, ⟨areaIndex (5,7,8),true,(703/3125)⟩,
   ⟨areaIndex (2,7,8),true,(115093/1000000)⟩, ⟨areaIndex (2,6,8),true,(396421/1000000)⟩, ⟨areaIndex (2,5,8),true,(43121/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 78,[57, 445, 20],⟨areaIndex (0,3,9),true,(457757/1000000)⟩⟩, .regular ⟨.polynomial 79,[448, 59, 401],⟨areaIndex (0,5,7),true,(426109/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 438, 426],⟨areaIndex (1,2,5),true,(102181/200000)⟩⟩, .regular ⟨.polynomial 109,[20, 51, 12],⟨areaIndex (1,2,8),true,(84491/200000)⟩⟩,
   .regular ⟨.polynomial 127,[53, 16, 46],⟨areaIndex (1,3,5),true,(368709/500000)⟩⟩, .regular ⟨.polynomial 80,[54, 30, 412],⟨areaIndex (1,3,6),true,(468547/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[442, 57, 406],⟨areaIndex (1,5,7),true,(440899/1000000)⟩⟩, .regular ⟨.polynomial 82,[23, 443, 407],⟨areaIndex (1,6,7),false,(405301/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[53, 93, 32],⟨areaIndex (2,3,4),true,(459883/1000000)⟩⟩, .regular ⟨.polynomial 111,[54, 20, 51],⟨areaIndex (2,3,5),true,(781493/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[287, 20, 417],⟨areaIndex (2,3,8),false,(70833/250000)⟩⟩, .regular ⟨.polynomial 83,[437, 434, 39],⟨areaIndex (2,4,5),true,(213559/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(213559/500000)⟩, ⟨areaIndex (2,3,8),false,(70833/250000)⟩, ⟨areaIndex (2,3,5),true,(781493/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(459883/1000000)⟩, ⟨areaIndex (1,6,7),false,(405301/1000000)⟩, ⟨areaIndex (1,5,7),true,(440899/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(468547/1000000)⟩, ⟨areaIndex (1,3,5),true,(368709/500000)⟩, ⟨areaIndex (1,2,8),true,(84491/200000)⟩,
   ⟨areaIndex (1,2,5),true,(102181/200000)⟩, ⟨areaIndex (0,5,7),true,(426109/1000000)⟩, ⟨areaIndex (0,3,9),true,(457757/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 128,[438, 42, 96],⟨areaIndex (2,4,6),true,(200577/500000)⟩⟩, .regular ⟨.polynomial 84,[436, 22, 21],⟨areaIndex (2,5,8),true,(433053/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[58, 437, 23],⟨areaIndex (5,7,8),false,(304567/1000000)⟩⟩, .regular ⟨.polynomial 129,[438, 30, 104],⟨areaIndex (2,5,9),true,(80169/250000)⟩⟩,
   .regular ⟨.polynomial 130,[46, 31, 414],⟨areaIndex (2,6,9),true,(280051/1000000)⟩⟩, .regular ⟨.polynomial 87,[424, 423, 24],⟨areaIndex (3,6,7),true,(364157/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[425, 59, 99],⟨areaIndex (3,6,9),true,(485513/1000000)⟩⟩, .regular ⟨.polynomial 6,[10, 2, 447, 6, 296],⟨areaIndex (2,4,9),true,(214943/1000000)⟩⟩,
   .regular ⟨.polynomial 131,[24, 443, 34, 444, 319],⟨areaIndex (2,6,7),true,(94909/1000000)⟩⟩, .regular ⟨.polynomial 89,[25, 30, 66, 0, 64],⟨areaIndex (2,3,7),true,(108453/500000)⟩⟩,
   .regular ⟨.polynomial 132,[445, 28, 6, 31, 66],⟨areaIndex (2,7,9),true,(47927/500000)⟩⟩, .regular ⟨.polynomial 133,[485, 430, 473, 17, 57],⟨areaIndex (1,3,8),true,(106739/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(106739/1000000)⟩, ⟨areaIndex (2,7,9),true,(47927/500000)⟩, ⟨areaIndex (2,3,7),true,(108453/500000)⟩,
   ⟨areaIndex (2,6,7),true,(94909/1000000)⟩, ⟨areaIndex (2,4,9),true,(214943/1000000)⟩, ⟨areaIndex (3,6,9),true,(485513/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(364157/1000000)⟩, ⟨areaIndex (2,6,9),true,(280051/1000000)⟩, ⟨areaIndex (2,5,9),true,(80169/250000)⟩,
   ⟨areaIndex (5,7,8),false,(304567/1000000)⟩, ⟨areaIndex (2,5,8),true,(433053/1000000)⟩, ⟨areaIndex (2,4,6),true,(200577/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 8,[27, 431, 474, 28, 58],⟨areaIndex (2,3,8),true,(21181/100000)⟩⟩, .regular ⟨.polynomial 9,[30, 432, 475, 56, 59],⟨areaIndex (3,5,8),true,(75109/500000)⟩⟩,
   .regular ⟨.polynomial 91,[476, 7, 25, 433, 60],⟨areaIndex (3,8,9),true,(19671/125000)⟩⟩, .regular ⟨.polynomial 134,[18, 434, 2, 59, 304],⟨areaIndex (3,4,8),true,(20951/200000)⟩⟩,
   .regular ⟨.polynomial 117,[306, 78, 29, 452, 32],⟨areaIndex (0,5,6),false,(111563/500000)⟩⟩, .regular ⟨.polynomial 16,[62, 79, 23, 453, 33],⟨areaIndex (1,5,6),false,(56277/250000)⟩⟩,
   .regular ⟨.polynomial 135,[24, 430, 466, 12, 22],⟨areaIndex (3,5,6),true,(191071/1000000)⟩⟩, .regular ⟨.polynomial 136,[0, 429, 12, 431, 52],⟨areaIndex (5,6,9),true,(139821/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[30, 41, 70, 455, 17],⟨areaIndex (0,2,7),true,(25823/125000)⟩⟩, .regular ⟨.polynomial 93,[26, 42, 81, 456, 18],⟨areaIndex (1,2,7),true,(102903/500000)⟩⟩,
   .regular ⟨.polynomial 118,[36, 441, 484, 44, 23],⟨areaIndex (0,6,8),true,(34759/125000)⟩⟩, .regular ⟨.polynomial 118,[37, 442, 485, 45, 35],⟨areaIndex (2,3,8),true,(212109/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(212109/1000000)⟩, ⟨areaIndex (0,6,8),true,(34759/125000)⟩, ⟨areaIndex (1,2,7),true,(102903/500000)⟩,
   ⟨areaIndex (0,2,7),true,(25823/125000)⟩, ⟨areaIndex (5,6,9),true,(139821/1000000)⟩, ⟨areaIndex (3,5,6),true,(191071/1000000)⟩,
   ⟨areaIndex (1,5,6),false,(56277/250000)⟩, ⟨areaIndex (0,5,6),false,(111563/500000)⟩, ⟨areaIndex (3,4,8),true,(20951/200000)⟩,
   ⟨areaIndex (3,8,9),true,(19671/125000)⟩, ⟨areaIndex (3,5,8),true,(75109/500000)⟩, ⟨areaIndex (2,3,8),true,(21181/100000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 119,[32, 443, 12, 46, 25],⟨areaIndex (1,6,8),true,(36001/125000)⟩⟩, .regular ⟨.polynomial 120,[34, 38, 461, 499, 473, 40, 430],⟨areaIndex (1,2,6),true,(334453/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[474, 95, 438, 500, 31, 39, 431],⟨areaIndex (1,6,7),true,(257173/1000000)⟩⟩, .regular ⟨.polynomial 137,[30, 37, 454, 6, 27, 96, 338],⟨areaIndex (0,4,7),true,(311421/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 476, 44, 500, 41, 37, 426],⟨areaIndex (0,2,6),true,(5443/15625)⟩⟩, .regular ⟨.polynomial 122,[34, 126, 89, 29, 53, 467, 26],⟨areaIndex (1,2,4),true,(8633/15625)⟩⟩,
   .regular ⟨.polynomial 123,[442, 48, 440, 28, 10, 51, 85],⟨areaIndex (5,7,9),true,(146493/1000000)⟩⟩, .regular ⟨.polynomial 124,[1, 17, 128, 38, 39, 458, 342],⟨areaIndex (1,4,8),true,(52179/200000)⟩⟩,
   .regular ⟨.polynomial 99,[32, 26, 467, 76, 470, 13, 321],⟨areaIndex (4,5,7),true,(245967/1000000)⟩⟩, .regular ⟨.polynomial 27,[446, 49, 51, 77, 25, 452, 417],⟨areaIndex (2,4,8),true,(79389/500000)⟩⟩,
   .regular ⟨.polynomial 138,[506, 452, 39, 496, 75, 20, 64],⟨areaIndex (1,3,8),true,(56017/500000)⟩⟩, .regular ⟨.polynomial 139,[50, 70, 52, 1, 126, 19, 346],⟨areaIndex (0,4,8),true,(131857/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(131857/500000)⟩, ⟨areaIndex (1,3,8),true,(56017/500000)⟩, ⟨areaIndex (2,4,8),true,(79389/500000)⟩,
   ⟨areaIndex (4,5,7),true,(245967/1000000)⟩, ⟨areaIndex (1,4,8),true,(52179/200000)⟩, ⟨areaIndex (5,7,9),true,(146493/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(8633/15625)⟩, ⟨areaIndex (0,2,6),true,(5443/15625)⟩, ⟨areaIndex (0,4,7),true,(311421/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(257173/1000000)⟩, ⟨areaIndex (1,2,6),true,(334453/1000000)⟩, ⟨areaIndex (1,6,8),true,(36001/125000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 41,[39, 448, 463, 27, 36, 30, 347],⟨areaIndex (4,6,7),true,(57093/250000)⟩⟩, .regular ⟨.polynomial 43,[464, 55, 37, 22, 39, 450, 103],⟨areaIndex (5,8,9),true,(16313/62500)⟩⟩,
   .regular ⟨.polynomial 101,[82, 56, 37, 23, 54, 451, 104],⟨areaIndex (6,8,9),true,(263073/1000000)⟩⟩, .regular ⟨.polynomial 102,[18, 108, 29],⟨areaIndex (0,2,3),true,(290513/500000)⟩⟩,
   .regular ⟨.polynomial 140,[19, 12, 478],⟨areaIndex (0,2,4),true,(122201/200000)⟩⟩, .regular ⟨.polynomial 44,[12, 500, 477],⟨areaIndex (0,2,5),true,(33397/62500)⟩⟩,
   .regular ⟨.polynomial 45,[21, 92, 63],⟨areaIndex (0,2,8),true,(58861/125000)⟩⟩, .regular ⟨.polynomial 141,[505, 7, 27],⟨areaIndex (0,3,4),true,(461469/1000000)⟩⟩,
   .regular ⟨.polynomial 142,[57, 503, 25],⟨areaIndex (0,3,5),true,(728097/1000000)⟩⟩, .regular ⟨.polynomial 46,[507, 22, 464],⟨areaIndex (0,3,6),true,(58009/125000)⟩⟩,
   .regular ⟨.polynomial 49,[505, 23, 71],⟨areaIndex (0,5,8),true,(244819/500000)⟩⟩, .regular ⟨.polynomial 50,[25, 498, 37],⟨areaIndex (1,2,3),true,(8058/15625)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(8058/15625)⟩, ⟨areaIndex (0,5,8),true,(244819/500000)⟩, ⟨areaIndex (0,3,6),true,(58009/125000)⟩,
   ⟨areaIndex (0,3,5),true,(728097/1000000)⟩, ⟨areaIndex (0,3,4),true,(461469/1000000)⟩, ⟨areaIndex (0,2,8),true,(58861/125000)⟩,
   ⟨areaIndex (0,2,5),true,(33397/62500)⟩, ⟨areaIndex (0,2,4),true,(122201/200000)⟩, ⟨areaIndex (0,2,3),true,(290513/500000)⟩,
   ⟨areaIndex (6,8,9),true,(263073/1000000)⟩, ⟨areaIndex (5,8,9),true,(16313/62500)⟩, ⟨areaIndex (4,6,7),true,(57093/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 51,[22, 496, 484],⟨areaIndex (1,2,5),true,(520453/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 17, 33],⟨areaIndex (1,3,4),true,(119421/250000)⟩⟩,
   .regular ⟨.polynomial 143,[56, 498, 31],⟨areaIndex (1,3,5),true,(376309/500000)⟩⟩, .regular ⟨.polynomial 53,[16, 26, 470],⟨areaIndex (1,3,6),true,(246521/500000)⟩⟩,
   .regular ⟨.polynomial 55,[500, 25, 464],⟨areaIndex (1,5,7),true,(443173/1000000)⟩⟩, .regular ⟨.polynomial 56,[29, 19, 37],⟨areaIndex (2,3,4),true,(237821/500000)⟩⟩,
   .regular ⟨.polynomial 105,[30, 52, 40],⟨areaIndex (2,3,5),true,(39769/50000)⟩⟩, .regular ⟨.polynomial 106,[493, 490, 22],⟨areaIndex (2,4,5),true,(431967/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[494, 47, 19],⟨areaIndex (2,4,6),true,(416281/1000000)⟩⟩, .regular ⟨.polynomial 59,[492, 46, 26],⟨areaIndex (2,5,9),true,(335347/1000000)⟩⟩,
   .regular ⟨.polynomial 144,[49, 47, 468],⟨areaIndex (2,6,9),true,(283763/1000000)⟩⟩, .regular ⟨.polynomial 126,[43, 477, 111],⟨areaIndex (3,4,7),true,(320283/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(320283/1000000)⟩, ⟨areaIndex (2,6,9),true,(283763/1000000)⟩, ⟨areaIndex (2,5,9),true,(335347/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(416281/1000000)⟩, ⟨areaIndex (2,4,5),true,(431967/1000000)⟩, ⟨areaIndex (2,3,5),true,(39769/50000)⟩,
   ⟨areaIndex (2,3,4),true,(237821/500000)⟩, ⟨areaIndex (1,5,7),true,(443173/1000000)⟩, ⟨areaIndex (1,3,6),true,(246521/500000)⟩,
   ⟨areaIndex (1,3,5),true,(376309/500000)⟩, ⟨areaIndex (1,3,4),true,(119421/250000)⟩, ⟨areaIndex (1,2,5),true,(520453/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 61,[44, 45, 473],⟨areaIndex (3,4,9),true,(355123/1000000)⟩⟩, .regular ⟨.polynomial 62,[47, 479, 81],⟨areaIndex (3,5,7),true,(234089/500000)⟩⟩,
   .regular ⟨.polynomial 63,[48, 47, 24],⟨areaIndex (3,5,9),true,(284297/500000)⟩⟩, .regular ⟨.polynomial 65,[482, 48, 24],⟨areaIndex (3,6,9),true,(513441/1000000)⟩⟩,
   .support 67 ⟨areaIndex (0,3,6), areaIndex (3,6,7), areaIndex (0,6,7), (1023/1000)⟩ [18, 97] ⟨areaIndex (0,6,7),true,(10397/40000)⟩, .support 68 ⟨areaIndex (3,6,7), areaIndex (0,3,6), areaIndex (0,3,7), (1023/1000)⟩ [59, 111] ⟨areaIndex (0,3,7),true,(165723/1000000)⟩,
   .regular ⟨.polynomial 70,[11],⟨areaIndex (3,4,5),false,(10231/50000)⟩⟩, .regular ⟨.polynomial 71,[13],⟨areaIndex (2,4,5),false,(262179/500000)⟩⟩,
   .regular ⟨.polynomial 71,[12],⟨areaIndex (2,3,4),false,(568033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[475, 505, 528, 40, 25, 15, 496],⟨areaIndex (3,4,6),true,(183027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[476, 506, 529, 41, 34, 36, 105],⟨areaIndex (4,6,8),true,(30201/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[476, 52, 530, 25, 546, 23, 22],⟨areaIndex (1,2,6),true,(7261/20000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(7261/20000)⟩, ⟨areaIndex (4,6,8),true,(30201/200000)⟩, ⟨areaIndex (3,4,6),true,(183027/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(568033/1000000)⟩, ⟨areaIndex (2,4,5),false,(262179/500000)⟩, ⟨areaIndex (3,4,5),false,(10231/50000)⟩,
   ⟨areaIndex (0,3,7),true,(165723/1000000)⟩, ⟨areaIndex (0,6,7),true,(10397/40000)⟩, ⟨areaIndex (3,6,9),true,(513441/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(284297/500000)⟩, ⟨areaIndex (3,5,7),true,(234089/500000)⟩, ⟨areaIndex (3,4,9),true,(355123/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[477, 53, 531, 26, 113, 523, 19],⟨areaIndex (1,6,7),true,(69923/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[478, 59, 26, 535, 114, 524, 20],⟨areaIndex (1,7,8),true,(131617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,6), 8,0,2, true⟩,[120, 493, 51, 536, 482, 364],⟨areaIndex (0,2,8),false,(653497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,0,5, false⟩,[121, 494, 52, 537, 480, 58],⟨areaIndex (0,5,8),false,(623691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,6), 8,1,5, false⟩,[122, 495, 53, 538, 548, 474, 58],⟨areaIndex (1,5,8),false,(27273/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,2,3, false⟩,[123, 496, 54, 539, 37, 93],⟨areaIndex (2,3,8),true,(216209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,6), 8,2,4, false⟩,[124, 497, 55, 540, 37, 9, 21],⟨areaIndex (2,4,8),false,(51779/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,2,5, false⟩,[125, 498, 56, 541, 37, 390, 515],⟨areaIndex (2,5,8),false,(499703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,6), 8,2,6, false⟩,[126, 499, 57, 542, 51, 369],⟨areaIndex (2,6,8),false,(114199/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,3,4, false⟩,[127, 500, 58, 543, 37, 11],⟨areaIndex (3,4,8),true,(53761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,6), 8,3,5, false⟩,[128, 501, 59, 544, 37, 63],⟨areaIndex (3,5,8),true,(153347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,3,9, true⟩,[129, 502, 60, 545, 94, 19],⟨areaIndex (3,8,9),true,(162027/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(162027/1000000)⟩, ⟨areaIndex (3,5,8),true,(153347/1000000)⟩, ⟨areaIndex (3,4,8),true,(53761/500000)⟩,
   ⟨areaIndex (2,6,8),false,(114199/250000)⟩, ⟨areaIndex (2,5,8),false,(499703/1000000)⟩, ⟨areaIndex (2,4,8),false,(51779/250000)⟩,
   ⟨areaIndex (2,3,8),true,(216209/1000000)⟩, ⟨areaIndex (1,5,8),false,(27273/40000)⟩, ⟨areaIndex (0,5,8),false,(623691/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(653497/1000000)⟩, ⟨areaIndex (1,7,8),true,(131617/1000000)⟩, ⟨areaIndex (1,6,7),true,(69923/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,4,8, true⟩,[486, 494, 541, 19, 48, 13, 497],⟨areaIndex (4,7,8),true,(63107/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[487, 495, 542, 20, 38, 110, 47],⟨areaIndex (5,7,8),true,(46053/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[487, 76, 537, 64, 125, 43, 548],⟨areaIndex (0,7,8),true,(77953/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,2, true⟩,[134, 108, 13, 65, 562, 12],⟨areaIndex (0,2,7),false,(89579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,2, true⟩,[135, 109, 14, 66, 135],⟨areaIndex (1,2,7),false,(167869/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,1,5, false⟩,[136, 110, 15, 67, 489, 12],⟨areaIndex (1,5,7),false,(147333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,2, true⟩,[0, 502, 17, 538, 565, 496, 2],⟨areaIndex (0,2,6),false,(143223/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,3, true⟩,[1, 503, 18, 539, 565, 496, 25],⟨areaIndex (0,3,6),false,(27459/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,2, true⟩,[2, 504, 19, 540, 492, 3],⟨areaIndex (1,2,6),false,(583987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,3, true⟩,[3, 505, 20, 541, 491, 544],⟨areaIndex (1,3,6),false,(331493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,3,4, false⟩,[4, 506, 21, 542, 44, 521, 34],⟨areaIndex (3,4,6),true,(189571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,3,5, false⟩,[5, 507, 22, 543, 44, 33],⟨areaIndex (3,5,6),true,(24081/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(24081/125000)⟩, ⟨areaIndex (3,4,6),true,(189571/1000000)⟩, ⟨areaIndex (1,3,6),false,(331493/500000)⟩,
   ⟨areaIndex (1,2,6),false,(583987/1000000)⟩, ⟨areaIndex (0,3,6),false,(27459/50000)⟩, ⟨areaIndex (0,2,6),false,(143223/250000)⟩,
   ⟨areaIndex (1,5,7),false,(147333/250000)⟩, ⟨areaIndex (1,2,7),false,(167869/500000)⟩, ⟨areaIndex (0,2,7),false,(89579/250000)⟩,
   ⟨areaIndex (0,7,8),true,(77953/500000)⟩, ⟨areaIndex (5,7,8),true,(46053/200000)⟩, ⟨areaIndex (4,7,8),true,(63107/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[27, 14, 62, 18, 532, 0, 513],⟨areaIndex (5,6,8),true,(120853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,6, true⟩,[408, 35, 532, 87, 113, 533],⟨areaIndex (2,6,7),true,(95547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[387, 92, 0, 88, 573, 572, 569],⟨areaIndex (0,1,7),true,(4107/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[388, 93, 1, 89, 43, 526, 516],⟨areaIndex (4,5,7),true,(3949/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 8,0,1, false⟩,[389, 519, 122, 22, 575, 574, 571],⟨areaIndex (0,1,8),true,(66571/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 8,0,6, true⟩,[390, 520, 123, 23, 72, 55],⟨areaIndex (0,6,8),true,(279991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 8,1,2, true⟩,[391, 521, 124, 24, 503, 9],⟨areaIndex (1,2,8),false,(289849/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 8,1,6, true⟩,[392, 522, 125, 25, 31, 51],⟨areaIndex (1,6,8),true,(148311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 8,3,4, false⟩,[393, 523, 126, 26, 50, 9],⟨areaIndex (3,4,8),true,(110283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 8,4,5, false⟩,[394, 524, 127, 27, 49, 532, 522],⟨areaIndex (4,5,8),true,(66897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[38, 6, 541, 544, 52, 51],⟨areaIndex (2,3,7),true,(56357/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[39, 7, 542, 545, 38, 40],⟨areaIndex (3,4,7),false,(25177/62500)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(25177/62500)⟩, ⟨areaIndex (2,3,7),true,(56357/250000)⟩, ⟨areaIndex (4,5,8),true,(66897/500000)⟩,
   ⟨areaIndex (3,4,8),true,(110283/1000000)⟩, ⟨areaIndex (1,6,8),true,(148311/500000)⟩, ⟨areaIndex (1,2,8),false,(289849/500000)⟩,
   ⟨areaIndex (0,6,8),true,(279991/1000000)⟩, ⟨areaIndex (0,1,8),true,(66571/500000)⟩, ⟨areaIndex (4,5,7),true,(3949/15625)⟩,
   ⟨areaIndex (0,1,7),true,(4107/40000)⟩, ⟨areaIndex (2,6,7),true,(95547/1000000)⟩, ⟨areaIndex (5,6,8),true,(120853/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[40, 8, 543, 546, 419, 535],⟨areaIndex (3,5,7),false,(22751/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,6, true⟩,[41, 9, 544, 547, 398, 14, 13],⟨areaIndex (3,6,7),false,(430853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[42, 10, 545, 548, 550, 49, 47],⟨areaIndex (3,7,9),true,(223841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[43, 11, 546, 549, 129, 524, 73],⟨areaIndex (7,8,9),true,(70687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[32, 26, 133, 547, 70, 69],⟨areaIndex (0,2,7),true,(21071/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[33, 27, 134, 548, 519, 37],⟨areaIndex (0,5,7),false,(56887/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,5, false⟩,[34, 28, 135, 549, 514, 37],⟨areaIndex (1,5,7),false,(289837/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[35, 29, 136, 550, 57, 133],⟨areaIndex (2,7,9),true,(101719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,6,8, false⟩,[36, 30, 137, 551, 35, 19],⟨areaIndex (6,7,8),false,(14921/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,5,6, false⟩,[9, 32, 535, 12, 21, 534, 529],⟨areaIndex (5,6,8),true,(124221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[504, 531, 34, 13, 63, 62, 60],⟨areaIndex (2,5,8),true,(226387/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,6, true⟩,[505, 532, 35, 14, 135, 62, 60],⟨areaIndex (2,6,8),true,(203743/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(203743/500000)⟩, ⟨areaIndex (2,5,8),true,(226387/500000)⟩, ⟨areaIndex (5,6,8),true,(124221/1000000)⟩,
   ⟨areaIndex (6,7,8),false,(14921/62500)⟩, ⟨areaIndex (2,7,9),true,(101719/1000000)⟩, ⟨areaIndex (1,5,7),false,(289837/500000)⟩,
   ⟨areaIndex (0,5,7),false,(56887/100000)⟩, ⟨areaIndex (0,2,7),true,(21071/100000)⟩, ⟨areaIndex (7,8,9),true,(70687/500000)⟩,
   ⟨areaIndex (3,7,9),true,(223841/1000000)⟩, ⟨areaIndex (3,6,7),false,(430853/1000000)⟩, ⟨areaIndex (3,5,7),false,(22751/40000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[506, 533, 36, 15, 13, 558, 4],⟨areaIndex (2,7,8),true,(119679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[507, 534, 37, 16, 59, 21, 90],⟨areaIndex (5,7,8),true,(241199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,6,7, false⟩,[508, 535, 38, 17, 116, 85, 532],⟨areaIndex (6,7,8),true,(187747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,7), 8,2,9, false⟩,[13, 0, 541, 542, 563, 64, 7],⟨areaIndex (2,8,9),true,(68029/500000)⟩⟩,
   .regular ⟨.polynomial 74,[3, 542],⟨areaIndex (2,3,6),true,(719529/1000000)⟩⟩, .regular ⟨.polynomial 75,[12, 59, 18],⟨areaIndex (0,2,3),true,(601861/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[13, 39, 5],⟨areaIndex (0,2,8),true,(97259/200000)⟩⟩, .regular ⟨.polynomial 1,[81, 586, 31],⟨areaIndex (0,3,5),true,(18743/25000)⟩⟩,
   .regular ⟨.polynomial 77,[590, 26, 547],⟨areaIndex (0,3,6),true,(465991/1000000)⟩⟩, .regular ⟨.polynomial 77,[37, 591, 548],⟨areaIndex (0,6,8),false,(18159/50000)⟩⟩,
   .regular ⟨.polynomial 79,[589, 65, 542],⟨areaIndex (0,5,7),true,(17837/40000)⟩⟩, .regular ⟨.polynomial 145,[590, 29, 13],⟨areaIndex (0,5,8),true,(124303/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(124303/250000)⟩, ⟨areaIndex (0,5,7),true,(17837/40000)⟩, ⟨areaIndex (0,6,8),false,(18159/50000)⟩,
   ⟨areaIndex (0,3,6),true,(465991/1000000)⟩, ⟨areaIndex (0,3,5),true,(18743/25000)⟩, ⟨areaIndex (0,2,8),true,(97259/200000)⟩,
   ⟨areaIndex (0,2,3),true,(601861/1000000)⟩, ⟨areaIndex (2,3,6),true,(719529/1000000)⟩, ⟨areaIndex (2,8,9),true,(68029/500000)⟩,
   ⟨areaIndex (6,7,8),true,(187747/1000000)⟩, ⟨areaIndex (5,7,8),true,(241199/1000000)⟩, ⟨areaIndex (2,7,8),true,(119679/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 146,[110, 583, 25],⟨areaIndex (1,2,3),true,(262117/500000)⟩⟩, .regular ⟨.polynomial 2,[61, 581, 569],⟨areaIndex (1,2,5),true,(10981/20000)⟩⟩,
   .regular ⟨.polynomial 109,[112, 60, 13],⟨areaIndex (1,2,8),true,(228551/500000)⟩⟩, .regular ⟨.polynomial 147,[83, 583, 39],⟨areaIndex (1,3,5),true,(77869/100000)⟩⟩,
   .regular ⟨.polynomial 80,[101, 32, 555],⟨areaIndex (1,3,6),true,(62707/125000)⟩⟩, .regular ⟨.polynomial 82,[585, 64, 549],⟨areaIndex (1,5,7),true,(116423/250000)⟩⟩,
   .regular ⟨.polynomial 82,[23, 586, 550],⟨areaIndex (1,6,7),false,(196837/500000)⟩⟩, .regular ⟨.polynomial 148,[587, 35, 21],⟨areaIndex (1,5,8),true,(513843/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[62, 106, 35],⟨areaIndex (2,3,4),true,(48527/100000)⟩⟩, .regular ⟨.polynomial 111,[63, 22, 58],⟨areaIndex (2,3,5),true,(82233/100000)⟩⟩,
   .regular ⟨.polynomial 112,[431, 22, 561],⟨areaIndex (2,3,8),false,(272267/1000000)⟩⟩, .regular ⟨.polynomial 83,[581, 578, 43],⟨areaIndex (2,4,5),true,(27421/62500)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(27421/62500)⟩, ⟨areaIndex (2,3,8),false,(272267/1000000)⟩, ⟨areaIndex (2,3,5),true,(82233/100000)⟩,
   ⟨areaIndex (2,3,4),true,(48527/100000)⟩, ⟨areaIndex (1,5,8),true,(513843/1000000)⟩, ⟨areaIndex (1,6,7),false,(196837/500000)⟩,
   ⟨areaIndex (1,5,7),true,(116423/250000)⟩, ⟨areaIndex (1,3,6),true,(62707/125000)⟩, ⟨areaIndex (1,3,5),true,(77869/100000)⟩,
   ⟨areaIndex (1,2,8),true,(228551/500000)⟩, ⟨areaIndex (1,2,5),true,(10981/20000)⟩, ⟨areaIndex (1,2,3),true,(262117/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 128,[582, 46, 107],⟨areaIndex (2,4,6),true,(416919/1000000)⟩⟩, .regular ⟨.polynomial 84,[580, 24, 23],⟨areaIndex (2,5,8),true,(226939/500000)⟩⟩,
   .regular ⟨.polynomial 84,[66, 581, 25],⟨areaIndex (5,7,8),false,(17939/62500)⟩⟩, .regular ⟨.polynomial 129,[582, 31, 116],⟨areaIndex (2,5,9),true,(85303/250000)⟩⟩,
   .regular ⟨.polynomial 130,[50, 32, 558],⟨areaIndex (2,6,9),true,(145133/500000)⟩⟩, .regular ⟨.polynomial 85,[44, 567, 64],⟨areaIndex (3,4,7),true,(329497/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[67, 568, 28],⟨areaIndex (3,5,7),true,(243773/500000)⟩⟩, .regular ⟨.polynomial 87,[570, 569, 28],⟨areaIndex (3,6,7),true,(373747/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[571, 68, 113],⟨areaIndex (3,6,9),true,(5181/10000)⟩⟩, .regular ⟨.polynomial 149,[628, 24, 624, 27, 62],⟨areaIndex (0,1,3),true,(43337/250000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 5, 594, 9, 443],⟨areaIndex (2,4,9),true,(46491/200000)⟩⟩, .regular ⟨.polynomial 150,[13, 34, 77, 590, 75],⟨areaIndex (2,3,7),true,(237187/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(237187/1000000)⟩, ⟨areaIndex (2,4,9),true,(46491/200000)⟩, ⟨areaIndex (0,1,3),true,(43337/250000)⟩,
   ⟨areaIndex (3,6,9),true,(5181/10000)⟩, ⟨areaIndex (3,6,7),true,(373747/1000000)⟩, ⟨areaIndex (3,5,7),true,(243773/500000)⟩,
   ⟨areaIndex (3,4,7),true,(329497/1000000)⟩, ⟨areaIndex (2,6,9),true,(145133/500000)⟩, ⟨areaIndex (2,5,9),true,(85303/250000)⟩,
   ⟨areaIndex (5,7,8),false,(17939/62500)⟩, ⟨areaIndex (2,5,8),true,(226939/500000)⟩, ⟨areaIndex (2,4,6),true,(416919/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 132,[591, 32, 8, 35, 76],⟨areaIndex (2,7,9),true,(53521/500000)⟩⟩, .regular ⟨.polynomial 133,[3, 576, 619, 20, 65],⟨areaIndex (1,3,8),true,(114307/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[32, 577, 620, 33, 66],⟨areaIndex (2,3,8),true,(27971/125000)⟩⟩, .regular ⟨.polynomial 9,[31, 578, 621, 63, 67],⟨areaIndex (3,5,8),true,(159583/1000000)⟩⟩,
   .regular ⟨.polynomial 134,[19, 579, 1, 65, 449],⟨areaIndex (3,4,8),true,(7081/62500)⟩⟩, .regular ⟨.polynomial 151,[17, 574, 6, 55, 82],⟨areaIndex (4,5,9),true,(69433/200000)⟩⟩,
   .regular ⟨.polynomial 152,[26, 574, 610, 11, 47],⟨areaIndex (3,5,6),true,(50787/250000)⟩⟩, .regular ⟨.polynomial 153,[612, 575, 611, 63, 48],⟨areaIndex (4,5,6),true,(47493/500000)⟩⟩,
   .regular ⟨.polynomial 154,[635, 1, 35, 612, 70],⟨areaIndex (0,5,6),true,(93863/1000000)⟩⟩, .regular ⟨.polynomial 135,[28, 577, 613, 13, 26],⟨areaIndex (3,5,6),true,(206801/1000000)⟩⟩,
   .regular ⟨.polynomial 136,[0, 576, 13, 578, 56],⟨areaIndex (5,6,9),true,(15647/100000)⟩⟩, .regular ⟨.polynomial 92,[36, 46, 80, 602, 20],⟨areaIndex (0,2,7),true,(236451/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(236451/1000000)⟩, ⟨areaIndex (5,6,9),true,(15647/100000)⟩, ⟨areaIndex (3,5,6),true,(206801/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(93863/1000000)⟩, ⟨areaIndex (4,5,6),true,(47493/500000)⟩, ⟨areaIndex (3,5,6),true,(50787/250000)⟩,
   ⟨areaIndex (4,5,9),true,(69433/200000)⟩, ⟨areaIndex (3,4,8),true,(7081/62500)⟩, ⟨areaIndex (3,5,8),true,(159583/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(27971/125000)⟩, ⟨areaIndex (1,3,8),true,(114307/1000000)⟩, ⟨areaIndex (2,7,9),true,(53521/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 93,[30, 47, 94, 603, 21],⟨areaIndex (1,2,7),true,(236823/1000000)⟩⟩, .regular ⟨.polynomial 155,[13, 581, 604, 17, 60],⟨areaIndex (2,6,7),true,(99893/1000000)⟩⟩,
   .regular ⟨.polynomial 156,[19, 580, 59, 582, 60],⟨areaIndex (5,7,9),true,(153553/1000000)⟩⟩, .regular ⟨.polynomial 118,[44, 590, 633, 51, 28],⟨areaIndex (0,6,8),true,(152647/500000)⟩⟩,
   .regular ⟨.polynomial 118,[45, 591, 634, 52, 42],⟨areaIndex (2,3,8),true,(228871/1000000)⟩⟩, .regular ⟨.polynomial 119,[38, 592, 15, 53, 30],⟨areaIndex (1,6,8),true,(327211/1000000)⟩⟩,
   .regular ⟨.polynomial 157,[1, 587, 50, 13, 95],⟨areaIndex (3,8,9),true,(88597/500000)⟩⟩, .regular ⟨.polynomial 158,[29, 588, 51, 69, 96],⟨areaIndex (5,8,9),true,(291693/1000000)⟩⟩,
   .regular ⟨.polynomial 159,[16, 91, 594, 70, 29],⟨areaIndex (3,4,8),true,(4541/40000)⟩⟩, .regular ⟨.polynomial 94,[625, 111, 589, 23, 39, 48, 582],⟨areaIndex (1,6,7),true,(282389/1000000)⟩⟩,
   .regular ⟨.polynomial 160,[613, 640, 57, 50, 32, 112, 31],⟨areaIndex (0,2,3),true,(302401/500000)⟩⟩, .regular ⟨.polynomial 161,[46, 14, 37, 650, 45, 50, 577],⟨areaIndex (0,2,6),true,(192661/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(192661/500000)⟩, ⟨areaIndex (0,2,3),true,(302401/500000)⟩, ⟨areaIndex (1,6,7),true,(282389/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(4541/40000)⟩, ⟨areaIndex (5,8,9),true,(291693/1000000)⟩, ⟨areaIndex (3,8,9),true,(88597/500000)⟩,
   ⟨areaIndex (1,6,8),true,(327211/1000000)⟩, ⟨areaIndex (2,3,8),true,(228871/1000000)⟩, ⟨areaIndex (0,6,8),true,(152647/500000)⟩,
   ⟨areaIndex (5,7,9),true,(153553/1000000)⟩, ⟨areaIndex (2,6,7),true,(99893/1000000)⟩, ⟨areaIndex (1,2,7),true,(236823/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 162,[29, 651, 42, 51, 631, 15, 578],⟨areaIndex (0,6,7),true,(27377/100000)⟩⟩, .regular ⟨.polynomial 163,[69, 16, 5, 0, 10, 9, 34],⟨areaIndex (0,6,9),true,(243891/500000)⟩⟩,
   .regular ⟨.polynomial 164,[30, 81, 4, 644, 633, 10, 88],⟨areaIndex (0,7,8),true,(157493/1000000)⟩⟩, .regular ⟨.polynomial 165,[51, 623, 7, 4, 641, 10, 494],⟨areaIndex (0,8,9),true,(42061/100000)⟩⟩,
   .regular ⟨.polynomial 21,[20, 624, 17, 43, 22, 59, 495],⟨areaIndex (4,6,9),true,(368863/1000000)⟩⟩, .regular ⟨.polynomial 22,[79, 625, 598, 43, 23, 12, 116],⟨areaIndex (5,8,9),true,(148209/500000)⟩⟩,
   .regular ⟨.polynomial 23,[115, 626, 599, 61, 1, 13, 117],⟨areaIndex (6,8,9),true,(72787/250000)⟩⟩, .regular ⟨.polynomial 166,[599, 627, 597, 45, 20, 31, 476],⟨areaIndex (5,7,9),true,(31637/200000)⟩⟩,
   .regular ⟨.polynomial 167,[66, 628, 2, 32, 0, 15, 499],⟨areaIndex (7,8,9),true,(142163/1000000)⟩⟩, .regular ⟨.polynomial 168,[58, 155, 6, 45, 57, 627, 42],⟨areaIndex (0,2,4),true,(324261/500000)⟩⟩,
   .regular ⟨.polynomial 122,[52, 156, 116, 46, 50, 628, 43],⟨areaIndex (1,2,4),true,(625293/1000000)⟩⟩, .regular ⟨.polynomial 25,[96, 626, 39, 47, 41, 627, 502],⟨areaIndex (4,6,7),true,(58503/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(58503/250000)⟩, ⟨areaIndex (1,2,4),true,(625293/1000000)⟩, ⟨areaIndex (0,2,4),true,(324261/500000)⟩,
   ⟨areaIndex (7,8,9),true,(142163/1000000)⟩, ⟨areaIndex (5,7,9),true,(31637/200000)⟩, ⟨areaIndex (6,8,9),true,(72787/250000)⟩,
   ⟨areaIndex (5,8,9),true,(148209/500000)⟩, ⟨areaIndex (4,6,9),true,(368863/1000000)⟩, ⟨areaIndex (0,8,9),true,(42061/100000)⟩,
   ⟨areaIndex (0,7,8),true,(157493/1000000)⟩, ⟨areaIndex (0,6,9),true,(243891/500000)⟩, ⟨areaIndex (0,6,7),true,(27377/100000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 169,[97, 46, 611, 48, 15, 628, 503],⟨areaIndex (4,6,8),true,(151491/1000000)⟩⟩, .regular ⟨.polynomial 170,[16, 45, 606, 51, 18, 49, 113],⟨areaIndex (3,4,9),true,(386137/1000000)⟩⟩,
   .regular ⟨.polynomial 171,[5, 630, 7, 629, 604, 48, 77],⟨areaIndex (2,5,9),true,(69121/200000)⟩⟩, .regular ⟨.polynomial 172,[66, 74, 614, 27, 657, 25, 65],⟨areaIndex (2,3,7),true,(119843/500000)⟩⟩,
   .regular ⟨.polynomial 123,[608, 72, 606, 50, 29, 75, 115],⟨areaIndex (5,7,9),true,(1611/10000)⟩⟩, .regular ⟨.polynomial 98,[7, 37, 163, 69, 70, 624, 508],⟨areaIndex (0,4,8),true,(73803/250000)⟩⟩,
   .regular ⟨.polynomial 124,[7, 38, 164, 62, 63, 625, 509],⟨areaIndex (1,4,8),true,(293203/1000000)⟩⟩, .regular ⟨.polynomial 99,[55, 47, 634, 104, 637, 33, 488],⟨areaIndex (4,5,7),true,(2599/10000)⟩⟩,
   .regular ⟨.polynomial 27,[613, 75, 76, 105, 45, 619, 584],⟨areaIndex (2,4,8),true,(82369/500000)⟩⟩, .regular ⟨.polynomial 27,[614, 76, 77, 106, 46, 620, 122],⟨areaIndex (3,6,9),true,(110399/200000)⟩⟩,
   .regular ⟨.polynomial 138,[674, 620, 64, 664, 103, 42, 88],⟨areaIndex (1,3,8),true,(120139/1000000)⟩⟩, .regular ⟨.polynomial 173,[651, 621, 615, 0, 65, 622, 64],⟨areaIndex (3,5,8),true,(40091/250000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(40091/250000)⟩, ⟨areaIndex (1,3,8),true,(120139/1000000)⟩, ⟨areaIndex (3,6,9),true,(110399/200000)⟩,
   ⟨areaIndex (2,4,8),true,(82369/500000)⟩, ⟨areaIndex (4,5,7),true,(2599/10000)⟩, ⟨areaIndex (1,4,8),true,(293203/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(73803/250000)⟩, ⟨areaIndex (5,7,9),true,(1611/10000)⟩, ⟨areaIndex (2,3,7),true,(119843/500000)⟩,
   ⟨areaIndex (2,5,9),true,(69121/200000)⟩, ⟨areaIndex (3,4,9),true,(386137/1000000)⟩, ⟨areaIndex (4,6,8),true,(151491/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 174,[18, 59, 80, 40, 9, 11, 124],⟨areaIndex (4,6,9),true,(94487/250000)⟩⟩, .regular ⟨.polynomial 32,[3, 643, 56, 55, 645, 13, 494],⟨areaIndex (4,7,9),true,(109181/500000)⟩⟩,
   .regular ⟨.polynomial 175,[78, 0, 75, 12, 140, 44, 97],⟨areaIndex (0,4,9),true,(691717/1000000)⟩⟩, .regular ⟨.polynomial 176,[78, 620, 626, 0, 669, 2, 77],⟨areaIndex (3,4,9),true,(393237/1000000)⟩⟩,
   .regular ⟨.polynomial 177,[76, 618, 22, 27, 24, 620, 611],⟨areaIndex (6,7,8),true,(189183/1000000)⟩⟩, .regular ⟨.polynomial 41,[68, 621, 636, 39, 65, 57, 520],⟨areaIndex (4,6,7),true,(240789/1000000)⟩⟩,
   .regular ⟨.polynomial 125,[56, 620, 661, 28, 111, 8, 604],⟨areaIndex (0,3,7),true,(6967/40000)⟩⟩, .regular ⟨.polynomial 178,[646, 24, 90, 44, 65, 621, 64],⟨areaIndex (2,6,9),true,(306641/1000000)⟩⟩,
   .regular ⟨.polynomial 179,[687, 6, 21, 669, 685, 55, 619],⟨areaIndex (1,7,9),true,(54571/500000)⟩⟩, .regular ⟨.polynomial 102,[45, 2, 17],⟨areaIndex (0,2,3),true,(81289/125000)⟩⟩,
   .regular ⟨.polynomial 180,[139, 676, 71],⟨areaIndex (0,2,3),false,(208191/250000)⟩⟩, .regular ⟨.polynomial 44,[35, 50, 651],⟨areaIndex (0,2,5),true,(114437/200000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(114437/200000)⟩, ⟨areaIndex (0,2,3),false,(208191/250000)⟩, ⟨areaIndex (0,2,3),true,(81289/125000)⟩,
   ⟨areaIndex (1,7,9),true,(54571/500000)⟩, ⟨areaIndex (2,6,9),true,(306641/1000000)⟩, ⟨areaIndex (0,3,7),true,(6967/40000)⟩,
   ⟨areaIndex (4,6,7),true,(240789/1000000)⟩, ⟨areaIndex (6,7,8),true,(189183/1000000)⟩, ⟨areaIndex (3,4,9),true,(393237/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(691717/1000000)⟩, ⟨areaIndex (4,7,9),true,(109181/500000)⟩, ⟨areaIndex (4,6,9),true,(94487/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 45,[48, 33, 95],⟨areaIndex (0,2,8),true,(513623/1000000)⟩⟩, .regular ⟨.polynomial 141,[679, 19, 40],⟨areaIndex (0,3,4),true,(501737/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[680, 46, 637],⟨areaIndex (0,3,6),true,(245647/500000)⟩⟩, .regular ⟨.polynomial 49,[54, 47, 101],⟨areaIndex (0,5,8),true,(261689/500000)⟩⟩,
   .regular ⟨.polynomial 181,[55, 623, 53],⟨areaIndex (0,6,9),false,(157451/250000)⟩⟩, .regular ⟨.polynomial 52,[18, 22, 44],⟨areaIndex (1,3,4),true,(526867/1000000)⟩⟩,
   .regular ⟨.polynomial 143,[85, 670, 56],⟨areaIndex (1,3,5),true,(801457/1000000)⟩⟩, .regular ⟨.polynomial 55,[671, 45, 635],⟨areaIndex (1,5,7),true,(468389/1000000)⟩⟩,
   .regular ⟨.polynomial 182,[672, 50, 106],⟨areaIndex (1,5,8),true,(34027/62500)⟩⟩, .regular ⟨.polynomial 56,[52, 24, 48],⟨areaIndex (2,3,4),true,(253567/500000)⟩⟩,
   .regular ⟨.polynomial 105,[53, 80, 22],⟨areaIndex (2,3,5),true,(843113/1000000)⟩⟩, .regular ⟨.polynomial 183,[54, 107, 646],⟨areaIndex (2,3,6),true,(729357/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(729357/1000000)⟩, ⟨areaIndex (2,3,5),true,(843113/1000000)⟩, ⟨areaIndex (2,3,4),true,(253567/500000)⟩,
   ⟨areaIndex (1,5,8),true,(34027/62500)⟩, ⟨areaIndex (1,5,7),true,(468389/1000000)⟩, ⟨areaIndex (1,3,5),true,(801457/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(526867/1000000)⟩, ⟨areaIndex (0,6,9),false,(157451/250000)⟩, ⟨areaIndex (0,5,8),true,(261689/500000)⟩,
   ⟨areaIndex (0,3,6),true,(245647/500000)⟩, ⟨areaIndex (0,3,4),true,(501737/1000000)⟩, ⟨areaIndex (0,2,8),true,(513623/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 106,[666, 663, 28],⟨areaIndex (2,4,5),true,(4459/10000)⟩⟩, .regular ⟨.polynomial 58,[667, 59, 19],⟨areaIndex (2,4,6),true,(216841/500000)⟩⟩,
   .regular ⟨.polynomial 59,[665, 73, 33],⟨areaIndex (2,5,9),true,(180571/500000)⟩⟩, .regular ⟨.polynomial 184,[151, 0, 45],⟨areaIndex (2,8,9),true,(157857/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[62, 111, 23],⟨areaIndex (2,6,8),true,(81751/200000)⟩⟩, .regular ⟨.polynomial 126,[56, 651, 148],⟨areaIndex (3,4,7),true,(332739/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[30, 652, 112],⟨areaIndex (3,5,7),true,(494563/1000000)⟩⟩, .regular ⟨.polynomial 64,[654, 653, 26],⟨areaIndex (3,6,7),true,(375183/1000000)⟩⟩,
   .support 67 ⟨areaIndex (0,3,6), areaIndex (3,6,7), areaIndex (0,6,7), (1023/1000)⟩ [17, 126] ⟨areaIndex (0,6,7),true,(284377/1000000)⟩, .support 185 ⟨areaIndex (3,4,7), areaIndex (3,6,7), areaIndex (3,4,6), (1023/1000)⟩ [3, 127] ⟨areaIndex (3,4,6),true,(963/5000)⟩,
   .regular ⟨.polynomial 71,[12],⟨areaIndex (2,4,5),false,(246433/500000)⟩⟩, .regular ⟨.polynomial 71,[10],⟨areaIndex (2,3,4),false,(5541/10000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(5541/10000)⟩, ⟨areaIndex (2,4,5),false,(246433/500000)⟩, ⟨areaIndex (3,4,6),true,(963/5000)⟩,
   ⟨areaIndex (0,6,7),true,(284377/1000000)⟩, ⟨areaIndex (3,6,7),true,(375183/1000000)⟩, ⟨areaIndex (3,5,7),true,(494563/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(332739/1000000)⟩, ⟨areaIndex (2,6,8),true,(81751/200000)⟩, ⟨areaIndex (2,8,9),true,(157857/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(180571/500000)⟩, ⟨areaIndex (2,4,6),true,(216841/500000)⟩, ⟨areaIndex (2,4,5),true,(4459/10000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 6,1,5, false⟩,[645, 74, 75, 21, 712, 638],⟨areaIndex (1,5,6),false,(182949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[646, 75, 76, 22, 142, 692, 17],⟨areaIndex (1,6,7),true,(19051/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[647, 38, 22, 704, 143, 693, 18],⟨areaIndex (1,7,8),true,(33607/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,0,2, true⟩,[151, 662, 71, 705, 28, 152],⟨areaIndex (0,2,8),false,(323867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,6), 8,1,5, false⟩,[152, 663, 72, 706, 716, 642, 3],⟨areaIndex (1,5,8),false,(335023/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,2,3, false⟩,[153, 664, 73, 707, 31, 17],⟨areaIndex (2,3,8),true,(233637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,6), 8,2,5, false⟩,[154, 665, 74, 708, 30, 557, 682],⟨areaIndex (2,5,8),false,(487167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,3,4, false⟩,[155, 666, 75, 709, 29, 9],⟨areaIndex (3,4,8),true,(117581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,6), 8,3,7, true⟩,[156, 667, 76, 710, 37, 12],⟨areaIndex (3,7,8),true,(9303/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,5,8, true⟩,[135, 661, 12, 84, 29, 127],⟨areaIndex (5,6,8),true,(1567/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[29, 660, 707, 13, 30, 0, 64],⟨areaIndex (5,7,8),true,(261371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,2, true⟩,[148, 130, 8, 82, 726, 7],⟨areaIndex (0,2,7),false,(86151/250000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(86151/250000)⟩, ⟨areaIndex (5,7,8),true,(261371/1000000)⟩, ⟨areaIndex (5,6,8),true,(1567/12500)⟩,
   ⟨areaIndex (3,7,8),true,(9303/100000)⟩, ⟨areaIndex (3,4,8),true,(117581/1000000)⟩, ⟨areaIndex (2,5,8),false,(487167/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(233637/1000000)⟩, ⟨areaIndex (1,5,8),false,(335023/500000)⟩, ⟨areaIndex (0,2,8),false,(323867/500000)⟩,
   ⟨areaIndex (1,7,8),true,(33607/250000)⟩, ⟨areaIndex (1,6,7),true,(19051/62500)⟩, ⟨areaIndex (1,5,6),false,(182949/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,1,5, false⟩,[149, 131, 9, 83, 652, 7],⟨areaIndex (1,5,7),false,(35779/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,2, true⟩,[0, 665, 11, 701, 728, 659, 1],⟨areaIndex (0,2,6),false,(282341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,3, true⟩,[1, 666, 12, 702, 100, 659, 43],⟨areaIndex (0,3,6),false,(268857/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,3, true⟩,[2, 667, 13, 703, 653, 706],⟨areaIndex (1,3,6),false,(130669/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,3,4, false⟩,[3, 668, 14, 704, 34, 683, 22],⟨areaIndex (3,4,6),true,(202431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,3,5, false⟩,[4, 669, 15, 705, 34, 22],⟨areaIndex (3,5,6),true,(42109/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[5, 670, 16, 706, 707, 58],⟨areaIndex (4,5,6),true,(97347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,5,8, true⟩,[6, 671, 17, 707, 34, 8],⟨areaIndex (5,6,8),true,(130907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,6), 7,5,8, true⟩,[654, 670, 47, 18, 35, 0, 74],⟨areaIndex (5,7,8),true,(261961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[21, 13, 60, 15, 701, 53],⟨areaIndex (3,8,9),true,(185543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[551, 26, 92, 66, 33, 689, 3],⟨areaIndex (4,5,7),true,(132843/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 8,3,4, false⟩,[552, 682, 30, 17, 37, 6],⟨areaIndex (3,4,8),true,(30559/250000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(30559/250000)⟩, ⟨areaIndex (4,5,7),true,(132843/500000)⟩, ⟨areaIndex (3,8,9),true,(185543/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(261961/1000000)⟩, ⟨areaIndex (5,6,8),true,(130907/1000000)⟩, ⟨areaIndex (4,5,6),true,(97347/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(42109/200000)⟩, ⟨areaIndex (3,4,6),true,(202431/1000000)⟩, ⟨areaIndex (1,3,6),false,(130669/200000)⟩,
   ⟨areaIndex (0,3,6),false,(268857/500000)⟩, ⟨areaIndex (0,2,6),false,(282341/500000)⟩, ⟨areaIndex (1,5,7),false,(35779/62500)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 8,3,5, false⟩,[553, 683, 31, 18, 37, 6],⟨areaIndex (3,5,8),true,(41281/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[26, 2, 700, 703, 39, 38],⟨areaIndex (2,3,7),true,(254781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[27, 3, 701, 704, 577, 693],⟨areaIndex (3,5,7),false,(136791/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,6, true⟩,[28, 4, 702, 705, 556, 10, 9],⟨areaIndex (3,6,7),false,(403203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[21, 7, 147, 703, 52, 51],⟨areaIndex (0,2,7),true,(47723/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[22, 8, 148, 704, 38, 37],⟨areaIndex (2,7,9),true,(59427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[656, 683, 8, 6, 43, 41, 39],⟨areaIndex (2,5,8),true,(120703/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,6, true⟩,[657, 684, 9, 7, 43, 41, 59],⟨areaIndex (2,6,8),true,(216501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[658, 685, 10, 8, 6, 710, 2],⟨areaIndex (2,7,8),true,(129583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,6,7, false⟩,[659, 686, 11, 9, 37, 63, 683],⟨areaIndex (6,7,8),true,(100417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,7), 8,0,6, true⟩,[6, 0, 25, 693, 55, 37],⟨areaIndex (0,6,8),true,(9697/31250)⟩⟩, .regular ⟨.polynomial 75,[6, 64, 9],⟨areaIndex (0,2,3),true,(667571/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(667571/1000000)⟩, ⟨areaIndex (0,6,8),true,(9697/31250)⟩, ⟨areaIndex (6,7,8),true,(100417/500000)⟩,
   ⟨areaIndex (2,7,8),true,(129583/1000000)⟩, ⟨areaIndex (2,6,8),true,(216501/500000)⟩, ⟨areaIndex (2,5,8),true,(120703/250000)⟩,
   ⟨areaIndex (2,7,9),true,(59427/500000)⟩, ⟨areaIndex (0,2,7),true,(47723/200000)⟩, ⟨areaIndex (3,6,7),false,(403203/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(136791/250000)⟩, ⟨areaIndex (2,3,7),true,(254781/1000000)⟩, ⟨areaIndex (3,5,8),true,(41281/250000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 1,[57, 111, 18],⟨areaIndex (0,3,5),true,(397851/500000)⟩⟩, .regular ⟨.polynomial 77,[739, 2, 696],⟨areaIndex (0,3,6),true,(31019/62500)⟩⟩,
   .regular ⟨.polynomial 111,[32, 7, 13],⟨areaIndex (2,3,5),true,(881573/1000000)⟩⟩, .regular ⟨.polynomial 112,[33, 7, 698],⟨areaIndex (2,3,6),true,(759639/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[569, 8, 699],⟨areaIndex (2,3,8),false,(246751/1000000)⟩⟩, .regular ⟨.polynomial 87,[700, 32, 7],⟨areaIndex (3,6,7),true,(24179/62500)⟩⟩,
   .regular ⟨.polynomial 149,[757, 4, 753, 6, 28],⟨areaIndex (0,1,3),true,(191683/1000000)⟩⟩, .regular ⟨.polynomial 150,[4, 10, 37, 718, 36],⟨areaIndex (2,3,7),true,(279093/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[1, 2, 6, 735, 28],⟨areaIndex (0,3,7),true,(184147/1000000)⟩⟩, .regular ⟨.polynomial 186,[8, 1, 0, 6, 18],⟨areaIndex (0,2,3),true,(175639/250000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 705, 748, 6, 5],⟨areaIndex (0,3,6),true,(275549/500000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(275549/500000)⟩, ⟨areaIndex (0,2,3),true,(175639/250000)⟩, ⟨areaIndex (0,3,7),true,(184147/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(279093/1000000)⟩, ⟨areaIndex (0,1,3),true,(191683/1000000)⟩, ⟨areaIndex (3,6,7),true,(24179/62500)⟩,
   ⟨areaIndex (2,3,8),false,(246751/1000000)⟩, ⟨areaIndex (2,3,6),true,(759639/1000000)⟩, ⟨areaIndex (2,3,5),true,(881573/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(31019/62500)⟩, ⟨areaIndex (0,3,5),true,(397851/500000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 32)
    (index := areaIndex (0,3,6)) (low := (275549/500000))
    (high := (268857/500000)) hb56
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhlhpmppStage0
