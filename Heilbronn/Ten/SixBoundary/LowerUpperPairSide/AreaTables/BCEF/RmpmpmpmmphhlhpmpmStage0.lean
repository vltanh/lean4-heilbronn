module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmpmmpHHLHpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhlhpmpmStage0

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
   Bracket.fact (3,6,8) false, Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true,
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
  [⟨areaIndex (3,5,9),false,(806805291/1000000000)⟩, ⟨areaIndex (3,5,6),false,(105986169/200000000)⟩, ⟨areaIndex (3,4,9),false,(99530659713/200000000000)⟩,
   ⟨areaIndex (3,4,7),false,(95125324113/200000000000)⟩, ⟨areaIndex (3,4,6),false,(4365854217/10000000000)⟩, ⟨areaIndex (2,6,9),false,(275769338707/500000000000)⟩,
   ⟨areaIndex (2,4,5),false,(354910490103/500000000000)⟩, ⟨areaIndex (2,3,8),false,(70292596961/200000000000)⟩, ⟨areaIndex (2,3,6),false,(782294777171/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩, ⟨areaIndex (2,3,4),false,(593364843/1000000000)⟩, ⟨areaIndex (1,8,9),false,(41848876429/62500000000)⟩,
   ⟨areaIndex (1,5,9),false,(94503204691/100000000000)⟩, ⟨areaIndex (1,4,9),false,(42994856361/50000000000)⟩, ⟨areaIndex (1,4,5),false,(670539/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,8),false,(214506355529/500000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(173793/250000)⟩, ⟨areaIndex (0,6,9),false,(320207/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(590166183843/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(68918030451/100000000000)⟩, ⟨areaIndex (0,2,4),false,(428140676103/500000000000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,6),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,6),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(279/1000)⟩,
   ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(307076811409/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(16966125639/50000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(182559725889/250000000000)⟩, ⟨areaIndex (1,3,4),true,(354395881/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,9),true,(279/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(291006061/1000000000)⟩,
   ⟨areaIndex (0,2,4),true,(248166903/500000000)⟩, ⟨areaIndex (0,2,3),true,(47923032599/125000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(7005143639/50000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,5,6) true false
      [((-1),[7]), ((-1),[5, 6]), ((1),[5]), ((1),[3, 6])] (105986169/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((1),[]), ((1),[3, 6])] (4365854217/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,6,9) false false
      [((-1),[6, 13]), ((1),[2, 13]), ((1),[7, 12]), ((-1),[2, 7])] (275769338707/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (41848876429/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (173793/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (428140676103/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[7]), ((1),[2, 7]), ((1),[3, 6]), ((-1),[2, 3])] (307076811409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (3,5,6) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,3,4,5,6⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,6⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,5,6,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,5,6,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,2,4,6,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,2,5,6,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,4,6,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨6,2,3,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,2,3,4,6⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,5,6,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 4 1 2 5 6

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 6 1 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 6 3 4 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 2 4 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 5 0 3 4 6

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 7 0 3 5 6

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 4 3 5 6 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 5 1 3 4 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 9 3 5 6 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 3 5 0 1 4 6

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 3 7 0 1 2 4

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 8 1 4 5 6

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 8 2 5 6 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 3 9 2 4 5 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 4 6 0 3 5 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 4 8 0 3 5 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 8 1 3 5 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 8 2 3 5 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 5 9 0 1 3 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 9 2 3 5 6

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 8 9 2 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 8 9 2 3 4 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,3,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,4,5,6)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,5,6,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,5,6,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,2,4,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,2,5,6)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,3,4,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,3,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,4,5,6)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,5,6,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,6,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,7,8,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (2,3,4,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,4,6,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,5,7,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (3,4,6,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (3,4,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (3,5,6,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (3,5,8,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def terms57 : SignedPoly := [((1),[(2,6,9),(0,6,9)]), ((1023/1000),[(2,6,9)]), ((1023/1000),[(0,2,9)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 6) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms58 : SignedPoly := [((1),[(0,3,4),(3,4,7)]), ((-1023/1000),[(0,3,4)]), ((-1023/1000),[(0,4,7)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 0) (c := 1) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms59 : SignedPoly := [((1),[(3,4,7),(3,4,9)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(4,7,9)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms60 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms61 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms62 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((1),[(0,6,8)]), ((1),[(3,6,8)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 0 3 8 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms63 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,6,8)]), ((1),[(3,6,8)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms64 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation65 : Relation := .fan (0,3,4) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (0,3,9) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (0,5,7) 6

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (0,6,9) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (1,2,5) 6

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (1,2,8) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (1,3,4) 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (1,3,9) 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .fan (1,4,5) 6

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (1,5,7) 6

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .fan (1,6,9) 7

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .fan (2,3,4) 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (2,3,6) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (2,4,6) 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (2,5,8) 7

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .fan (2,5,9) 7

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .fan (2,6,8) 7

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .fan (3,4,6) 8

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (3,4,7) 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (3,5,7) 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (3,5,9) 8

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨0,3,4,6,9⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨5,0,1,3,6⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨5,2,3,6,9⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨8,2,3,5,6⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 3 5 2 4 6 8

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 7 9 0 3 4 6

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .affine (0,3,5,8)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (0,7,8,9)

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (1,2,3,7)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .affine (1,2,7,8)

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .affine (2,4,5,7)

def clause99 : Clause := [(relation99.index facts true).getD []]

def terms100 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause100 : Clause := [(terms100.index facts).getD []]

theorem clause100_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause100).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms100 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms100,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation101 : Relation := .fan (2,3,5) 7

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .fan (3,4,9) 8

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨0,1,3,4,6⟩

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .plucker ⟨6,0,1,3,5⟩

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .plucker ⟨6,0,3,4,5⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .plucker ⟨8,0,3,5,6⟩

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .six 0 6 3 4 5 7

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .six 0 6 3 4 5 9

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .six 3 5 4 6 7 8

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .six 4 8 0 3 5 7

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .six 4 8 1 3 5 7

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .affine (0,3,5,6)

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .affine (1,3,5,8)

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .affine (2,3,5,8)

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .affine (2,6,7,9)

def clause118 : Clause := [(relation118.index facts true).getD []]

def terms119 : SignedPoly := [((1),[(0,3,6),(3,6,7)]), ((-1023/1000),[(0,3,6)]), ((-1023/1000),[(0,6,7)])]

def clause119 : Clause := [(terms119.index facts).getD []]

theorem clause119_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause119).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms119 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 6) (b := 0) (c := 1) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms119,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation120 : Relation := .fan (0,3,5) 8

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .fan (1,3,5) 8

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .fan (2,4,5) 7

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .plucker ⟨0,3,5,6,8⟩

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause124 : Clause := [(relation124.index facts false).getD []]

def relation125 : Relation := .six 4 6 1 3 5 7

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .six 4 7 3 5 6 8

def clause126 : Clause := [(relation126.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126]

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
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   clause57_holds S hs,
   clause58_holds S hs,
   clause59_holds S hs,
   clause60_holds S hs,
   clause61_holds S hs,
   clause62_holds S hs,
   clause63_holds S hs,
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   clause100_holds S hs,
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   clause119_holds S hs,
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 35, 34],⟨areaIndex (5,6,8),false,(343931/1000000)⟩⟩, .regular ⟨.polynomial 1,[81, 77, 80, 78, 26],⟨areaIndex (0,3,6),true,(155219/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 50, 58, 53, 8],⟨areaIndex (2,3,7),true,(127481/1000000)⟩⟩, .regular ⟨.polynomial 3,[90, 40, 1, 69, 30],⟨areaIndex (1,3,6),true,(183069/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[91, 40, 83, 69, 21],⟨areaIndex (0,3,7),true,(28359/250000)⟩⟩, .regular ⟨.polynomial 5,[84, 45, 0, 47, 33],⟨areaIndex (3,5,7),true,(148129/500000)⟩⟩,
   .regular ⟨.polynomial 6,[85, 40, 4, 41, 7],⟨areaIndex (0,3,8),true,(149033/1000000)⟩⟩, .regular ⟨.polynomial 7,[73, 41, 3, 42, 8],⟨areaIndex (1,3,8),true,(4007/25000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 46, 62, 50, 18],⟨areaIndex (3,5,9),true,(170447/500000)⟩⟩, .regular ⟨.polynomial 9,[64, 47, 63, 50, 19],⟨areaIndex (3,6,9),true,(47029/250000)⟩⟩,
   .regular ⟨.polynomial 10,[66, 44, 65, 45, 11],⟨areaIndex (2,3,8),true,(175683/1000000)⟩⟩, .regular ⟨.polynomial 11,[50, 1, 49, 45, 15],⟨areaIndex (3,8,9),true,(99503/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(99503/1000000)⟩, ⟨areaIndex (2,3,8),true,(175683/1000000)⟩, ⟨areaIndex (3,6,9),true,(47029/250000)⟩,
   ⟨areaIndex (3,5,9),true,(170447/500000)⟩, ⟨areaIndex (1,3,8),true,(4007/25000)⟩, ⟨areaIndex (0,3,8),true,(149033/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(148129/500000)⟩, ⟨areaIndex (0,3,7),true,(28359/250000)⟩, ⟨areaIndex (1,3,6),true,(183069/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(127481/1000000)⟩, ⟨areaIndex (0,3,6),true,(155219/1000000)⟩, ⟨areaIndex (5,6,8),false,(343931/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[61, 2, 56, 49, 20],⟨areaIndex (5,6,9),true,(60933/500000)⟩⟩, .regular ⟨.polynomial 13,[63, 47, 58, 52, 20],⟨areaIndex (4,6,8),true,(49217/500000)⟩⟩,
   .regular ⟨.polynomial 14,[88, 44, 85, 1, 36],⟨areaIndex (5,7,9),true,(59239/500000)⟩⟩, .regular ⟨.polynomial 15,[85, 92, 64, 101, 77, 96, 40],⟨areaIndex (1,2,6),true,(144257/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[83, 92, 58, 100, 82, 93, 30],⟨areaIndex (0,3,6),true,(163331/1000000)⟩⟩, .regular ⟨.polynomial 17,[56, 89, 49, 0, 5, 94, 19],⟨areaIndex (0,6,8),true,(12657/125000)⟩⟩,
   .regular ⟨.polynomial 18,[71, 83, 66, 85, 69, 84, 38],⟨areaIndex (4,5,7),true,(98989/500000)⟩⟩, .regular ⟨.polynomial 19,[99, 81, 60, 104, 96, 85, 33],⟨areaIndex (0,3,6),true,(11271/62500)⟩⟩,
   .regular ⟨.polynomial 20,[57, 103, 96, 85, 0, 81, 47],⟨areaIndex (1,6,7),true,(96473/1000000)⟩⟩, .regular ⟨.polynomial 21,[58, 71, 55, 74, 56, 73, 31],⟨areaIndex (5,6,8),true,(74507/500000)⟩⟩,
   .regular ⟨.polynomial 22,[89, 70, 62, 92, 87, 75, 31],⟨areaIndex (1,4,7),true,(77573/500000)⟩⟩, .regular ⟨.polynomial 23,[1, 77, 57, 70, 58, 67, 24],⟨areaIndex (2,8,9),true,(124077/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(124077/1000000)⟩, ⟨areaIndex (1,4,7),true,(77573/500000)⟩, ⟨areaIndex (5,6,8),true,(74507/500000)⟩,
   ⟨areaIndex (1,6,7),true,(96473/1000000)⟩, ⟨areaIndex (0,3,6),true,(11271/62500)⟩, ⟨areaIndex (4,5,7),true,(98989/500000)⟩,
   ⟨areaIndex (0,6,8),true,(12657/125000)⟩, ⟨areaIndex (0,3,6),true,(163331/1000000)⟩, ⟨areaIndex (1,2,6),true,(144257/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(59239/500000)⟩, ⟨areaIndex (4,6,8),true,(49217/500000)⟩, ⟨areaIndex (5,6,9),true,(60933/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[110, 61, 101, 90, 108, 66, 51],⟨areaIndex (1,4,6),true,(131399/1000000)⟩⟩, .regular ⟨.polynomial 25,[113, 65, 106, 90, 111, 22, 44],⟨areaIndex (0,3,7),true,(115953/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[89, 60, 88, 65, 1, 61, 42],⟨areaIndex (4,5,6),true,(122201/1000000)⟩⟩, .regular ⟨.polynomial 27,[76, 15, 71, 62, 74, 61, 34],⟨areaIndex (5,6,9),true,(8699/50000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 82, 76, 66, 79, 19, 34],⟨areaIndex (3,7,9),true,(26789/250000)⟩⟩, .regular ⟨.polynomial 29,[23, 106, 104, 70, 3, 2, 56],⟨areaIndex (4,6,7),true,(27169/200000)⟩⟩,
   .regular ⟨.polynomial 30,[109, 62, 104, 69, 108, 63, 30],⟨areaIndex (0,4,8),true,(96077/500000)⟩⟩, .regular ⟨.polynomial 31,[97, 63, 91, 70, 95, 64, 31],⟨areaIndex (1,4,8),true,(196331/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[88, 64, 79, 71, 86, 65, 32],⟨areaIndex (2,4,8),true,(122877/1000000)⟩⟩, .regular ⟨.polynomial 33,[120, 18, 98, 107, 116, 24, 45],⟨areaIndex (0,3,7),true,(7707/62500)⟩⟩,
   .regular ⟨.polynomial 34,[90, 64, 71, 77, 83, 5, 42],⟨areaIndex (5,7,9),true,(12841/100000)⟩⟩, .regular ⟨.polynomial 35,[77, 11, 88, 23, 91, 67, 45],⟨areaIndex (5,8,9),true,(97041/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(97041/500000)⟩, ⟨areaIndex (5,7,9),true,(12841/100000)⟩, ⟨areaIndex (0,3,7),true,(7707/62500)⟩,
   ⟨areaIndex (2,4,8),true,(122877/1000000)⟩, ⟨areaIndex (1,4,8),true,(196331/1000000)⟩, ⟨areaIndex (0,4,8),true,(96077/500000)⟩,
   ⟨areaIndex (4,6,7),true,(27169/200000)⟩, ⟨areaIndex (3,7,9),true,(26789/250000)⟩, ⟨areaIndex (5,6,9),true,(8699/50000)⟩,
   ⟨areaIndex (4,5,6),true,(122201/1000000)⟩, ⟨areaIndex (0,3,7),true,(115953/1000000)⟩, ⟨areaIndex (1,4,6),true,(131399/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[76, 12, 87, 24, 33, 68, 46],⟨areaIndex (7,8,9),true,(23479/250000)⟩⟩, .regular ⟨.polynomial 37,[30, 6, 76],⟨areaIndex (0,3,4),true,(434187/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 109, 9],⟨areaIndex (0,3,9),true,(80867/250000)⟩⟩, .regular ⟨.polynomial 39,[116, 115, 12],⟨areaIndex (0,4,5),true,(308201/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[116, 22, 18],⟨areaIndex (0,5,8),true,(34327/100000)⟩⟩, .regular ⟨.polynomial 41,[117, 64, 13],⟨areaIndex (0,6,9),false,(613157/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[111, 19, 93],⟨areaIndex (1,2,4),true,(170573/500000)⟩⟩, .regular ⟨.polynomial 43,[27, 105, 92],⟨areaIndex (1,2,5),true,(330257/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[36, 12, 83],⟨areaIndex (1,3,4),true,(449611/1000000)⟩⟩, .regular ⟨.polynomial 45,[110, 103, 16],⟨areaIndex (1,3,9),true,(73289/250000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 108, 19],⟨areaIndex (1,4,5),true,(1733/5000)⟩⟩, .regular ⟨.polynomial 47,[109, 26, 78],⟨areaIndex (1,5,7),true,(282473/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(282473/1000000)⟩, ⟨areaIndex (1,4,5),true,(1733/5000)⟩, ⟨areaIndex (1,3,9),true,(73289/250000)⟩,
   ⟨areaIndex (1,3,4),true,(449611/1000000)⟩, ⟨areaIndex (1,2,5),true,(330257/1000000)⟩, ⟨areaIndex (1,2,4),true,(170573/500000)⟩,
   ⟨areaIndex (0,6,9),false,(613157/1000000)⟩, ⟨areaIndex (0,5,8),true,(34327/100000)⟩, ⟨areaIndex (0,4,5),true,(308201/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(80867/250000)⟩, ⟨areaIndex (0,3,4),true,(434187/1000000)⟩, ⟨areaIndex (7,8,9),true,(23479/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[27, 106, 78],⟨areaIndex (1,6,9),true,(282473/1000000)⟩⟩, .regular ⟨.polynomial 49,[108, 107, 12],⟨areaIndex (1,8,9),true,(69979/250000)⟩⟩,
   .regular ⟨.polynomial 50,[39, 17, 89],⟨areaIndex (2,3,4),true,(9789/25000)⟩⟩, .regular ⟨.polynomial 51,[102, 97, 21],⟨areaIndex (2,4,6),true,(64369/200000)⟩⟩,
   .regular ⟨.polynomial 52,[100, 95, 17],⟨areaIndex (2,5,9),true,(31441/100000)⟩⟩, .regular ⟨.polynomial 53,[92, 87, 39],⟨areaIndex (3,4,6),true,(142217/500000)⟩⟩,
   .regular ⟨.polynomial 54,[93, 42, 86],⟨areaIndex (3,4,9),true,(285503/1000000)⟩⟩, .regular ⟨.polynomial 55,[90, 89, 33],⟨areaIndex (3,5,6),true,(167507/500000)⟩⟩,
   .regular ⟨.polynomial 56,[91, 44, 20],⟨areaIndex (3,5,9),true,(77317/200000)⟩⟩, .support 57 ⟨areaIndex (2,6,9), areaIndex (0,6,9), areaIndex (0,2,9), (1023/1000)⟩ [101, 15] ⟨areaIndex (0,2,9),true,(4471/40000)⟩,
   .support 58 ⟨areaIndex (0,3,4), areaIndex (3,4,7), areaIndex (0,4,7), (1023/1000)⟩ [20, 61] ⟨areaIndex (0,4,7),true,(232319/1000000)⟩, .support 59 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [99, 61] ⟨areaIndex (4,7,9),true,(35819/250000)⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(35819/250000)⟩, ⟨areaIndex (0,4,7),true,(232319/1000000)⟩, ⟨areaIndex (0,2,9),true,(4471/40000)⟩,
   ⟨areaIndex (3,5,9),true,(77317/200000)⟩, ⟨areaIndex (3,5,6),true,(167507/500000)⟩, ⟨areaIndex (3,4,9),true,(285503/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(142217/500000)⟩, ⟨areaIndex (2,5,9),true,(31441/100000)⟩, ⟨areaIndex (2,4,6),true,(64369/200000)⟩,
   ⟨areaIndex (2,3,4),true,(9789/25000)⟩, ⟨areaIndex (1,8,9),true,(69979/250000)⟩, ⟨areaIndex (1,6,9),true,(282473/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 60,[102],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 60,[117],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 61,[11],⟨areaIndex (2,4,5),false,(15211/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[91, 102, 32, 56, 24, 8],⟨areaIndex (3,8,9),true,(26347/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,0,9, true⟩,[91, 8, 140, 44, 90, 87],⟨areaIndex (0,6,9),false,(535297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,4,5, false⟩,[92, 9, 141, 45, 25, 107],⟨areaIndex (4,5,6),true,(6357/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[93, 101, 25, 59, 149, 131, 18],⟨areaIndex (1,7,8),true,(125083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[94, 102, 26, 60, 9, 121, 14],⟨areaIndex (2,8,9),true,(5299/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[93, 2, 144, 145, 156, 25, 24],⟨areaIndex (1,2,6),true,(169491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,3, false⟩,[94, 3, 145, 146, 156, 24, 135],⟨areaIndex (1,3,6),true,(303203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[95, 4, 146, 147, 153, 47, 22],⟨areaIndex (1,6,7),true,(2653/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,2,3, false⟩,[96, 5, 147, 148, 153, 20, 127],⟨areaIndex (2,3,6),true,(21681/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(21681/50000)⟩, ⟨areaIndex (1,6,7),true,(2653/20000)⟩, ⟨areaIndex (1,3,6),true,(303203/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(169491/1000000)⟩, ⟨areaIndex (2,8,9),true,(5299/40000)⟩, ⟨areaIndex (1,7,8),true,(125083/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(6357/50000)⟩, ⟨areaIndex (0,6,9),false,(535297/1000000)⟩, ⟨areaIndex (3,8,9),true,(26347/250000)⟩,
   ⟨areaIndex (2,4,5),false,(15211/25000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,3,9, true⟩,[97, 6, 148, 149, 33, 17, 15],⟨areaIndex (3,6,9),true,(30961/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[97, 13, 144, 14, 161, 30, 141],⟨areaIndex (1,2,7),true,(5961/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,4,8, true⟩,[97, 46, 146, 150, 43, 107, 106],⟨areaIndex (4,6,8),true,(563/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,3,4, false⟩,[10, 105, 146, 148, 37, 21, 20],⟨areaIndex (3,4,7),true,(310637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,3,5, false⟩,[11, 106, 147, 149, 155, 20, 19],⟨areaIndex (3,5,7),true,(203171/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,8, true⟩,[12, 107, 148, 150, 46, 2, 109],⟨areaIndex (4,7,8),true,(113631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[13, 108, 149, 151, 152, 50],⟨areaIndex (5,7,9),true,(75399/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[99, 76, 144, 5, 54, 27, 25],⟨areaIndex (4,6,7),true,(183209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[99, 131, 57, 6, 30, 12, 112],⟨areaIndex (7,8,9),true,(123297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[99, 120, 49, 73, 165, 61, 158],⟨areaIndex (0,6,8),true,(29201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 6,0,3, true⟩,[99, 26, 144, 12, 169, 109],⟨areaIndex (0,3,6),false,(220873/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 6,0,5, true⟩,[100, 27, 145, 13, 168, 162],⟨areaIndex (0,5,6),true,(12081/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(12081/125000)⟩, ⟨areaIndex (0,3,6),false,(220873/500000)⟩, ⟨areaIndex (0,6,8),true,(29201/250000)⟩,
   ⟨areaIndex (7,8,9),true,(123297/1000000)⟩, ⟨areaIndex (4,6,7),true,(183209/1000000)⟩, ⟨areaIndex (5,7,9),true,(75399/500000)⟩,
   ⟨areaIndex (4,7,8),true,(113631/1000000)⟩, ⟨areaIndex (3,5,7),true,(203171/500000)⟩, ⟨areaIndex (3,4,7),true,(310637/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(563/5000)⟩, ⟨areaIndex (1,2,7),true,(5961/50000)⟩, ⟨areaIndex (3,6,9),true,(30961/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 6,1,9, true⟩,[101, 28, 146, 14, 99, 96],⟨areaIndex (1,6,9),false,(602647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 6,2,3, true⟩,[102, 29, 147, 15, 105, 24],⟨areaIndex (2,3,6),false,(374873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[100, 20, 148, 61, 151, 10, 9],⟨areaIndex (3,6,7),true,(184587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 7,3,5, false⟩,[2, 117, 145, 16, 153, 31, 30],⟨areaIndex (3,5,7),true,(101839/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,6, true⟩,[99, 7, 146, 21, 172, 6, 160],⟨areaIndex (0,6,7),true,(32763/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[3, 2, 135, 86, 177, 176, 173],⟨areaIndex (0,1,7),true,(51353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[27, 71, 138, 141, 39, 146],⟨areaIndex (2,3,7),true,(165927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[28, 72, 139, 142, 101, 29],⟨areaIndex (3,4,7),false,(229373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[29, 73, 140, 143, 146, 37, 35],⟨areaIndex (3,7,9),true,(83649/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,6), 7,3,8, false⟩,[98, 123, 136, 139, 82, 127, 29],⟨areaIndex (3,7,8),true,(10903/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,0,4, false⟩,[98, 19, 128, 133, 122, 171],⟨areaIndex (0,4,8),false,(93939/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,3,9, true⟩,[99, 20, 129, 134, 40, 22],⟨areaIndex (3,8,9),true,(126769/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(126769/1000000)⟩, ⟨areaIndex (0,4,8),false,(93939/250000)⟩, ⟨areaIndex (3,7,8),true,(10903/100000)⟩,
   ⟨areaIndex (3,7,9),true,(83649/500000)⟩, ⟨areaIndex (3,4,7),false,(229373/500000)⟩, ⟨areaIndex (2,3,7),true,(165927/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(51353/500000)⟩, ⟨areaIndex (0,6,7),true,(32763/250000)⟩, ⟨areaIndex (3,5,7),true,(101839/250000)⟩,
   ⟨areaIndex (3,6,7),true,(184587/1000000)⟩, ⟨areaIndex (2,3,6),false,(374873/500000)⟩, ⟨areaIndex (1,6,9),false,(602647/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, true⟩,[4, 18, 2, 135, 114, 161],⟨areaIndex (1,3,8),false,(377021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[99, 129, 1, 136, 176, 57, 171],⟨areaIndex (0,5,8),true,(226197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,6, true⟩,[100, 130, 2, 137, 78, 175, 170],⟨areaIndex (0,6,8),true,(1801/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,6, true⟩,[101, 131, 3, 138, 29, 74, 50],⟨areaIndex (1,6,8),true,(191737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[102, 132, 4, 139, 9, 151, 143],⟨areaIndex (2,7,8),true,(26657/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[103, 133, 5, 140, 45, 35, 73],⟨areaIndex (5,6,8),true,(8737/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[104, 134, 6, 141, 14, 83, 23],⟨areaIndex (5,7,8),true,(210761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,6,7, false⟩,[105, 135, 7, 142, 16, 23, 133],⟨areaIndex (6,7,8),true,(66547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,3, false⟩,[105, 2, 138, 139, 183, 84],⟨areaIndex (0,3,8),true,(153441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,7, false⟩,[106, 3, 139, 140, 71, 180, 16],⟨areaIndex (0,7,8),true,(18999/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, false⟩,[107, 4, 140, 141, 172, 36],⟨areaIndex (1,3,8),true,(181363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,4, false⟩,[108, 5, 141, 142, 125, 60, 82],⟨areaIndex (1,4,8),false,(5994/15625)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(5994/15625)⟩, ⟨areaIndex (1,3,8),true,(181363/1000000)⟩, ⟨areaIndex (0,7,8),true,(18999/125000)⟩,
   ⟨areaIndex (0,3,8),true,(153441/1000000)⟩, ⟨areaIndex (6,7,8),true,(66547/500000)⟩, ⟨areaIndex (5,7,8),true,(210761/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(8737/50000)⟩, ⟨areaIndex (2,7,8),true,(26657/250000)⟩, ⟨areaIndex (1,6,8),true,(191737/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(1801/12500)⟩, ⟨areaIndex (0,5,8),true,(226197/500000)⟩, ⟨areaIndex (1,3,8),false,(377021/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[109, 6, 142, 143, 173, 60, 37],⟨areaIndex (1,7,8),true,(133209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,9, false⟩,[110, 7, 143, 144, 63, 169, 60],⟨areaIndex (1,8,9),true,(44777/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,3, false⟩,[111, 8, 144, 145, 166, 38],⟨areaIndex (2,3,8),true,(197891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,5, false⟩,[112, 9, 145, 146, 50, 160],⟨areaIndex (2,5,8),false,(143083/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[113, 10, 146, 147, 166, 59, 156],⟨areaIndex (2,8,9),true,(82249/500000)⟩⟩, .regular ⟨.polynomial 62,[14, 147],⟨areaIndex (0,3,5),true,(74393/100000)⟩⟩,
   .regular ⟨.polynomial 63,[14, 148],⟨areaIndex (1,3,5),true,(791587/1000000)⟩⟩, .regular ⟨.polynomial 64,[14, 21],⟨areaIndex (2,3,5),true,(180627/250000)⟩⟩,
   .regular ⟨.polynomial 65,[11, 85, 155],⟨areaIndex (0,3,4),true,(87719/200000)⟩⟩, .regular ⟨.polynomial 66,[83, 188, 24],⟨areaIndex (0,3,9),true,(38361/100000)⟩⟩,
   .regular ⟨.polynomial 67,[34, 29, 149],⟨areaIndex (0,5,7),true,(3207/10000)⟩⟩, .regular ⟨.polynomial 68,[30, 190, 149],⟨areaIndex (0,6,9),true,(79263/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(79263/250000)⟩, ⟨areaIndex (0,5,7),true,(3207/10000)⟩, ⟨areaIndex (0,3,9),true,(38361/100000)⟩,
   ⟨areaIndex (0,3,4),true,(87719/200000)⟩, ⟨areaIndex (2,3,5),true,(180627/250000)⟩, ⟨areaIndex (1,3,5),true,(791587/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(74393/100000)⟩, ⟨areaIndex (2,8,9),true,(82249/500000)⟩, ⟨areaIndex (2,5,8),false,(143083/250000)⟩,
   ⟨areaIndex (2,3,8),true,(197891/1000000)⟩, ⟨areaIndex (1,8,9),true,(44777/125000)⟩, ⟨areaIndex (1,7,8),true,(133209/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 69,[51, 182, 169],⟨areaIndex (1,2,5),true,(355491/1000000)⟩⟩, .regular ⟨.polynomial 70,[47, 12, 20],⟨areaIndex (1,2,8),true,(359057/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[15, 90, 161],⟨areaIndex (1,3,4),true,(235347/500000)⟩⟩, .regular ⟨.polynomial 72,[188, 181, 30],⟨areaIndex (1,3,9),true,(176649/500000)⟩⟩,
   .regular ⟨.polynomial 73,[99, 186, 58],⟨areaIndex (1,4,5),true,(351539/1000000)⟩⟩, .regular ⟨.polynomial 74,[187, 54, 156],⟨areaIndex (1,5,7),true,(6373/20000)⟩⟩,
   .regular ⟨.polynomial 75,[55, 184, 156],⟨areaIndex (1,6,9),true,(6373/20000)⟩⟩, .regular ⟨.polynomial 76,[16, 94, 166],⟨areaIndex (2,3,4),true,(51721/125000)⟩⟩,
   .regular ⟨.polynomial 77,[37, 174, 41],⟨areaIndex (2,3,6),true,(221757/500000)⟩⟩, .regular ⟨.polynomial 78,[180, 175, 49],⟨areaIndex (2,4,6),true,(369209/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[178, 29, 27],⟨areaIndex (2,5,8),true,(410389/1000000)⟩⟩, .regular ⟨.polynomial 79,[19, 179, 30],⟨areaIndex (5,7,8),false,(11647/31250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(11647/31250)⟩, ⟨areaIndex (2,5,8),true,(410389/1000000)⟩, ⟨areaIndex (2,4,6),true,(369209/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(221757/500000)⟩, ⟨areaIndex (2,3,4),true,(51721/125000)⟩, ⟨areaIndex (1,6,9),true,(6373/20000)⟩,
   ⟨areaIndex (1,5,7),true,(6373/20000)⟩, ⟨areaIndex (1,4,5),true,(351539/1000000)⟩, ⟨areaIndex (1,3,9),true,(176649/500000)⟩,
   ⟨areaIndex (1,3,4),true,(235347/500000)⟩, ⟨areaIndex (1,2,8),true,(359057/1000000)⟩, ⟨areaIndex (1,2,5),true,(355491/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 80,[180, 175, 53],⟨areaIndex (2,5,9),true,(168399/500000)⟩⟩, .regular ⟨.polynomial 81,[179, 32, 29],⟨areaIndex (2,6,8),true,(166361/500000)⟩⟩,
   .regular ⟨.polynomial 82,[173, 168, 59],⟨areaIndex (3,4,6),true,(1493/5000)⟩⟩, .regular ⟨.polynomial 83,[174, 41, 57],⟨areaIndex (3,4,7),true,(315661/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[171, 170, 34],⟨areaIndex (3,5,6),true,(18037/50000)⟩⟩, .regular ⟨.polynomial 84,[172, 43, 34],⟨areaIndex (3,5,7),true,(412791/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[173, 42, 102],⟨areaIndex (3,5,9),true,(413851/1000000)⟩⟩, .regular ⟨.polynomial 86,[22, 19, 21, 216, 163],⟨areaIndex (0,3,6),true,(198529/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[19, 39, 18, 188, 28],⟨areaIndex (1,2,7),true,(124573/1000000)⟩⟩, .regular ⟨.polynomial 2,[13, 189, 25, 192, 78],⟨areaIndex (2,3,7),true,(173679/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[28, 176, 2, 177, 143],⟨areaIndex (0,3,8),true,(41349/250000)⟩⟩, .regular ⟨.polynomial 7,[28, 177, 73, 178, 144],⟨areaIndex (1,3,8),true,(192129/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(192129/1000000)⟩, ⟨areaIndex (0,3,8),true,(41349/250000)⟩, ⟨areaIndex (2,3,7),true,(173679/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(124573/1000000)⟩, ⟨areaIndex (0,3,6),true,(198529/1000000)⟩, ⟨areaIndex (3,5,9),true,(413851/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(412791/1000000)⟩, ⟨areaIndex (3,5,6),true,(18037/50000)⟩, ⟨areaIndex (3,4,7),true,(315661/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(1493/5000)⟩, ⟨areaIndex (2,6,8),true,(166361/500000)⟩, ⟨areaIndex (2,5,9),true,(168399/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 10,[28, 178, 15, 179, 145],⟨areaIndex (2,3,8),true,(20463/100000)⟩⟩, .regular ⟨.polynomial 88,[230, 8, 31, 207, 162],⟨areaIndex (0,5,6),true,(51877/500000)⟩⟩,
   .regular ⟨.polynomial 89,[195, 7, 13, 9, 85],⟨areaIndex (5,6,9),true,(44097/250000)⟩⟩, .regular ⟨.polynomial 90,[28, 46, 41, 195, 15],⟨areaIndex (0,2,7),true,(32419/250000)⟩⟩,
   .regular ⟨.polynomial 91,[4, 180, 38, 187, 40],⟨areaIndex (3,8,9),true,(6671/50000)⟩⟩, .regular ⟨.polynomial 92,[18, 183, 15, 184, 156],⟨areaIndex (5,6,8),true,(196633/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[224, 180, 221, 3, 85],⟨areaIndex (5,7,9),true,(151217/1000000)⟩⟩, .regular ⟨.polynomial 18,[204, 216, 199, 28, 202, 36, 171],⟨areaIndex (4,5,7),true,(27723/125000)⟩⟩,
   .regular ⟨.polynomial 19,[35, 214, 17, 237, 229, 37, 166],⟨areaIndex (0,3,6),true,(212033/1000000)⟩⟩, .regular ⟨.polynomial 22,[30, 201, 17, 32, 218, 206, 92],⟨areaIndex (1,4,7),true,(42451/200000)⟩⟩,
   .regular ⟨.polynomial 24,[240, 17, 231, 39, 238, 196, 181],⟨areaIndex (1,4,6),true,(150893/1000000)⟩⟩, .regular ⟨.polynomial 93,[25, 190, 21, 197, 122, 18, 94],⟨areaIndex (4,6,8),true,(30211/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(30211/250000)⟩, ⟨areaIndex (1,4,6),true,(150893/1000000)⟩, ⟨areaIndex (1,4,7),true,(42451/200000)⟩,
   ⟨areaIndex (0,3,6),true,(212033/1000000)⟩, ⟨areaIndex (4,5,7),true,(27723/125000)⟩, ⟨areaIndex (5,7,9),true,(151217/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(196633/1000000)⟩, ⟨areaIndex (3,8,9),true,(6671/50000)⟩, ⟨areaIndex (0,2,7),true,(32419/250000)⟩,
   ⟨areaIndex (5,6,9),true,(44097/250000)⟩, ⟨areaIndex (0,5,6),true,(51877/500000)⟩, ⟨areaIndex (2,3,8),true,(20463/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[31, 190, 218, 195, 1, 191, 59],⟨areaIndex (4,5,6),true,(47/320)⟩⟩, .regular ⟨.polynomial 27,[206, 8, 201, 192, 24, 191, 164],⟨areaIndex (5,6,9),true,(198249/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[44, 190, 232, 197, 40, 191, 63],⟨areaIndex (3,5,9),true,(450833/1000000)⟩⟩, .regular ⟨.polynomial 30,[45, 191, 233, 198, 41, 192, 159],⟨areaIndex (0,4,8),true,(209967/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[45, 192, 220, 199, 36, 193, 160],⟨areaIndex (1,4,8),true,(211967/1000000)⟩⟩, .regular ⟨.polynomial 32,[45, 193, 28, 200, 215, 194, 161],⟨areaIndex (2,4,8),true,(5313/40000)⟩⟩,
   .regular ⟨.polynomial 33,[249, 11, 227, 236, 72, 3, 174],⟨areaIndex (0,3,7),true,(28939/200000)⟩⟩, .regular ⟨.polynomial 94,[46, 193, 28, 234, 240, 70, 80],⟨areaIndex (4,7,9),true,(190421/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[48, 194, 27, 207, 213, 71, 78],⟨areaIndex (5,7,9),true,(1939/12500)⟩⟩, .regular ⟨.polynomial 35,[207, 52, 218, 16, 49, 197, 175],⟨areaIndex (5,8,9),true,(45467/200000)⟩⟩,
   .regular ⟨.polynomial 36,[30, 53, 217, 17, 24, 198, 176],⟨areaIndex (7,8,9),true,(135643/1000000)⟩⟩, .regular ⟨.polynomial 37,[24, 7, 206],⟨areaIndex (0,3,4),true,(468363/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(468363/1000000)⟩, ⟨areaIndex (7,8,9),true,(135643/1000000)⟩, ⟨areaIndex (5,8,9),true,(45467/200000)⟩,
   ⟨areaIndex (5,7,9),true,(1939/12500)⟩, ⟨areaIndex (4,7,9),true,(190421/1000000)⟩, ⟨areaIndex (0,3,7),true,(28939/200000)⟩,
   ⟨areaIndex (2,4,8),true,(5313/40000)⟩, ⟨areaIndex (1,4,8),true,(211967/1000000)⟩, ⟨areaIndex (0,4,8),true,(209967/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(450833/1000000)⟩, ⟨areaIndex (5,6,9),true,(198249/1000000)⟩, ⟨areaIndex (4,5,6),true,(47/320)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 95,[195, 25, 203],⟨areaIndex (0,5,8),false,(621741/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 240, 76],⟨areaIndex (0,3,9),true,(404993/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[247, 24, 13],⟨areaIndex (0,4,5),true,(343629/1000000)⟩⟩, .regular ⟨.polynomial 96,[65, 242, 4],⟨areaIndex (0,8,9),true,(76127/200000)⟩⟩,
   .regular ⟨.polynomial 97,[31, 237, 30],⟨areaIndex (1,2,3),true,(97813/250000)⟩⟩, .regular ⟨.polynomial 98,[32, 64, 72],⟨areaIndex (1,2,8),true,(36441/100000)⟩⟩,
   .regular ⟨.polynomial 44,[30, 13, 213],⟨areaIndex (1,3,4),true,(62137/125000)⟩⟩, .regular ⟨.polynomial 46,[20, 237, 18],⟨areaIndex (1,4,5),true,(24423/62500)⟩⟩,
   .regular ⟨.polynomial 50,[31, 14, 215],⟨areaIndex (2,3,4),true,(86091/200000)⟩⟩, .regular ⟨.polynomial 99,[228, 225, 25],⟨areaIndex (2,4,5),true,(50973/125000)⟩⟩,
   .regular ⟨.polynomial 52,[226, 221, 13],⟨areaIndex (2,5,9),true,(1066/3125)⟩⟩, .regular ⟨.polynomial 53,[218, 213, 23],⟨areaIndex (3,4,6),true,(76711/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(76711/250000)⟩, ⟨areaIndex (2,5,9),true,(1066/3125)⟩, ⟨areaIndex (2,4,5),true,(50973/125000)⟩,
   ⟨areaIndex (2,3,4),true,(86091/200000)⟩, ⟨areaIndex (1,4,5),true,(24423/62500)⟩, ⟨areaIndex (1,3,4),true,(62137/125000)⟩,
   ⟨areaIndex (1,2,8),true,(36441/100000)⟩, ⟨areaIndex (1,2,3),true,(97813/250000)⟩, ⟨areaIndex (0,8,9),true,(76127/200000)⟩,
   ⟨areaIndex (0,4,5),true,(343629/1000000)⟩, ⟨areaIndex (0,3,9),true,(404993/1000000)⟩, ⟨areaIndex (0,5,8),false,(621741/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 54,[219, 31, 212],⟨areaIndex (3,4,9),true,(15971/50000)⟩⟩, .regular ⟨.polynomial 55,[216, 215, 31],⟨areaIndex (3,5,6),true,(382633/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[217, 33, 16],⟨areaIndex (3,5,9),true,(90751/200000)⟩⟩, .support 58 ⟨areaIndex (0,3,4), areaIndex (3,4,7), areaIndex (0,4,7), (1023/1000)⟩ [15, 91] ⟨areaIndex (0,4,7),true,(129167/500000)⟩,
   .regular ⟨.polynomial 100,[11],⟨areaIndex (1,2,5),true,(97813/250000)⟩⟩, .regular ⟨.polynomial 60,[69],⟨areaIndex (3,4,5),false,(69373/250000)⟩⟩,
   .regular ⟨.polynomial 61,[9],⟨areaIndex (2,4,5),false,(113909/200000)⟩⟩, .regular ⟨.polynomial 61,[9],⟨areaIndex (2,3,4),false,(74027/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[217, 239, 4, 40, 16, 75, 220],⟨areaIndex (7,8,9),true,(14581/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,0,9, true⟩,[216, 7, 43, 36, 215, 212],⟨areaIndex (0,6,9),false,(486541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,4,5, false⟩,[217, 8, 44, 37, 19, 232],⟨areaIndex (4,5,6),true,(160353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[218, 226, 93, 48, 101, 256, 65],⟨areaIndex (1,7,8),true,(136429/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(136429/1000000)⟩, ⟨areaIndex (4,5,6),true,(160353/1000000)⟩, ⟨areaIndex (0,6,9),false,(486541/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(14581/100000)⟩, ⟨areaIndex (2,3,4),false,(74027/125000)⟩, ⟨areaIndex (2,4,5),false,(113909/200000)⟩,
   ⟨areaIndex (3,4,5),false,(69373/250000)⟩, ⟨areaIndex (1,2,5),true,(97813/250000)⟩, ⟨areaIndex (0,4,7),true,(129167/500000)⟩,
   ⟨areaIndex (3,5,9),true,(90751/200000)⟩, ⟨areaIndex (3,5,6),true,(382633/1000000)⟩, ⟨areaIndex (3,4,9),true,(15971/50000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,3, false⟩,[217, 1, 46, 269, 279, 17, 77],⟨areaIndex (1,3,6),true,(32629/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,3,7, true⟩,[218, 2, 47, 270, 30, 57, 55],⟨areaIndex (3,6,7),true,(108499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,3,9, true⟩,[219, 3, 48, 271, 24, 13, 11],⟨areaIndex (3,6,9),true,(363839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[26, 45, 96, 49, 283, 10, 21],⟨areaIndex (1,2,6),true,(207407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[27, 46, 97, 50, 106, 70, 4],⟨areaIndex (1,6,7),true,(1267/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,8, true⟩,[7, 227, 268, 108, 37, 41, 229],⟨areaIndex (4,7,8),true,(120679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[8, 228, 269, 109, 100, 48, 32],⟨areaIndex (5,7,8),true,(25379/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[9, 229, 270, 110, 273, 41],⟨areaIndex (5,7,9),true,(170549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[221, 11, 271, 94, 288, 26, 268],⟨areaIndex (1,2,7),true,(129309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[221, 59, 266, 0, 46, 71, 21],⟨areaIndex (4,6,7),true,(104603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 6,0,3, true⟩,[219, 20, 264, 9, 289, 229],⟨areaIndex (0,3,6),false,(195591/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 6,0,5, true⟩,[220, 21, 265, 10, 288, 89],⟨areaIndex (0,5,6),true,(10581/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(10581/100000)⟩, ⟨areaIndex (0,3,6),false,(195591/500000)⟩, ⟨areaIndex (4,6,7),true,(104603/500000)⟩,
   ⟨areaIndex (1,2,7),true,(129309/1000000)⟩, ⟨areaIndex (5,7,9),true,(170549/1000000)⟩, ⟨areaIndex (5,7,8),true,(25379/100000)⟩,
   ⟨areaIndex (4,7,8),true,(120679/1000000)⟩, ⟨areaIndex (1,6,7),true,(1267/8000)⟩, ⟨areaIndex (1,2,6),true,(207407/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(363839/1000000)⟩, ⟨areaIndex (3,6,7),true,(108499/500000)⟩, ⟨areaIndex (1,3,6),true,(32629/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 6,1,3, true⟩,[221, 22, 266, 11, 221],⟨areaIndex (1,3,6),false,(257269/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 6,1,9, true⟩,[222, 23, 267, 12, 220, 217],⟨areaIndex (1,6,9),false,(278599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 6,2,3, true⟩,[223, 24, 268, 13, 226, 145],⟨areaIndex (2,3,6),false,(369751/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,7,8, false⟩,[221, 16, 269, 52, 15, 9, 8],⟨areaIndex (6,7,8),true,(154399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[221, 44, 266, 54, 292, 285, 88],⟨areaIndex (0,6,7),true,(9269/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 7,3,4, false⟩,[3, 239, 267, 12, 34, 29, 28],⟨areaIndex (3,4,7),true,(85543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,6), 7,3,5, false⟩,[4, 240, 268, 13, 95, 28, 27],⟨areaIndex (3,5,7),true,(94221/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 7,3,8, false⟩,[5, 241, 269, 14, 67, 245, 62],⟨areaIndex (3,7,8),true,(60517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,6, false⟩,[24, 251, 50, 67, 82, 32],⟨areaIndex (4,6,8),true,(317/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[6, 19, 259, 71, 301, 300, 297],⟨areaIndex (0,1,7),true,(2571/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[27, 62, 262, 265, 37, 98],⟨areaIndex (2,3,7),true,(37653/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[28, 63, 263, 266, 27, 29],⟨areaIndex (3,4,7),false,(111031/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(111031/250000)⟩, ⟨areaIndex (2,3,7),true,(37653/200000)⟩, ⟨areaIndex (0,1,7),true,(2571/25000)⟩,
   ⟨areaIndex (4,6,8),true,(317/2500)⟩, ⟨areaIndex (3,7,8),true,(60517/500000)⟩, ⟨areaIndex (3,5,7),true,(94221/200000)⟩,
   ⟨areaIndex (3,4,7),true,(85543/250000)⟩, ⟨areaIndex (0,6,7),true,(9269/62500)⟩, ⟨areaIndex (6,7,8),true,(154399/1000000)⟩,
   ⟨areaIndex (2,3,6),false,(369751/500000)⟩, ⟨areaIndex (1,6,9),false,(278599/500000)⟩, ⟨areaIndex (1,3,6),false,(257269/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[29, 64, 264, 267, 155, 258],⟨areaIndex (3,5,7),false,(59561/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,6, true⟩,[30, 65, 265, 268, 10, 37, 35],⟨areaIndex (3,6,7),false,(77083/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[31, 66, 266, 269, 272, 37, 35],⟨areaIndex (3,7,9),true,(94439/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[32, 67, 267, 270, 32],⟨areaIndex (4,5,7),false,(76709/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,3,9, true⟩,[224, 7, 254, 259, 39, 25],⟨areaIndex (3,8,9),true,(29109/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,6, false⟩,[5, 23, 9, 260, 41, 19],⟨areaIndex (4,6,8),true,(7949/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[224, 254, 1, 261, 108, 51, 296],⟨areaIndex (0,5,8),true,(60489/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,6, true⟩,[225, 255, 2, 262, 70, 300, 103],⟨areaIndex (0,6,8),true,(78557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[226, 256, 3, 263, 109, 48, 284],⟨areaIndex (1,5,8),true,(522339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,6, true⟩,[227, 257, 4, 264, 32, 70, 98],⟨areaIndex (1,6,8),true,(10751/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[228, 258, 5, 265, 11, 277, 269],⟨areaIndex (2,7,8),true,(55401/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[229, 259, 6, 266, 45, 36, 69],⟨areaIndex (5,6,8),true,(208973/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(208973/1000000)⟩, ⟨areaIndex (2,7,8),true,(55401/500000)⟩, ⟨areaIndex (1,6,8),true,(10751/50000)⟩,
   ⟨areaIndex (1,5,8),true,(522339/1000000)⟩, ⟨areaIndex (0,6,8),true,(78557/500000)⟩, ⟨areaIndex (0,5,8),true,(60489/125000)⟩,
   ⟨areaIndex (4,6,8),true,(7949/62500)⟩, ⟨areaIndex (3,8,9),true,(29109/200000)⟩, ⟨areaIndex (4,5,7),false,(76709/200000)⟩,
   ⟨areaIndex (3,7,9),true,(94439/500000)⟩, ⟨areaIndex (3,6,7),false,(77083/200000)⟩, ⟨areaIndex (3,5,7),false,(59561/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,0,3, false⟩,[229, 0, 262, 263, 114, 75],⟨areaIndex (0,3,8),true,(83883/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, false⟩,[230, 1, 263, 264, 114, 36],⟨areaIndex (1,3,8),true,(196181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,4, false⟩,[231, 2, 264, 265, 248, 54, 75],⟨areaIndex (1,4,8),false,(372443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[232, 3, 265, 266, 296, 105, 34],⟨areaIndex (1,7,8),true,(144073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,9, false⟩,[233, 4, 266, 267, 108, 292, 105],⟨areaIndex (1,8,9),true,(49773/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[234, 5, 267, 268, 287, 54, 277],⟨areaIndex (2,8,9),true,(33837/200000)⟩⟩,
   .regular ⟨.polynomial 62,[10, 268],⟨areaIndex (0,3,5),true,(189241/250000)⟩⟩, .regular ⟨.polynomial 63,[9, 269],⟨areaIndex (1,3,5),true,(81487/100000)⟩⟩,
   .regular ⟨.polynomial 65,[7, 76, 275],⟨areaIndex (0,3,4),true,(470733/1000000)⟩⟩, .regular ⟨.polynomial 66,[74, 308, 18],⟨areaIndex (0,3,9),true,(426573/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[34, 29, 269],⟨areaIndex (0,5,7),true,(173557/500000)⟩⟩, .regular ⟨.polynomial 68,[30, 310, 269],⟨areaIndex (0,6,9),true,(10447/31250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(10447/31250)⟩, ⟨areaIndex (0,5,7),true,(173557/500000)⟩, ⟨areaIndex (0,3,9),true,(426573/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(470733/1000000)⟩, ⟨areaIndex (1,3,5),true,(81487/100000)⟩, ⟨areaIndex (0,3,5),true,(189241/250000)⟩,
   ⟨areaIndex (2,8,9),true,(33837/200000)⟩, ⟨areaIndex (1,8,9),true,(49773/125000)⟩, ⟨areaIndex (1,7,8),true,(144073/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(372443/1000000)⟩, ⟨areaIndex (1,3,8),true,(196181/1000000)⟩, ⟨areaIndex (0,3,8),true,(83883/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 69,[44, 302, 289],⟨areaIndex (1,2,5),true,(393407/1000000)⟩⟩, .regular ⟨.polynomial 71,[11, 80, 280],⟨areaIndex (1,3,4),true,(125287/250000)⟩⟩,
   .regular ⟨.polynomial 74,[304, 45, 273],⟨areaIndex (1,5,7),true,(551/1600)⟩⟩, .regular ⟨.polynomial 101,[28, 291, 32],⟨areaIndex (2,3,5),true,(75237/100000)⟩⟩,
   .regular ⟨.polynomial 78,[295, 290, 42],⟨areaIndex (2,4,6),true,(197603/500000)⟩⟩, .regular ⟨.polynomial 79,[293, 18, 46],⟨areaIndex (2,5,8),true,(57199/125000)⟩⟩,
   .regular ⟨.polynomial 79,[134, 294, 19],⟨areaIndex (5,7,8),false,(36853/100000)⟩⟩, .regular ⟨.polynomial 80,[295, 290, 47],⟨areaIndex (2,5,9),true,(356549/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[294, 21, 40],⟨areaIndex (2,6,8),true,(358201/1000000)⟩⟩, .regular ⟨.polynomial 82,[288, 283, 27],⟨areaIndex (3,4,6),true,(9787/31250)⟩⟩,
   .regular ⟨.polynomial 102,[289, 29, 282],⟨areaIndex (3,4,9),true,(66309/200000)⟩⟩, .regular ⟨.polynomial 0,[286, 285, 23],⟨areaIndex (3,5,6),true,(394973/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(394973/1000000)⟩, ⟨areaIndex (3,4,9),true,(66309/200000)⟩, ⟨areaIndex (3,4,6),true,(9787/31250)⟩,
   ⟨areaIndex (2,6,8),true,(358201/1000000)⟩, ⟨areaIndex (2,5,9),true,(356549/1000000)⟩, ⟨areaIndex (5,7,8),false,(36853/100000)⟩,
   ⟨areaIndex (2,5,8),true,(57199/125000)⟩, ⟨areaIndex (2,4,6),true,(197603/500000)⟩, ⟨areaIndex (2,3,5),true,(75237/100000)⟩,
   ⟨areaIndex (1,5,7),true,(551/1600)⟩, ⟨areaIndex (1,3,4),true,(125287/250000)⟩, ⟨areaIndex (1,2,5),true,(393407/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 85,[287, 31, 86],⟨areaIndex (3,5,9),true,(11647/25000)⟩⟩, .regular ⟨.polynomial 103,[340, 330, 337, 16, 50],⟨areaIndex (0,1,4),true,(76313/500000)⟩⟩,
   .regular ⟨.polynomial 86,[17, 14, 16, 331, 278],⟨areaIndex (0,3,6),true,(223873/1000000)⟩⟩, .regular ⟨.polynomial 104,[303, 21, 7, 28, 143],⟨areaIndex (2,7,9),true,(48259/500000)⟩⟩,
   .regular ⟨.polynomial 4,[343, 45, 21, 321, 273],⟨areaIndex (0,3,7),true,(76287/500000)⟩⟩, .regular ⟨.polynomial 7,[21, 291, 64, 292, 258],⟨areaIndex (1,3,8),true,(200267/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[307, 5, 10, 6, 197],⟨areaIndex (5,6,9),true,(50759/250000)⟩⟩, .regular ⟨.polynomial 105,[343, 7, 4, 321, 54],⟨areaIndex (0,5,6),true,(111853/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[337, 8, 0, 10, 57],⟨areaIndex (4,5,6),true,(183451/1000000)⟩⟩, .regular ⟨.polynomial 107,[18, 34, 29, 309, 14],⟨areaIndex (1,2,7),true,(17487/125000)⟩⟩,
   .regular ⟨.polynomial 108,[313, 51, 310, 52, 42],⟨areaIndex (2,3,7),true,(197199/1000000)⟩⟩, .regular ⟨.polynomial 109,[40, 297, 39, 298, 262],⟨areaIndex (0,3,8),true,(34667/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(34667/200000)⟩, ⟨areaIndex (2,3,7),true,(197199/1000000)⟩, ⟨areaIndex (1,2,7),true,(17487/125000)⟩,
   ⟨areaIndex (4,5,6),true,(183451/1000000)⟩, ⟨areaIndex (0,5,6),true,(111853/1000000)⟩, ⟨areaIndex (5,6,9),true,(50759/250000)⟩,
   ⟨areaIndex (1,3,8),true,(200267/1000000)⟩, ⟨areaIndex (0,3,7),true,(76287/500000)⟩, ⟨areaIndex (2,7,9),true,(48259/500000)⟩,
   ⟨areaIndex (0,3,6),true,(223873/1000000)⟩, ⟨areaIndex (0,1,4),true,(76313/500000)⟩, ⟨areaIndex (3,5,9),true,(11647/25000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 91,[6, 296, 31, 303, 33],⟨areaIndex (3,8,9),true,(74717/500000)⟩⟩, .regular ⟨.polynomial 92,[19, 299, 16, 300, 264],⟨areaIndex (2,3,8),true,(13787/62500)⟩⟩,
   .regular ⟨.polynomial 92,[20, 300, 17, 301, 273],⟨areaIndex (5,6,8),true,(43173/200000)⟩⟩, .regular ⟨.polynomial 14,[341, 297, 338, 8, 77],⟨areaIndex (5,7,9),true,(21433/125000)⟩⟩,
   .regular ⟨.polynomial 110,[310, 59, 57, 345, 58, 8, 65],⟨areaIndex (4,5,7),true,(122549/500000)⟩⟩, .regular ⟨.polynomial 110,[311, 60, 58, 346, 59, 9, 49],⟨areaIndex (0,3,6),true,(124989/500000)⟩⟩,
   .regular ⟨.polynomial 111,[312, 30, 17, 347, 19, 10, 67],⟨areaIndex (4,5,9),true,(285037/1000000)⟩⟩, .regular ⟨.polynomial 22,[29, 319, 61, 30, 336, 93, 210],⟨areaIndex (1,4,7),true,(241613/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 20, 349, 36, 356, 314, 299],⟨areaIndex (1,4,6),true,(164423/1000000)⟩⟩, .regular ⟨.polynomial 112,[71, 308, 65, 315, 75, 21, 56],⟨areaIndex (4,6,8),true,(136801/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[323, 9, 318, 309, 26, 308, 281],⟨areaIndex (5,6,9),true,(6491/31250)⟩⟩, .regular ⟨.polynomial 113,[40, 77, 36, 314, 18, 308, 58],⟨areaIndex (0,4,8),true,(115697/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(115697/500000)⟩, ⟨areaIndex (5,6,9),true,(6491/31250)⟩, ⟨areaIndex (4,6,8),true,(136801/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(164423/1000000)⟩, ⟨areaIndex (1,4,7),true,(241613/1000000)⟩, ⟨areaIndex (4,5,9),true,(285037/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(124989/500000)⟩, ⟨areaIndex (4,5,7),true,(122549/500000)⟩, ⟨areaIndex (5,7,9),true,(21433/125000)⟩,
   ⟨areaIndex (5,6,8),true,(43173/200000)⟩, ⟨areaIndex (2,3,8),true,(13787/62500)⟩, ⟨areaIndex (3,8,9),true,(74717/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 114,[40, 78, 33, 315, 341, 309, 59],⟨areaIndex (1,4,8),true,(58349/250000)⟩⟩, .regular ⟨.polynomial 32,[33, 309, 29, 316, 331, 310, 277],⟨areaIndex (2,4,8),true,(8659/62500)⟩⟩,
   .regular ⟨.polynomial 94,[41, 308, 28, 349, 355, 59, 75],⟨areaIndex (4,7,9),true,(231273/1000000)⟩⟩, .regular ⟨.polynomial 35,[321, 45, 101, 14, 35, 311, 91],⟨areaIndex (5,8,9),true,(123807/500000)⟩⟩,
   .regular ⟨.polynomial 115,[307, 10, 20],⟨areaIndex (3,5,6),false,(259153/500000)⟩⟩, .regular ⟨.polynomial 95,[308, 17, 316],⟨areaIndex (0,5,8),false,(306901/500000)⟩⟩,
   .regular ⟨.polynomial 38,[25, 353, 63],⟨areaIndex (0,3,9),true,(108613/250000)⟩⟩, .regular ⟨.polynomial 39,[360, 23, 22],⟨areaIndex (0,4,5),true,(24269/62500)⟩⟩,
   .regular ⟨.polynomial 40,[24, 60, 17],⟨areaIndex (0,5,8),true,(15151/31250)⟩⟩, .regular ⟨.polynomial 44,[27, 8, 324],⟨areaIndex (1,3,4),true,(526663/1000000)⟩⟩,
   .regular ⟨.polynomial 116,[28, 61, 321],⟨areaIndex (1,3,5),true,(407803/500000)⟩⟩, .regular ⟨.polynomial 46,[14, 349, 26],⟨areaIndex (1,4,5),true,(220437/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(220437/500000)⟩, ⟨areaIndex (1,3,5),true,(407803/500000)⟩, ⟨areaIndex (1,3,4),true,(526663/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(15151/31250)⟩, ⟨areaIndex (0,4,5),true,(24269/62500)⟩, ⟨areaIndex (0,3,9),true,(108613/250000)⟩,
   ⟨areaIndex (0,5,8),false,(306901/500000)⟩, ⟨areaIndex (3,5,6),false,(259153/500000)⟩, ⟨areaIndex (5,8,9),true,(123807/500000)⟩,
   ⟨areaIndex (4,7,9),true,(231273/1000000)⟩, ⟨areaIndex (2,4,8),true,(8659/62500)⟩, ⟨areaIndex (1,4,8),true,(58349/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 50,[22, 10, 327],⟨areaIndex (2,3,4),true,(56517/125000)⟩⟩, .regular ⟨.polynomial 117,[23, 43, 324],⟨areaIndex (2,3,5),true,(48199/62500)⟩⟩,
   .regular ⟨.polynomial 99,[341, 338, 21],⟨areaIndex (2,4,5),true,(215549/500000)⟩⟩, .regular ⟨.polynomial 52,[339, 35, 23],⟨areaIndex (2,5,9),true,(180491/500000)⟩⟩,
   .regular ⟨.polynomial 118,[338, 36, 322],⟨areaIndex (2,6,9),true,(141259/500000)⟩⟩, .regular ⟨.polynomial 53,[332, 327, 19],⟨areaIndex (3,4,6),true,(322801/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[333, 29, 326],⟨areaIndex (3,4,9),true,(167717/500000)⟩⟩, .regular ⟨.polynomial 55,[330, 329, 28],⟨areaIndex (3,5,6),true,(80373/200000)⟩⟩,
   .regular ⟨.polynomial 56,[331, 31, 16],⟨areaIndex (3,5,9),true,(7657/15625)⟩⟩, .support 119 ⟨areaIndex (0,3,6), areaIndex (3,6,7), areaIndex (0,6,7), (1023/1000)⟩ [27, 79] ⟨areaIndex (0,6,7),true,(77899/500000)⟩,
   .regular ⟨.polynomial 60,[8],⟨areaIndex (3,4,5),false,(14301/62500)⟩⟩, .regular ⟨.polynomial 61,[10],⟨areaIndex (2,4,5),false,(68483/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(68483/125000)⟩, ⟨areaIndex (3,4,5),false,(14301/62500)⟩, ⟨areaIndex (0,6,7),true,(77899/500000)⟩,
   ⟨areaIndex (3,5,9),true,(7657/15625)⟩, ⟨areaIndex (3,5,6),true,(80373/200000)⟩, ⟨areaIndex (3,4,9),true,(167717/500000)⟩,
   ⟨areaIndex (3,4,6),true,(322801/1000000)⟩, ⟨areaIndex (2,6,9),true,(141259/500000)⟩, ⟨areaIndex (2,5,9),true,(180491/500000)⟩,
   ⟨areaIndex (2,4,5),true,(215549/500000)⟩, ⟨areaIndex (2,3,5),true,(48199/62500)⟩, ⟨areaIndex (2,3,4),true,(56517/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 61,[9],⟨areaIndex (2,3,4),false,(284451/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,0,3, true⟩,[328, 5, 41, 31, 328],⟨areaIndex (0,3,6),false,(366419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,0,5, false⟩,[329, 6, 42, 32, 329],⟨areaIndex (0,5,6),false,(114147/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,0,9, true⟩,[330, 7, 43, 33, 329, 326],⟨areaIndex (0,6,9),false,(233227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,4,5, false⟩,[331, 8, 44, 34, 20, 346],⟨areaIndex (4,5,6),true,(47279/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,3,7, true⟩,[330, 0, 45, 382, 48, 95, 94],⟨areaIndex (3,6,7),true,(238703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,3,9, true⟩,[331, 1, 46, 383, 23, 11, 9],⟨areaIndex (3,6,9),true,(48941/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,3, false⟩,[25, 40, 83, 47, 394, 20, 49],⟨areaIndex (1,3,6),true,(341473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[26, 41, 84, 48, 94, 65, 76],⟨areaIndex (1,6,7),true,(172179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,3,5, false⟩,[5, 339, 380, 11, 74, 13, 12],⟨areaIndex (3,5,7),true,(125529/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,8, true⟩,[6, 340, 381, 12, 34, 36, 342],⟨areaIndex (4,7,8),true,(5173/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[7, 341, 382, 13, 26, 44, 31],⟨areaIndex (5,7,8),true,(56019/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(56019/200000)⟩, ⟨areaIndex (4,7,8),true,(5173/40000)⟩, ⟨areaIndex (3,5,7),true,(125529/250000)⟩,
   ⟨areaIndex (1,6,7),true,(172179/1000000)⟩, ⟨areaIndex (1,3,6),true,(341473/1000000)⟩, ⟨areaIndex (3,6,9),true,(48941/125000)⟩,
   ⟨areaIndex (3,6,7),true,(238703/1000000)⟩, ⟨areaIndex (4,5,6),true,(47279/250000)⟩, ⟨areaIndex (0,6,9),false,(233227/500000)⟩,
   ⟨areaIndex (0,5,6),false,(114147/500000)⟩, ⟨areaIndex (0,3,6),false,(366419/1000000)⟩, ⟨areaIndex (2,3,4),false,(284451/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[332, 49, 377, 50, 39, 67, 18],⟨areaIndex (4,6,7),true,(113637/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 6,1,3, true⟩,[330, 17, 375, 5, 330],⟨areaIndex (1,3,6),false,(247653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 6,1,9, true⟩,[331, 18, 376, 6, 329, 326],⟨areaIndex (1,6,9),false,(538843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 6,2,3, true⟩,[332, 19, 377, 7, 335, 254],⟨areaIndex (2,3,6),false,(147073/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[329, 37, 374, 44, 400, 393, 76],⟨areaIndex (0,6,7),true,(160801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 7,3,4, false⟩,[2, 347, 375, 8, 31, 23, 22],⟨areaIndex (3,4,7),true,(181011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,6), 7,3,8, false⟩,[3, 348, 376, 9, 60, 352, 53],⟨areaIndex (3,7,8),true,(64773/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 7,4,5, false⟩,[4, 349, 377, 10, 31, 14, 48],⟨areaIndex (4,5,7),true,(263217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,6, false⟩,[19, 359, 42, 54, 75, 26],⟨areaIndex (4,6,8),true,(8951/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[21, 1, 369, 372, 32, 31],⟨areaIndex (2,3,7),true,(103829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[22, 2, 370, 373, 21, 23],⟨areaIndex (3,4,7),false,(207301/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[23, 3, 371, 374, 262, 365],⟨areaIndex (3,5,7),false,(583287/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(583287/1000000)⟩, ⟨areaIndex (3,4,7),false,(207301/500000)⟩, ⟨areaIndex (2,3,7),true,(103829/500000)⟩,
   ⟨areaIndex (4,6,8),true,(8951/62500)⟩, ⟨areaIndex (4,5,7),true,(263217/1000000)⟩, ⟨areaIndex (3,7,8),true,(64773/500000)⟩,
   ⟨areaIndex (3,4,7),true,(181011/500000)⟩, ⟨areaIndex (0,6,7),true,(160801/1000000)⟩, ⟨areaIndex (2,3,6),false,(147073/200000)⟩,
   ⟨areaIndex (1,6,9),false,(538843/1000000)⟩, ⟨areaIndex (1,3,6),false,(247653/500000)⟩, ⟨areaIndex (4,6,7),true,(113637/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,6, true⟩,[24, 4, 372, 375, 8, 30, 28],⟨areaIndex (3,6,7),false,(362697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[25, 5, 373, 376, 25],⟨areaIndex (4,5,7),false,(45233/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,3,9, true⟩,[330, 5, 360, 365, 31, 19],⟨areaIndex (3,8,9),true,(30971/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,6, false⟩,[4, 16, 8, 366, 33, 14],⟨areaIndex (4,6,8),true,(15167/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[330, 360, 1, 367, 93, 44, 402],⟨areaIndex (0,5,8),true,(20573/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,6, true⟩,[331, 361, 2, 368, 59, 406, 89],⟨areaIndex (0,6,8),true,(167429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[332, 362, 3, 369, 43, 42, 390],⟨areaIndex (1,5,8),true,(279103/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[333, 363, 4, 370, 35, 26, 56],⟨areaIndex (5,6,8),true,(232349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,3, false⟩,[51, 0, 366, 367, 97, 62],⟨areaIndex (0,3,8),true,(45169/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,5, false⟩,[52, 1, 367, 368, 360, 30],⟨areaIndex (0,5,8),false,(605253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, false⟩,[53, 2, 368, 369, 47, 26],⟨areaIndex (1,3,8),true,(41523/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[54, 3, 369, 370, 34, 44, 90],⟨areaIndex (2,4,8),false,(216481/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(216481/1000000)⟩, ⟨areaIndex (1,3,8),true,(41523/200000)⟩, ⟨areaIndex (0,5,8),false,(605253/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(45169/250000)⟩, ⟨areaIndex (5,6,8),true,(232349/1000000)⟩, ⟨areaIndex (1,5,8),true,(279103/500000)⟩,
   ⟨areaIndex (0,6,8),true,(167429/1000000)⟩, ⟨areaIndex (0,5,8),true,(20573/40000)⟩, ⟨areaIndex (4,6,8),true,(15167/100000)⟩,
   ⟨areaIndex (3,8,9),true,(30971/200000)⟩, ⟨areaIndex (4,5,7),false,(45233/125000)⟩, ⟨areaIndex (3,6,7),false,(362697/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[55, 4, 370, 371, 390, 44, 43],⟨areaIndex (2,8,9),true,(175089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,7, true⟩,[56, 5, 371, 372, 27, 31],⟨areaIndex (3,7,8),true,(5317/40000)⟩⟩,
   .regular ⟨.polynomial 65,[5, 62, 377],⟨areaIndex (0,3,4),true,(50507/100000)⟩⟩, .regular ⟨.polynomial 120,[6, 10, 374],⟨areaIndex (0,3,5),true,(788001/1000000)⟩⟩,
   .regular ⟨.polynomial 121,[5, 9, 375],⟨areaIndex (1,3,5),true,(858821/1000000)⟩⟩, .regular ⟨.polynomial 74,[403, 32, 372],⟨areaIndex (1,5,7),true,(358179/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[20, 390, 32],⟨areaIndex (2,3,5),true,(401387/500000)⟩⟩, .regular ⟨.polynomial 77,[21, 389, 37],⟨areaIndex (2,3,6),true,(539361/1000000)⟩⟩,
   .regular ⟨.polynomial 122,[395, 392, 24],⟨areaIndex (2,4,5),true,(449217/1000000)⟩⟩, .regular ⟨.polynomial 82,[384, 379, 17],⟨areaIndex (3,4,6),true,(33767/100000)⟩⟩,
   .regular ⟨.polynomial 0,[381, 380, 14],⟨areaIndex (3,5,6),true,(418349/1000000)⟩⟩, .regular ⟨.polynomial 84,[382, 9, 35],⟨areaIndex (3,5,7),true,(25301/50000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(25301/50000)⟩, ⟨areaIndex (3,5,6),true,(418349/1000000)⟩, ⟨areaIndex (3,4,6),true,(33767/100000)⟩,
   ⟨areaIndex (2,4,5),true,(449217/1000000)⟩, ⟨areaIndex (2,3,6),true,(539361/1000000)⟩, ⟨areaIndex (2,3,5),true,(401387/500000)⟩,
   ⟨areaIndex (1,5,7),true,(358179/1000000)⟩, ⟨areaIndex (1,3,5),true,(858821/1000000)⟩, ⟨areaIndex (0,3,5),true,(788001/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(50507/100000)⟩, ⟨areaIndex (3,7,8),true,(5317/40000)⟩, ⟨areaIndex (2,8,9),true,(175089/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 103,[435, 425, 432, 9, 46],⟨areaIndex (0,1,4),true,(34331/200000)⟩⟩, .regular ⟨.polynomial 123,[9, 19, 16, 89, 15],⟨areaIndex (0,3,6),true,(251371/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 384, 6, 385, 69],⟨areaIndex (2,3,8),true,(12041/50000)⟩⟩, .regular ⟨.polynomial 105,[435, 4, 1, 413, 37],⟨areaIndex (0,5,6),true,(31437/250000)⟩⟩,
   .regular ⟨.polynomial 106,[429, 5, 0, 6, 50],⟨areaIndex (4,5,6),true,(111031/500000)⟩⟩, .regular ⟨.polynomial 124,[2, 385, 16, 392, 17],⟨areaIndex (3,8,9),true,(89337/500000)⟩⟩,
   .regular ⟨.polynomial 110,[396, 37, 6, 431, 36, 2, 52],⟨areaIndex (4,5,7),true,(293483/1000000)⟩⟩, .regular ⟨.polynomial 110,[397, 38, 7, 432, 37, 3, 29],⟨areaIndex (0,3,6),true,(297177/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 9, 433, 15, 440, 398, 383],⟨areaIndex (1,4,6),true,(91083/500000)⟩⟩, .regular ⟨.polynomial 125,[9, 0, 15, 11, 422, 4, 374],⟨areaIndex (4,6,7),true,(118049/500000)⟩⟩,
   .regular ⟨.polynomial 126,[11, 47, 392, 3, 393, 0, 35],⟨areaIndex (5,6,8),true,(62321/250000)⟩⟩, .regular ⟨.polynomial 35,[401, 22, 14, 5, 16, 391, 58],⟨areaIndex (5,8,9),true,(150469/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(150469/500000)⟩, ⟨areaIndex (5,6,8),true,(62321/250000)⟩, ⟨areaIndex (4,6,7),true,(118049/500000)⟩,
   ⟨areaIndex (1,4,6),true,(91083/500000)⟩, ⟨areaIndex (0,3,6),true,(297177/1000000)⟩, ⟨areaIndex (4,5,7),true,(293483/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(89337/500000)⟩, ⟨areaIndex (4,5,6),true,(111031/500000)⟩, ⟨areaIndex (0,5,6),true,(31437/250000)⟩,
   ⟨areaIndex (2,3,8),true,(12041/50000)⟩, ⟨areaIndex (0,3,6),true,(251371/1000000)⟩, ⟨areaIndex (0,1,4),true,(34331/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 115,[4, 8, 13],⟨areaIndex (0,3,5),true,(420637/500000)⟩⟩, .regular ⟨.polynomial 55,[396, 395, 2],⟨areaIndex (3,5,6),true,(108821/250000)⟩⟩,
   .regular ⟨.polynomial 56,[397, 8, 2],⟨areaIndex (3,5,9),true,(143153/250000)⟩⟩, .support 119 ⟨areaIndex (0,3,6), areaIndex (3,6,7), areaIndex (0,6,7), (1023/1000)⟩ [7, 38] ⟨areaIndex (0,6,7),true,(38363/200000)⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,0,9, true⟩,[391, 2, 12, 8, 390, 387],⟨areaIndex (0,6,9),false,(215783/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,3,5, false⟩,[0, 395, 436, 1, 4, 3, 2],⟨areaIndex (3,5,7),true,(583809/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(583809/1000000)⟩, ⟨areaIndex (0,6,9),false,(215783/500000)⟩, ⟨areaIndex (0,6,7),true,(38363/200000)⟩,
   ⟨areaIndex (3,5,9),true,(143153/250000)⟩, ⟨areaIndex (3,5,6),true,(108821/250000)⟩, ⟨areaIndex (0,3,5),true,(420637/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 42)
    (index := areaIndex (3,5,7)) (low := (583809/1000000))
    (high := (583287/1000000)) hb31
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhlhpmpmStage0
