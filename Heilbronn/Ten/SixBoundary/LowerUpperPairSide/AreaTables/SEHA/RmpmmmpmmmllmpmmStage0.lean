module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmmLLmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmllmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((30113/250000),(182493/500000)), ((54767/500000),(69629/200000)), ((366979/500000),(881577/1000000)), ((203613/250000),(907/1000)), ((96791/500000),(25139/62500)), ((102617/125000),(969273/1000000)), ((186473/1000000),(19483/40000)), ((53363/250000),(436513/1000000)), ((750251/1000000),(866023/1000000)), ((251603/500000),(41631/62500)), ((33831/125000),(69817/125000)), ((120163/250000),(383603/500000)), ((438231/500000),(1)), ((30113/250000),(213/1000))]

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
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true,
   Bracket.fact (1,5,6) false, Bracket.fact (1,4,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,9) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,9) true, Bracket.fact (5,7,9) false, Bracket.fact (6,7,8) true,
   Bracket.fact (6,7,9) false, Bracket.fact (6,8,9) false, Bracket.fact (5,6,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,6,7) false, Bracket.fact (0,6,9) false,
   Bracket.fact (0,6,7) true, Bracket.fact (3,6,8) false, Bracket.fact (0,3,6) false,
   Bracket.fact (0,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(117730969763/250000000000)⟩, ⟨areaIndex (4,5,9),false,(7200241819/15625000000)⟩, ⟨areaIndex (4,5,7),false,(35359021749/125000000000)⟩,
   ⟨areaIndex (3,5,9),false,(397120540937/500000000000)⟩, ⟨areaIndex (3,5,7),false,(419346619477/1000000000000)⟩, ⟨areaIndex (3,4,9),false,(80721937383/125000000000)⟩,
   ⟨areaIndex (3,4,7),false,(87213351723/250000000000)⟩, ⟨areaIndex (3,4,5),false,(2838625319/15625000000)⟩, ⟨areaIndex (2,5,7),false,(616893526713/1000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(61007358199/125000000000)⟩, ⟨areaIndex (2,3,7),false,(6187305269/31250000000)⟩, ⟨areaIndex (2,3,5),false,(461783616733/500000000000)⟩,
   ⟨areaIndex (1,5,7),false,(806204521761/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(13755347661/15625000000)⟩, ⟨areaIndex (1,4,7),false,(22318610691/31250000000)⟩,
   ⟨areaIndex (1,4,5),false,(400562314567/1000000000000)⟩, ⟨areaIndex (1,3,9),false,(87549281421/125000000000)⟩, ⟨areaIndex (1,3,5),false,(481225994609/500000000000)⟩,
   ⟨areaIndex (1,3,4),false,(12843952161/15625000000)⟩, ⟨areaIndex (1,2,5),false,(748320434739/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(772043/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,7,9),false,(136411/250000)⟩, ⟨areaIndex (0,4,9),false,(219887/250000)⟩,
   ⟨areaIndex (0,3,9),false,(196637/250000)⟩, ⟨areaIndex (0,3,5),false,(848821/1000000)⟩, ⟨areaIndex (0,3,4),false,(186300523/250000000)⟩,
   ⟨areaIndex (0,2,7),false,(73167675373/125000000000)⟩, ⟨areaIndex (0,2,5),false,(748301070717/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(421406538039/500000000000)⟩,
   ⟨areaIndex (0,1,7),false,(105229052907/250000000000)⟩, ⟨areaIndex (0,1,4),false,(183941538947/500000000000)⟩, ⟨areaIndex (0,1,2),false,(140892443199/500000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,6),true,(3812648057/10000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(63855390167/500000000000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(203804963683/250000000000)⟩,
   ⟨areaIndex (2,3,4),true,(127208252389/250000000000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(118912301563/250000000000)⟩,
   ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(347/500)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(348695369/1953125000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(40933931391/50000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(3996228489/10000000000)⟩, ⟨areaIndex (0,5,7),true,(6841538869/20000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,7),true,(177653109937/500000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(9119/20000)⟩,
   ⟨areaIndex (0,3,4),true,(13031342527/31250000000)⟩, ⟨areaIndex (0,2,9),true,(52160404707/500000000000)⟩, ⟨areaIndex (0,2,7),true,(46411824223/125000000000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (117730969763/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (7200241819/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (35359021749/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (397120540937/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (419346619477/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (80721937383/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (87213351723/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (2838625319/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (616893526713/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (61007358199/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true false
      [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3])] (6187305269/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (461783616733/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (806204521761/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (13755347661/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (22318610691/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (400562314567/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (87549281421/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (481225994609/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (12843952161/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (748320434739/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (772043/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,7,9) false false
      [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12])] (136411/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (219887/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (196637/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (848821/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (186300523/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (73167675373/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (748301070717/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (421406538039/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (105229052907/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (183941538947/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (140892443199/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,6) true true
      [((1),[7]), ((1),[5, 6]), ((-1),[5]), ((-1),[3, 6])] (3812648057/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,6,7) false true
      [((1),[6, 9]), ((-1),[2, 9]), ((-1),[7, 8]), ((1),[2, 7])] (63855390167/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (203804963683/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (127208252389/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (118912301563/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (348695369/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (40933931391/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (3996228489/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (6841538869/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (177653109937/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (9119/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (13031342527/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (52160404707/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (46411824223/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,6) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,3,6,7,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,4,6,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,5,6,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,3,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,4,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,2,4,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨4,1,3,5,7⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,0,1,3,7⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨7,1,4,5,6⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 3 2 5 6 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 0 6 1 2 4 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 1 2 0 3 4 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 1 4 2 5 7 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 7 0 3 8 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 3 5 6 7 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 4 5 7 8 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 3 4 1 5 7 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 6 7 1 2 4 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 7 9 1 2 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 2 3 5 6

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,1,5,7)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,2,6,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,6,7,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,2,3,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,6,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,4,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (3,7,8,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (5,7,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((-1),[(1,4,7),(0,1,7)]), ((105741/100000),[(1,4,7)]), ((-105741/100000),[(0,4,7)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 7 4 5 0 1 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms48 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation51 : Relation := .fan (0,5,7) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (3,8,9) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (5,6,7) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (5,7,9) 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨1,2,4,7,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨2,1,4,7,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 2 6 3 5 7 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 7 8 1 2 4 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (0,5,7,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (1,2,4,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (1,5,7,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (2,3,7,8)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (3,5,6) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,4,7,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 3 5 2 4 8 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨2,1,5,7,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 2 8 1 4 7 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (2,3,4,7)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 0 6 1 3 4 7

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 0 3 2 6 8 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (0,1,3,6)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,6,8,9)

def clause76 : Clause := [(relation76.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[21, 65, 55],⟨areaIndex (1,2,7),false,(127/250)⟩⟩, .regular ⟨.polynomial 1,[56, 51, 44],⟨areaIndex (2,3,6),true,(31371/100000)⟩⟩,
   .regular ⟨.polynomial 2,[95, 82, 94, 87, 31],⟨areaIndex (0,1,9),true,(111113/1000000)⟩⟩, .regular ⟨.polynomial 3,[85, 75, 83, 77, 25],⟨areaIndex (0,3,6),true,(16767/125000)⟩⟩,
   .regular ⟨.polynomial 4,[82, 76, 81, 78, 26],⟨areaIndex (0,4,6),true,(44711/250000)⟩⟩, .regular ⟨.polynomial 5,[81, 77, 80, 79, 27],⟨areaIndex (0,5,6),true,(25283/200000)⟩⟩,
   .regular ⟨.polynomial 6,[97, 71, 95, 73, 18],⟨areaIndex (0,1,3),true,(73511/250000)⟩⟩, .regular ⟨.polynomial 7,[98, 69, 96, 71, 19],⟨areaIndex (0,1,4),true,(1773/12500)⟩⟩,
   .regular ⟨.polynomial 8,[78, 68, 7, 23, 22],⟨areaIndex (1,2,5),true,(389459/1000000)⟩⟩, .regular ⟨.polynomial 9,[79, 63, 78, 66, 30],⟨areaIndex (2,4,9),true,(80593/500000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 64, 79, 66, 31],⟨areaIndex (2,5,9),true,(161433/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 66, 99, 76, 32],⟨areaIndex (0,3,7),true,(132403/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(132403/1000000)⟩, ⟨areaIndex (2,5,9),true,(161433/1000000)⟩, ⟨areaIndex (2,4,9),true,(80593/500000)⟩,
   ⟨areaIndex (1,2,5),true,(389459/1000000)⟩, ⟨areaIndex (0,1,4),true,(1773/12500)⟩, ⟨areaIndex (0,1,3),true,(73511/250000)⟩,
   ⟨areaIndex (0,5,6),true,(25283/200000)⟩, ⟨areaIndex (0,4,6),true,(44711/250000)⟩, ⟨areaIndex (0,3,6),true,(16767/125000)⟩,
   ⟨areaIndex (0,1,9),true,(111113/1000000)⟩, ⟨areaIndex (2,3,6),true,(31371/100000)⟩, ⟨areaIndex (1,2,7),false,(127/250)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[80, 67, 77, 69, 33],⟨areaIndex (3,4,7),true,(80593/500000)⟩⟩, .regular ⟨.polynomial 13,[80, 68, 78, 69, 34],⟨areaIndex (3,5,7),true,(218951/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 67, 101, 75, 34],⟨areaIndex (0,4,8),true,(25171/250000)⟩⟩, .regular ⟨.polynomial 15,[85, 53, 77, 5, 28],⟨areaIndex (2,4,7),true,(100191/500000)⟩⟩,
   .regular ⟨.polynomial 16,[80, 3, 78, 62, 34],⟨areaIndex (4,5,7),true,(28381/250000)⟩⟩, .regular ⟨.polynomial 17,[108, 3, 100, 77, 34],⟨areaIndex (0,5,7),true,(34993/100000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 51, 93, 53, 18],⟨areaIndex (0,5,8),true,(18503/125000)⟩⟩, .regular ⟨.polynomial 19,[79, 52, 78, 54, 19],⟨areaIndex (1,5,8),true,(230987/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[76, 55, 71, 6, 28],⟨areaIndex (3,5,8),true,(77953/500000)⟩⟩, .regular ⟨.polynomial 21,[77, 54, 10, 0, 24],⟨areaIndex (2,5,8),true,(25429/200000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 55, 66, 57, 22],⟨areaIndex (3,5,8),true,(180293/1000000)⟩⟩, .regular ⟨.polynomial 23,[88, 7, 85, 78, 29],⟨areaIndex (1,2,7),true,(238431/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(238431/1000000)⟩, ⟨areaIndex (3,5,8),true,(180293/1000000)⟩, ⟨areaIndex (2,5,8),true,(25429/200000)⟩,
   ⟨areaIndex (3,5,8),true,(77953/500000)⟩, ⟨areaIndex (1,5,8),true,(230987/1000000)⟩, ⟨areaIndex (0,5,8),true,(18503/125000)⟩,
   ⟨areaIndex (0,5,7),true,(34993/100000)⟩, ⟨areaIndex (4,5,7),true,(28381/250000)⟩, ⟨areaIndex (2,4,7),true,(100191/500000)⟩,
   ⟨areaIndex (0,4,8),true,(25171/250000)⟩, ⟨areaIndex (3,5,7),true,(218951/1000000)⟩, ⟨areaIndex (3,4,7),true,(80593/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[89, 8, 86, 79, 23],⟨areaIndex (3,4,7),true,(32747/200000)⟩⟩, .regular ⟨.polynomial 24,[90, 59, 85, 66, 29],⟨areaIndex (1,7,9),true,(43157/200000)⟩⟩,
   .regular ⟨.polynomial 25,[88, 63, 84, 9, 38],⟨areaIndex (4,6,7),true,(50653/200000)⟩⟩, .regular ⟨.polynomial 26,[24, 81, 107, 96, 43],⟨areaIndex (0,2,9),true,(13363/125000)⟩⟩,
   .regular ⟨.polynomial 27,[80, 108, 76, 111, 17, 24, 57],⟨areaIndex (5,6,9),true,(152583/1000000)⟩⟩, .regular ⟨.polynomial 28,[99, 101, 19, 119, 98, 24, 42],⟨areaIndex (0,2,6),true,(21847/200000)⟩⟩,
   .regular ⟨.polynomial 29,[114, 99, 110, 100, 35, 62, 53],⟨areaIndex (1,2,3),true,(384797/1000000)⟩⟩, .regular ⟨.polynomial 30,[65, 101, 78, 95, 20, 93, 44],⟨areaIndex (2,5,7),true,(183033/500000)⟩⟩,
   .regular ⟨.polynomial 31,[113, 6, 72, 121, 103, 97, 56],⟨areaIndex (1,7,8),true,(157467/1000000)⟩⟩, .regular ⟨.polynomial 32,[70, 87, 67, 31, 4, 88, 44],⟨areaIndex (6,7,9),true,(138227/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[69, 24, 67, 18, 68, 87, 43],⟨areaIndex (7,8,9),true,(6103/50000)⟩⟩, .regular ⟨.polynomial 34,[70, 103, 2, 81, 15, 10, 47],⟨areaIndex (3,4,8),true,(145133/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(145133/1000000)⟩, ⟨areaIndex (7,8,9),true,(6103/50000)⟩, ⟨areaIndex (6,7,9),true,(138227/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(157467/1000000)⟩, ⟨areaIndex (2,5,7),true,(183033/500000)⟩, ⟨areaIndex (1,2,3),true,(384797/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(21847/200000)⟩, ⟨areaIndex (5,6,9),true,(152583/1000000)⟩, ⟨areaIndex (0,2,9),true,(13363/125000)⟩,
   ⟨areaIndex (4,6,7),true,(50653/200000)⟩, ⟨areaIndex (1,7,9),true,(43157/200000)⟩, ⟨areaIndex (3,4,7),true,(32747/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[106, 2, 26, 94, 105, 9, 49],⟨areaIndex (2,6,7),true,(152751/1000000)⟩⟩, .regular ⟨.polynomial 36,[6, 71, 104, 84, 28, 78, 48],⟨areaIndex (1,7,9),true,(118949/500000)⟩⟩,
   .regular ⟨.polynomial 37,[83, 85, 90, 79, 36, 72, 49],⟨areaIndex (6,7,9),true,(5701/40000)⟩⟩, .regular ⟨.polynomial 38,[130, 69, 99],⟨areaIndex (0,5,7),true,(366083/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 113, 89],⟨areaIndex (0,2,8),true,(59047/200000)⟩⟩, .regular ⟨.polynomial 40,[115, 113, 2],⟨areaIndex (0,7,9),true,(13141/40000)⟩⟩,
   .regular ⟨.polynomial 41,[18, 107, 97],⟨areaIndex (1,2,3),true,(424431/1000000)⟩⟩, .regular ⟨.polynomial 42,[98, 6, 86],⟨areaIndex (2,3,6),true,(338751/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[97, 22, 83],⟨areaIndex (2,4,5),true,(62629/200000)⟩⟩, .regular ⟨.polynomial 44,[87, 86, 10],⟨areaIndex (3,8,9),true,(15403/50000)⟩⟩,
   .regular ⟨.polynomial 45,[81, 79, 11],⟨areaIndex (5,7,9),true,(15403/50000)⟩⟩, .support 46 ⟨areaIndex (1,4,7), areaIndex (0,1,7), areaIndex (0,4,7), (105741/100000)⟩ [109, 77] ⟨areaIndex (0,4,7),true,(26109/62500)⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(26109/62500)⟩, ⟨areaIndex (5,7,9),true,(15403/50000)⟩, ⟨areaIndex (3,8,9),true,(15403/50000)⟩,
   ⟨areaIndex (2,4,5),true,(62629/200000)⟩, ⟨areaIndex (2,3,6),true,(338751/1000000)⟩, ⟨areaIndex (1,2,3),true,(424431/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(13141/40000)⟩, ⟨areaIndex (0,2,8),true,(59047/200000)⟩, ⟨areaIndex (0,5,7),true,(366083/1000000)⟩,
   ⟨areaIndex (6,7,9),true,(5701/40000)⟩, ⟨areaIndex (1,7,9),true,(118949/500000)⟩, ⟨areaIndex (2,6,7),true,(152751/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 47 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [137, 70] ⟨areaIndex (0,1,9),true,(32547/250000)⟩, .regular ⟨.polynomial 48,[6],⟨areaIndex (1,2,5),true,(424431/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[96],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 50,[6],⟨areaIndex (2,3,4),false,(137371/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,3,5, false⟩,[82, 110, 126, 142, 135, 119, 38],⟨areaIndex (3,5,6),true,(201911/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[82, 108, 41, 139, 132, 8, 99],⟨areaIndex (4,5,7),true,(3987/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,9, true⟩,[82, 106, 48, 24, 12, 101, 7],⟨areaIndex (6,7,9),true,(30733/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,4,5, false⟩,[82, 18, 129, 25, 134, 10, 1],⟨areaIndex (4,5,6),true,(13443/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[82, 20, 41, 137, 145, 121, 118],⟨areaIndex (1,7,8),true,(51057/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[82, 34, 38, 138, 131, 100, 94],⟨areaIndex (6,7,8),true,(56689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,7), 6,2,3, true⟩,[80, 3, 130, 132, 87, 68, 112],⟨areaIndex (2,3,6),false,(573409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,9, true⟩,[80, 114, 124, 35, 10, 31, 83],⟨areaIndex (0,7,9),false,(543973/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(543973/1000000)⟩, ⟨areaIndex (2,3,6),false,(573409/1000000)⟩, ⟨areaIndex (6,7,8),true,(56689/500000)⟩,
   ⟨areaIndex (1,7,8),true,(51057/250000)⟩, ⟨areaIndex (4,5,6),true,(13443/100000)⟩, ⟨areaIndex (6,7,9),true,(30733/200000)⟩,
   ⟨areaIndex (4,5,7),true,(3987/31250)⟩, ⟨areaIndex (3,5,6),true,(201911/500000)⟩, ⟨areaIndex (2,3,4),false,(137371/200000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(424431/1000000)⟩, ⟨areaIndex (0,1,9),true,(32547/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[81, 115, 125, 36, 80, 78],⟨areaIndex (1,4,7),false,(705163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[82, 116, 126, 37, 80, 78],⟨areaIndex (1,5,7),false,(50299/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,9, true⟩,[83, 117, 127, 38, 131, 78],⟨areaIndex (1,7,9),false,(250109/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[84, 118, 128, 39, 133, 11],⟨areaIndex (2,4,7),false,(40977/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 6,2,9, false⟩,[3, 37, 122, 127, 133, 54, 111],⟨areaIndex (2,6,9),true,(12749/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 100, 8, 45, 133, 111, 40],⟨areaIndex (3,4,8),true,(182753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[14, 41, 50, 121, 86, 84],⟨areaIndex (1,4,7),false,(698801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[16, 53, 35, 122, 121, 111],⟨areaIndex (3,7,9),true,(9361/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,8, true⟩,[9, 111, 31, 123, 27, 149, 141],⟨areaIndex (0,7,8),true,(629/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[10, 112, 32, 124, 24, 115, 13],⟨areaIndex (4,5,7),true,(2116/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[79, 109, 48, 123, 117, 108, 23],⟨areaIndex (7,8,9),true,(133979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[74, 24, 3, 57, 28, 21, 140],⟨areaIndex (1,2,7),true,(260613/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(260613/1000000)⟩, ⟨areaIndex (7,8,9),true,(133979/1000000)⟩, ⟨areaIndex (4,5,7),true,(2116/15625)⟩,
   ⟨areaIndex (0,7,8),true,(629/5000)⟩, ⟨areaIndex (3,7,9),true,(9361/100000)⟩, ⟨areaIndex (1,4,7),false,(698801/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(182753/1000000)⟩, ⟨areaIndex (2,6,9),true,(12749/125000)⟩, ⟨areaIndex (2,4,7),false,(40977/100000)⟩,
   ⟨areaIndex (1,7,9),false,(250109/500000)⟩, ⟨areaIndex (1,5,7),false,(50299/62500)⟩, ⟨areaIndex (1,4,7),false,(705163/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[75, 25, 4, 58, 28, 124, 7],⟨areaIndex (2,6,7),true,(190797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,6, true⟩,[76, 106, 27, 50, 29, 125, 8],⟨areaIndex (2,6,8),true,(15477/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[74, 3, 107, 109, 34, 149],⟨areaIndex (0,5,8),true,(75607/500000)⟩⟩, .regular ⟨.polynomial 51,[0, 6, 110],⟨areaIndex (0,5,7),true,(185007/500000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 141, 131],⟨areaIndex (1,2,3),true,(446613/1000000)⟩⟩, .regular ⟨.polynomial 1,[132, 4, 120],⟨areaIndex (2,3,6),true,(376797/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[120, 10, 7],⟨areaIndex (3,8,9),true,(320589/1000000)⟩⟩, .regular ⟨.polynomial 53,[115, 114, 21],⟨areaIndex (5,6,7),true,(149689/500000)⟩⟩,
   .regular ⟨.polynomial 54,[115, 113, 9],⟨areaIndex (5,7,9),true,(319979/1000000)⟩⟩, .regular ⟨.polynomial 4,[33, 153, 158, 155, 21],⟨areaIndex (0,4,6),true,(47517/250000)⟩⟩,
   .regular ⟨.polynomial 7,[173, 144, 171, 146, 20],⟨areaIndex (0,1,4),true,(14209/100000)⟩⟩, .regular ⟨.polynomial 55,[153, 45, 152, 145, 96],⟨areaIndex (1,2,7),true,(32607/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(32607/125000)⟩, ⟨areaIndex (0,1,4),true,(14209/100000)⟩, ⟨areaIndex (0,4,6),true,(47517/250000)⟩,
   ⟨areaIndex (5,7,9),true,(319979/1000000)⟩, ⟨areaIndex (5,6,7),true,(149689/500000)⟩, ⟨areaIndex (3,8,9),true,(320589/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(376797/1000000)⟩, ⟨areaIndex (1,2,3),true,(446613/1000000)⟩, ⟨areaIndex (0,5,7),true,(185007/500000)⟩,
   ⟨areaIndex (0,5,8),true,(75607/500000)⟩, ⟨areaIndex (2,6,8),true,(15477/125000)⟩, ⟨areaIndex (2,6,7),true,(190797/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[34, 138, 153, 140, 105],⟨areaIndex (2,5,9),true,(4153/25000)⟩⟩, .regular ⟨.polynomial 56,[155, 132, 154, 69, 84],⟨areaIndex (2,4,9),true,(32747/200000)⟩⟩,
   .regular ⟨.polynomial 57,[173, 148, 117, 22, 106],⟨areaIndex (0,4,7),true,(107147/250000)⟩⟩, .regular ⟨.polynomial 14,[4, 140, 174, 148, 107],⟨areaIndex (0,4,8),true,(20143/200000)⟩⟩,
   .regular ⟨.polynomial 15,[158, 126, 150, 2, 101],⟨areaIndex (2,4,7),true,(202391/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 122, 164, 124, 89],⟨areaIndex (0,5,8),true,(151991/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[146, 123, 5, 67, 93],⟨areaIndex (2,5,8),true,(26633/200000)⟩⟩, .regular ⟨.polynomial 23,[156, 2, 153, 146, 90],⟨areaIndex (3,4,7),true,(164103/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[154, 12, 150, 22, 30],⟨areaIndex (4,6,7),true,(34227/125000)⟩⟩, .regular ⟨.polynomial 58,[155, 128, 36, 23, 31],⟨areaIndex (4,7,8),true,(28641/250000)⟩⟩,
   .regular ⟨.polynomial 59,[156, 13, 31, 96, 32],⟨areaIndex (4,7,9),true,(10011/100000)⟩⟩, .regular ⟨.polynomial 26,[46, 149, 175, 164, 111],⟨areaIndex (0,2,9),true,(109437/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(109437/1000000)⟩, ⟨areaIndex (4,7,9),true,(10011/100000)⟩, ⟨areaIndex (4,7,8),true,(28641/250000)⟩,
   ⟨areaIndex (4,6,7),true,(34227/125000)⟩, ⟨areaIndex (3,4,7),true,(164103/1000000)⟩, ⟨areaIndex (2,5,8),true,(26633/200000)⟩,
   ⟨areaIndex (0,5,8),true,(151991/1000000)⟩, ⟨areaIndex (2,4,7),true,(202391/1000000)⟩, ⟨areaIndex (0,4,8),true,(20143/200000)⟩,
   ⟨areaIndex (0,4,7),true,(107147/250000)⟩, ⟨areaIndex (2,4,9),true,(32747/200000)⟩, ⟨areaIndex (2,5,9),true,(4153/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[166, 168, 10, 186, 165, 14, 109],⟨areaIndex (0,2,6),true,(11069/100000)⟩⟩, .regular ⟨.polynomial 60,[83, 32, 16, 19, 29, 149, 100],⟨areaIndex (2,6,7),true,(190879/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[168, 27, 12, 41, 167, 4, 111],⟨areaIndex (2,7,8),true,(77853/500000)⟩⟩, .regular ⟨.polynomial 36,[22, 18, 166, 146, 49, 31, 48],⟨areaIndex (1,7,9),true,(71327/250000)⟩⟩,
   .regular ⟨.polynomial 37,[47, 147, 152, 32, 22, 19, 49],⟨areaIndex (6,7,9),true,(91967/500000)⟩⟩, .regular ⟨.polynomial 39,[4, 174, 27],⟨areaIndex (0,2,8),true,(163753/500000)⟩⟩,
   .regular ⟨.polynomial 62,[12, 33, 137],⟨areaIndex (0,5,7),true,(370791/1000000)⟩⟩, .regular ⟨.polynomial 41,[19, 168, 158],⟨areaIndex (1,2,3),true,(55857/125000)⟩⟩,
   .regular ⟨.polynomial 63,[124, 166, 40],⟨areaIndex (1,2,7),false,(487813/1000000)⟩⟩, .regular ⟨.polynomial 64,[165, 5, 105],⟨areaIndex (1,5,9),true,(15887/31250)⟩⟩,
   .regular ⟨.polynomial 42,[161, 8, 149],⟨areaIndex (2,3,6),true,(376879/1000000)⟩⟩, .regular ⟨.polynomial 65,[162, 8, 149],⟨areaIndex (2,3,8),true,(170853/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(170853/500000)⟩, ⟨areaIndex (2,3,6),true,(376879/1000000)⟩, ⟨areaIndex (1,5,9),true,(15887/31250)⟩,
   ⟨areaIndex (1,2,7),false,(487813/1000000)⟩, ⟨areaIndex (1,2,3),true,(55857/125000)⟩, ⟨areaIndex (0,5,7),true,(370791/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(163753/500000)⟩, ⟨areaIndex (6,7,9),true,(91967/500000)⟩, ⟨areaIndex (1,7,9),true,(71327/250000)⟩,
   ⟨areaIndex (2,7,8),true,(77853/500000)⟩, ⟨areaIndex (2,6,7),true,(190879/1000000)⟩, ⟨areaIndex (0,2,6),true,(11069/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 43,[161, 17, 147],⟨areaIndex (2,4,5),true,(63833/200000)⟩⟩, .support 47 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [198, 49] ⟨areaIndex (0,1,9),true,(130643/1000000)⟩,
   .regular ⟨.polynomial 48,[6],⟨areaIndex (1,2,5),true,(55857/125000)⟩⟩, .regular ⟨.polynomial 50,[2],⟨areaIndex (2,3,4),false,(136167/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,3,8, false⟩,[139, 14, 186, 15, 193, 4, 154],⟨areaIndex (3,6,8),true,(66257/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,4,5, false⟩,[140, 15, 187, 16, 192, 4, 43],⟨areaIndex (4,5,6),true,(27391/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[140, 48, 26, 195, 203, 179, 176],⟨areaIndex (1,7,8),true,(106809/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[140, 92, 25, 196, 189, 158, 35],⟨areaIndex (6,7,8),true,(115611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,7), 6,2,3, true⟩,[56, 15, 188, 190, 145, 126, 170],⟨areaIndex (2,3,6),false,(286291/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,9, true⟩,[138, 172, 182, 33, 7, 21, 141],⟨areaIndex (0,7,9),false,(135893/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[139, 173, 183, 34, 188, 6],⟨areaIndex (2,4,7),false,(101341/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 6,2,9, false⟩,[52, 26, 177, 182, 188, 33, 166],⟨areaIndex (2,6,9),true,(102413/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(102413/1000000)⟩, ⟨areaIndex (2,4,7),false,(101341/250000)⟩, ⟨areaIndex (0,7,9),false,(135893/250000)⟩,
   ⟨areaIndex (2,3,6),false,(286291/500000)⟩, ⟨areaIndex (6,7,8),true,(115611/1000000)⟩, ⟨areaIndex (1,7,8),true,(106809/500000)⟩,
   ⟨areaIndex (4,5,6),true,(27391/200000)⟩, ⟨areaIndex (3,6,8),true,(66257/500000)⟩, ⟨areaIndex (2,3,4),false,(136167/200000)⟩,
   ⟨areaIndex (1,2,5),true,(55857/125000)⟩, ⟨areaIndex (0,1,9),true,(130643/1000000)⟩, ⟨areaIndex (2,4,5),true,(63833/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[58, 155, 5, 100, 188, 166, 28],⟨areaIndex (3,4,8),true,(91429/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[9, 29, 32, 176, 141, 139],⟨areaIndex (1,4,7),false,(139537/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,8, true⟩,[5, 165, 24, 177, 20, 203, 195],⟨areaIndex (0,7,8),true,(8193/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[6, 166, 25, 178, 14, 169, 9],⟨areaIndex (4,5,7),true,(136873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[133, 163, 33, 177, 171, 29, 43],⟨areaIndex (7,8,9),true,(13819/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[128, 44, 57, 111, 21, 14, 194],⟨areaIndex (1,2,7),true,(55453/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[129, 45, 58, 112, 19, 178, 6],⟨areaIndex (2,6,7),true,(104981/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,6, true⟩,[130, 160, 48, 104, 20, 179, 7],⟨areaIndex (2,6,8),true,(16047/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[128, 3, 161, 163, 25, 203],⟨areaIndex (0,5,8),true,(9509/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[129, 4, 162, 164, 189, 23],⟨areaIndex (1,5,8),true,(237451/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[1, 7, 165],⟨areaIndex (0,5,7),true,(47029/125000)⟩⟩, .regular ⟨.polynomial 0,[5, 196, 186],⟨areaIndex (1,2,3),true,(92653/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(92653/200000)⟩, ⟨areaIndex (0,5,7),true,(47029/125000)⟩, ⟨areaIndex (1,5,8),true,(237451/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(9509/62500)⟩, ⟨areaIndex (2,6,8),true,(16047/125000)⟩, ⟨areaIndex (2,6,7),true,(104981/500000)⟩,
   ⟨areaIndex (1,2,7),true,(55453/200000)⟩, ⟨areaIndex (7,8,9),true,(13819/100000)⟩, ⟨areaIndex (4,5,7),true,(136873/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(8193/62500)⟩, ⟨areaIndex (1,4,7),false,(139537/200000)⟩, ⟨areaIndex (3,4,8),true,(91429/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 1,[187, 5, 175],⟨areaIndex (2,3,6),true,(197981/500000)⟩⟩, .regular ⟨.polynomial 66,[110, 20, 169],⟨areaIndex (3,5,6),true,(405807/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[176, 66, 9],⟨areaIndex (3,8,9),true,(203/625)⟩⟩, .regular ⟨.polynomial 53,[171, 170, 19],⟨areaIndex (5,6,7),true,(301611/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[171, 169, 11],⟨areaIndex (5,7,9),true,(32419/100000)⟩⟩, .regular ⟨.polynomial 4,[50, 209, 214, 211, 19],⟨areaIndex (0,4,6),true,(3001/15625)⟩⟩,
   .regular ⟨.polynomial 55,[208, 38, 207, 200, 151],⟨areaIndex (1,2,7),true,(298231/1000000)⟩⟩, .regular ⟨.polynomial 10,[28, 193, 208, 195, 160],⟨areaIndex (2,5,9),true,(1353/8000)⟩⟩,
   .regular ⟨.polynomial 56,[210, 187, 209, 51, 35],⟨areaIndex (2,4,9),true,(85447/500000)⟩⟩, .regular ⟨.polynomial 57,[228, 203, 172, 22, 161],⟨areaIndex (0,4,7),true,(430687/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[212, 47, 204, 1, 155],⟨areaIndex (2,4,7),true,(5341/25000)⟩⟩, .regular ⟨.polynomial 18,[12, 176, 218, 178, 143],⟨areaIndex (0,5,8),true,(153219/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(153219/1000000)⟩, ⟨areaIndex (2,4,7),true,(5341/25000)⟩, ⟨areaIndex (0,4,7),true,(430687/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(85447/500000)⟩, ⟨areaIndex (2,5,9),true,(1353/8000)⟩, ⟨areaIndex (1,2,7),true,(298231/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(3001/15625)⟩, ⟨areaIndex (5,7,9),true,(32419/100000)⟩, ⟨areaIndex (5,6,7),true,(301611/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(203/625)⟩, ⟨areaIndex (3,5,6),true,(405807/1000000)⟩, ⟨areaIndex (2,3,6),true,(197981/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[200, 177, 4, 121, 147],⟨areaIndex (2,5,8),true,(133847/1000000)⟩⟩, .regular ⟨.polynomial 23,[210, 2, 207, 200, 40],⟨areaIndex (3,4,7),true,(86519/500000)⟩⟩,
   .regular ⟨.polynomial 25,[208, 10, 204, 22, 84],⟨areaIndex (4,6,7),true,(275909/1000000)⟩⟩, .regular ⟨.polynomial 58,[209, 182, 32, 23, 85],⟨areaIndex (4,7,8),true,(7283/62500)⟩⟩,
   .regular ⟨.polynomial 26,[38, 202, 228, 217, 164],⟨areaIndex (0,2,9),true,(54749/500000)⟩⟩, .regular ⟨.polynomial 28,[219, 221, 8, 239, 218, 11, 162],⟨areaIndex (0,2,6),true,(111657/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 220, 197, 214, 10, 212, 163],⟨areaIndex (2,5,7),true,(81551/200000)⟩⟩, .regular ⟨.polynomial 61,[221, 26, 10, 36, 220, 3, 164],⟨areaIndex (2,7,8),true,(162717/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 15, 219, 199, 41, 84, 101],⟨areaIndex (1,7,9),true,(9239/31250)⟩⟩, .regular ⟨.polynomial 37,[19, 200, 205, 85, 20, 16, 102],⟨areaIndex (6,7,9),true,(192737/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 227, 26],⟨areaIndex (0,2,8),true,(333033/1000000)⟩⟩, .regular ⟨.polynomial 62,[11, 32, 190],⟨areaIndex (0,5,7),true,(377307/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(377307/1000000)⟩, ⟨areaIndex (0,2,8),true,(333033/1000000)⟩, ⟨areaIndex (6,7,9),true,(192737/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(9239/31250)⟩, ⟨areaIndex (2,7,8),true,(162717/1000000)⟩, ⟨areaIndex (2,5,7),true,(81551/200000)⟩,
   ⟨areaIndex (0,2,6),true,(111657/1000000)⟩, ⟨areaIndex (0,2,9),true,(54749/500000)⟩, ⟨areaIndex (4,7,8),true,(7283/62500)⟩,
   ⟨areaIndex (4,6,7),true,(275909/1000000)⟩, ⟨areaIndex (3,4,7),true,(86519/500000)⟩, ⟨areaIndex (2,5,8),true,(133847/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 41,[17, 221, 211],⟨areaIndex (1,2,3),true,(484231/1000000)⟩⟩, .regular ⟨.polynomial 63,[177, 219, 38],⟨areaIndex (1,2,7),false,(483407/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[178, 19, 220],⟨areaIndex (2,4,7),true,(55047/250000)⟩⟩, .regular ⟨.polynomial 67,[221, 172, 6],⟨areaIndex (4,7,9),true,(21861/200000)⟩⟩,
   .regular ⟨.polynomial 65,[215, 8, 202],⟨areaIndex (2,3,8),true,(348717/1000000)⟩⟩, .regular ⟨.polynomial 43,[214, 16, 200],⟨areaIndex (2,4,5),true,(319847/1000000)⟩⟩,
   .support 47 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [251, 44] ⟨areaIndex (0,1,9),true,(130753/1000000)⟩, .regular ⟨.polynomial 48,[6],⟨areaIndex (1,2,5),true,(484231/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[2],⟨areaIndex (2,3,4),false,(680153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,3,8, false⟩,[192, 38, 239, 15, 246, 4, 207],⟨areaIndex (3,6,8),true,(33407/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,4,5, false⟩,[193, 39, 240, 16, 245, 4, 42],⟨areaIndex (4,5,6),true,(13741/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[193, 46, 79, 248, 256, 232, 229],⟨areaIndex (1,7,8),true,(53411/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(53411/250000)⟩, ⟨areaIndex (4,5,6),true,(13741/100000)⟩, ⟨areaIndex (3,6,8),true,(33407/250000)⟩,
   ⟨areaIndex (2,3,4),false,(680153/1000000)⟩, ⟨areaIndex (1,2,5),true,(484231/1000000)⟩, ⟨areaIndex (0,1,9),true,(130753/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(319847/1000000)⟩, ⟨areaIndex (2,3,8),true,(348717/1000000)⟩, ⟨areaIndex (4,7,9),true,(21861/200000)⟩,
   ⟨areaIndex (2,4,7),true,(55047/250000)⟩, ⟨areaIndex (1,2,7),false,(483407/1000000)⟩, ⟨areaIndex (1,2,3),true,(484231/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[193, 145, 24, 249, 242, 211, 32],⟨areaIndex (6,7,8),true,(7241/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,7), 6,2,3, true⟩,[51, 15, 241, 243, 198, 179, 223],⟨areaIndex (2,3,6),false,(286191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,9, true⟩,[191, 225, 235, 31, 7, 21, 194],⟨areaIndex (0,7,9),false,(10871/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[192, 226, 236, 32, 241, 6],⟨areaIndex (2,4,7),false,(80973/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 6,2,9, false⟩,[50, 25, 230, 235, 241, 31, 219],⟨areaIndex (2,6,9),true,(103383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[111, 208, 5, 43, 241, 219, 27],⟨areaIndex (3,4,8),true,(93033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[9, 28, 15, 229, 194, 192],⟨areaIndex (1,4,7),false,(696903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[124, 161, 24, 230, 10, 182],⟨areaIndex (3,4,7),false,(323269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,8, true⟩,[6, 219, 49, 231, 21, 257, 249],⟨areaIndex (0,7,8),true,(33/250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[7, 220, 50, 232, 15, 223, 10],⟨areaIndex (4,5,7),true,(137073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[187, 217, 33, 231, 225, 18, 41],⟨areaIndex (7,8,9),true,(35381/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[182, 42, 111, 165, 22, 15, 248],⟨areaIndex (1,2,7),true,(298801/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(298801/1000000)⟩, ⟨areaIndex (7,8,9),true,(35381/250000)⟩, ⟨areaIndex (4,5,7),true,(137073/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(33/250)⟩, ⟨areaIndex (3,4,7),false,(323269/1000000)⟩, ⟨areaIndex (1,4,7),false,(696903/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93033/500000)⟩, ⟨areaIndex (2,6,9),true,(103383/1000000)⟩, ⟨areaIndex (2,4,7),false,(80973/200000)⟩,
   ⟨areaIndex (0,7,9),false,(10871/20000)⟩, ⟨areaIndex (2,3,6),false,(286191/500000)⟩, ⟨areaIndex (6,7,8),true,(7241/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[183, 43, 112, 166, 47, 232, 7],⟨areaIndex (2,6,7),true,(54881/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,6, true⟩,[184, 214, 46, 158, 48, 233, 8],⟨areaIndex (2,6,8),true,(130831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[182, 3, 215, 217, 26, 257],⟨areaIndex (0,5,8),true,(153431/1000000)⟩⟩, .regular ⟨.polynomial 51,[0, 6, 218],⟨areaIndex (0,5,7),true,(378431/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 249, 239],⟨areaIndex (1,2,3),true,(484801/1000000)⟩⟩, .regular ⟨.polynomial 1,[240, 4, 228],⟨areaIndex (2,3,6),true,(101381/250000)⟩⟩,
   .regular ⟨.polynomial 66,[163, 20, 222],⟨areaIndex (3,5,6),true,(406921/1000000)⟩⟩, .regular ⟨.polynomial 53,[223, 222, 18],⟨areaIndex (5,6,7),true,(9433/31250)⟩⟩,
   .regular ⟨.polynomial 54,[223, 221, 9],⟨areaIndex (5,7,9),true,(81881/250000)⟩⟩, .regular ⟨.polynomial 4,[47, 261, 266, 263, 18],⟨areaIndex (0,4,6),true,(192431/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[260, 37, 259, 252, 203],⟨areaIndex (1,2,7),true,(153191/500000)⟩⟩, .regular ⟨.polynomial 10,[27, 245, 260, 247, 212],⟨areaIndex (2,5,9),true,(174133/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(174133/1000000)⟩, ⟨areaIndex (1,2,7),true,(153191/500000)⟩, ⟨areaIndex (0,4,6),true,(192431/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(81881/250000)⟩, ⟨areaIndex (5,6,7),true,(9433/31250)⟩, ⟨areaIndex (3,5,6),true,(406921/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(101381/250000)⟩, ⟨areaIndex (1,2,3),true,(484801/1000000)⟩, ⟨areaIndex (0,5,7),true,(378431/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(153431/1000000)⟩, ⟨areaIndex (2,6,8),true,(130831/1000000)⟩, ⟨areaIndex (2,6,7),true,(54881/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 56,[262, 239, 261, 33, 34],⟨areaIndex (2,4,9),true,(1407/8000)⟩⟩, .regular ⟨.polynomial 57,[280, 255, 224, 21, 213],⟨areaIndex (0,4,7),true,(17237/40000)⟩⟩,
   .regular ⟨.polynomial 15,[264, 34, 256, 1, 207],⟨areaIndex (2,4,7),true,(44963/200000)⟩⟩, .regular ⟨.polynomial 18,[11, 228, 270, 230, 195],⟨areaIndex (0,5,8),true,(153653/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[32, 240, 263, 4, 145],⟨areaIndex (1,5,9),true,(52769/100000)⟩⟩, .regular ⟨.polynomial 19,[257, 230, 0, 232, 197],⟨areaIndex (1,5,8),true,(15079/62500)⟩⟩,
   .regular ⟨.polynomial 21,[254, 231, 6, 175, 201],⟨areaIndex (2,5,8),true,(16873/125000)⟩⟩, .regular ⟨.polynomial 23,[264, 4, 261, 254, 41],⟨areaIndex (3,4,7),true,(35353/200000)⟩⟩,
   .regular ⟨.polynomial 23,[42, 24, 265, 5, 262],⟨areaIndex (2,3,7),false,(24381/125000)⟩⟩, .regular ⟨.polynomial 25,[263, 13, 259, 23, 139],⟨areaIndex (4,6,7),true,(276143/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[264, 237, 34, 24, 140],⟨areaIndex (4,7,8),true,(58293/500000)⟩⟩, .regular ⟨.polynomial 26,[40, 257, 283, 272, 219],⟨areaIndex (0,2,9),true,(13689/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(13689/125000)⟩, ⟨areaIndex (4,7,8),true,(58293/500000)⟩, ⟨areaIndex (4,6,7),true,(276143/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(24381/125000)⟩, ⟨areaIndex (3,4,7),true,(35353/200000)⟩, ⟨areaIndex (2,5,8),true,(16873/125000)⟩,
   ⟨areaIndex (1,5,8),true,(15079/62500)⟩, ⟨areaIndex (1,5,9),true,(52769/100000)⟩, ⟨areaIndex (0,5,8),true,(153653/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(44963/200000)⟩, ⟨areaIndex (0,4,7),true,(17237/40000)⟩, ⟨areaIndex (2,4,9),true,(1407/8000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 28,[274, 276, 11, 294, 273, 14, 217],⟨areaIndex (0,2,6),true,(56111/500000)⟩⟩, .regular ⟨.polynomial 30,[16, 275, 252, 269, 13, 267, 218],⟨areaIndex (2,5,7),true,(414331/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[276, 27, 13, 38, 275, 3, 219],⟨areaIndex (2,7,8),true,(33313/200000)⟩⟩, .regular ⟨.polynomial 36,[22, 18, 274, 254, 43, 139, 156],⟨areaIndex (1,7,9),true,(61797/200000)⟩⟩,
   .regular ⟨.polynomial 37,[21, 255, 260, 140, 22, 19, 157],⟨areaIndex (6,7,9),true,(197759/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 282, 27],⟨areaIndex (0,2,8),true,(336053/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[14, 33, 245],⟨areaIndex (0,5,7),true,(378653/1000000)⟩⟩, .regular ⟨.polynomial 41,[20, 276, 266],⟨areaIndex (1,2,3),true,(246191/500000)⟩⟩,
   .regular ⟨.polynomial 63,[232, 274, 40],⟨areaIndex (1,2,7),false,(120727/250000)⟩⟩, .regular ⟨.polynomial 63,[233, 22, 275],⟨areaIndex (2,4,7),true,(228339/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[276, 227, 6],⟨areaIndex (4,7,9),true,(61321/500000)⟩⟩, .regular ⟨.polynomial 65,[270, 8, 257],⟨areaIndex (2,3,8),true,(70513/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(70513/200000)⟩, ⟨areaIndex (4,7,9),true,(61321/500000)⟩, ⟨areaIndex (2,4,7),true,(228339/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(120727/250000)⟩, ⟨areaIndex (1,2,3),true,(246191/500000)⟩, ⟨areaIndex (0,5,7),true,(378653/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(336053/1000000)⟩, ⟨areaIndex (6,7,9),true,(197759/1000000)⟩, ⟨areaIndex (1,7,9),true,(61797/200000)⟩,
   ⟨areaIndex (2,7,8),true,(33313/200000)⟩, ⟨areaIndex (2,5,7),true,(414331/1000000)⟩, ⟨areaIndex (0,2,6),true,(56111/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 43,[269, 17, 255],⟨areaIndex (2,4,5),true,(40123/125000)⟩⟩, .support 47 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [306, 46] ⟨areaIndex (0,1,9),true,(130759/1000000)⟩,
   .regular ⟨.polynomial 48,[6],⟨areaIndex (1,2,5),true,(246191/500000)⟩⟩, .regular ⟨.polynomial 50,[2],⟨areaIndex (2,3,4),false,(84877/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,0,4, true⟩,[247, 39, 294, 15, 307, 26],⟨areaIndex (0,4,6),true,(192881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,3,8, false⟩,[248, 40, 295, 16, 302, 5, 263],⟨areaIndex (3,6,8),true,(839/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,4,5, false⟩,[249, 41, 296, 17, 301, 5, 44],⟨areaIndex (4,5,6),true,(17209/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[249, 49, 135, 304, 312, 288, 285],⟨areaIndex (1,7,8),true,(42889/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[249, 201, 28, 305, 298, 267, 36],⟨areaIndex (6,7,8),true,(115883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,7), 6,2,3, true⟩,[54, 16, 297, 299, 254, 24, 279],⟨areaIndex (2,3,6),false,(571867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,9, true⟩,[247, 281, 291, 35, 8, 22, 250],⟨areaIndex (0,7,9),false,(543547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[248, 282, 292, 36, 297, 7],⟨areaIndex (2,4,7),false,(6313/15625)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(6313/15625)⟩, ⟨areaIndex (0,7,9),false,(543547/1000000)⟩, ⟨areaIndex (2,3,6),false,(571867/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(115883/1000000)⟩, ⟨areaIndex (1,7,8),true,(42889/200000)⟩, ⟨areaIndex (4,5,6),true,(17209/125000)⟩,
   ⟨areaIndex (3,6,8),true,(839/6250)⟩, ⟨areaIndex (0,4,6),true,(192881/1000000)⟩, ⟨areaIndex (2,3,4),false,(84877/125000)⟩,
   ⟨areaIndex (1,2,5),true,(246191/500000)⟩, ⟨areaIndex (0,1,9),true,(130759/1000000)⟩, ⟨areaIndex (2,4,5),true,(40123/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 6,2,9, false⟩,[53, 26, 286, 291, 297, 35, 275],⟨areaIndex (2,6,9),true,(104059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[54, 26, 5, 290, 298, 36, 276],⟨areaIndex (2,8,9),true,(118501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[168, 265, 6, 32, 298, 276, 30],⟨areaIndex (3,4,8),true,(93781/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[11, 31, 17, 286, 251, 249],⟨areaIndex (1,4,7),false,(34821/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[181, 218, 26, 287, 12, 239],⟨areaIndex (3,4,7),false,(79459/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,8, true⟩,[7, 276, 52, 288, 23, 314, 306],⟨areaIndex (0,7,8),true,(66263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[8, 277, 53, 289, 17, 280, 11],⟨areaIndex (4,5,7),true,(6867/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[244, 274, 36, 288, 282, 20, 46],⟨areaIndex (7,8,9),true,(72943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[239, 47, 168, 222, 50, 288, 7],⟨areaIndex (2,6,7),true,(8997/40000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[237, 1, 270, 272, 26, 312],⟨areaIndex (0,5,8),true,(153697/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[0, 4, 273],⟨areaIndex (0,5,7),true,(379223/1000000)⟩⟩, .regular ⟨.polynomial 1,[294, 2, 282],⟨areaIndex (2,3,6),true,(16437/40000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(16437/40000)⟩, ⟨areaIndex (0,5,7),true,(379223/1000000)⟩, ⟨areaIndex (0,5,8),true,(153697/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(8997/40000)⟩, ⟨areaIndex (7,8,9),true,(72943/500000)⟩, ⟨areaIndex (4,5,7),true,(6867/50000)⟩,
   ⟨areaIndex (0,7,8),true,(66263/500000)⟩, ⟨areaIndex (3,4,7),false,(79459/250000)⟩, ⟨areaIndex (1,4,7),false,(34821/50000)⟩,
   ⟨areaIndex (3,4,8),true,(93781/500000)⟩, ⟨areaIndex (2,8,9),true,(118501/1000000)⟩, ⟨areaIndex (2,6,9),true,(104059/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 66,[217, 18, 276],⟨areaIndex (3,5,6),true,(407533/1000000)⟩⟩, .regular ⟨.polynomial 53,[277, 276, 16],⟨areaIndex (5,6,7),true,(301883/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[277, 275, 6],⟨areaIndex (5,7,9),true,(165943/500000)⟩⟩, .regular ⟨.polynomial 55,[313, 35, 312, 305, 256],⟨areaIndex (1,2,7),true,(9903/31250)⟩⟩,
   .regular ⟨.polynomial 10,[25, 298, 313, 300, 265],⟨areaIndex (2,5,9),true,(87613/500000)⟩⟩, .regular ⟨.polynomial 56,[315, 292, 314, 31, 32],⟨areaIndex (2,4,9),true,(177627/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[333, 308, 277, 18, 266],⟨areaIndex (0,4,7),true,(215661/500000)⟩⟩, .regular ⟨.polynomial 15,[317, 32, 309, 1, 260],⟨areaIndex (2,4,7),true,(23671/100000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 281, 323, 283, 248],⟨areaIndex (0,5,8),true,(153809/1000000)⟩⟩, .regular ⟨.polynomial 68,[30, 293, 316, 4, 198],⟨areaIndex (1,5,9),true,(534913/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[310, 283, 0, 285, 250],⟨areaIndex (1,5,8),true,(24269/100000)⟩⟩, .regular ⟨.polynomial 21,[307, 284, 6, 228, 254],⟨areaIndex (2,5,8),true,(2113/15625)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(2113/15625)⟩, ⟨areaIndex (1,5,8),true,(24269/100000)⟩, ⟨areaIndex (1,5,9),true,(534913/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(153809/1000000)⟩, ⟨areaIndex (2,4,7),true,(23671/100000)⟩, ⟨areaIndex (0,4,7),true,(215661/500000)⟩,
   ⟨areaIndex (2,4,9),true,(177627/1000000)⟩, ⟨areaIndex (2,5,9),true,(87613/500000)⟩, ⟨areaIndex (1,2,7),true,(9903/31250)⟩,
   ⟨areaIndex (5,7,9),true,(165943/500000)⟩, ⟨areaIndex (5,6,7),true,(301883/1000000)⟩, ⟨areaIndex (3,5,6),true,(407533/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 23,[317, 4, 314, 307, 39],⟨areaIndex (3,4,7),true,(179239/1000000)⟩⟩, .regular ⟨.polynomial 23,[40, 20, 318, 5, 315],⟨areaIndex (2,3,7),false,(189441/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[316, 12, 312, 19, 192],⟨areaIndex (4,6,7),true,(276197/1000000)⟩⟩, .regular ⟨.polynomial 58,[317, 290, 31, 20, 193],⟨areaIndex (4,7,8),true,(116793/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[326, 328, 10, 346, 325, 35, 269],⟨areaIndex (0,2,6),true,(22491/200000)⟩⟩, .regular ⟨.polynomial 30,[14, 327, 304, 321, 12, 319, 270],⟨areaIndex (2,5,7),true,(418631/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[311, 302, 28, 304, 12, 235, 207],⟨areaIndex (4,8,9),true,(118619/1000000)⟩⟩, .regular ⟨.polynomial 61,[329, 23, 13, 35, 328, 3, 272],⟨areaIndex (2,7,8),true,(170613/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[48, 17, 327, 307, 41, 192, 209],⟨areaIndex (1,7,9),true,(78733/250000)⟩⟩, .regular ⟨.polynomial 37,[20, 308, 313, 193, 21, 18, 210],⟨areaIndex (6,7,9),true,(201749/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[18, 327, 317],⟨areaIndex (1,2,3),true,(31431/62500)⟩⟩, .regular ⟨.polynomial 63,[283, 325, 35],⟨areaIndex (1,2,7),false,(19283/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(19283/40000)⟩, ⟨areaIndex (1,2,3),true,(31431/62500)⟩, ⟨areaIndex (6,7,9),true,(201749/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(78733/250000)⟩, ⟨areaIndex (2,7,8),true,(170613/1000000)⟩, ⟨areaIndex (4,8,9),true,(118619/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(418631/1000000)⟩, ⟨areaIndex (0,2,6),true,(22491/200000)⟩, ⟨areaIndex (4,7,8),true,(116793/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(276197/1000000)⟩, ⟨areaIndex (2,3,7),false,(189441/1000000)⟩, ⟨areaIndex (3,4,7),true,(179239/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 63,[284, 20, 326],⟨areaIndex (2,4,7),true,(238853/1000000)⟩⟩, .regular ⟨.polynomial 67,[327, 278, 4],⟨areaIndex (4,7,9),true,(128589/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[321, 6, 308],⟨areaIndex (2,3,8),true,(356613/1000000)⟩⟩, .regular ⟨.polynomial 43,[320, 15, 306],⟨areaIndex (2,4,5),true,(20077/62500)⟩⟩,
   .regular ⟨.polynomial 48,[5],⟨areaIndex (1,2,5),true,(31431/62500)⟩⟩, .regular ⟨.polynomial 50,[1],⟨areaIndex (2,3,4),false,(42423/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,0,4, true⟩,[297, 33, 344, 13, 357, 23],⟨areaIndex (0,4,6),true,(24141/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,3,8, false⟩,[298, 34, 345, 14, 352, 4, 313],⟨areaIndex (3,6,8),true,(134883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,4,5, false⟩,[299, 35, 346, 15, 351, 4, 37],⟨areaIndex (4,5,6),true,(6889/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[299, 42, 185, 354, 362, 338, 335],⟨areaIndex (1,7,8),true,(107409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[299, 251, 25, 355, 348, 317, 32],⟨areaIndex (6,7,8),true,(57943/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,7), 6,2,3, true⟩,[48, 13, 347, 349, 304, 21, 329],⟨areaIndex (2,3,6),false,(570907/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,6),false,(570907/1000000)⟩, ⟨areaIndex (6,7,8),true,(57943/500000)⟩, ⟨areaIndex (1,7,8),true,(107409/500000)⟩,
   ⟨areaIndex (4,5,6),true,(6889/50000)⟩, ⟨areaIndex (3,6,8),true,(134883/1000000)⟩, ⟨areaIndex (0,4,6),true,(24141/125000)⟩,
   ⟨areaIndex (2,3,4),false,(42423/62500)⟩, ⟨areaIndex (1,2,5),true,(31431/62500)⟩, ⟨areaIndex (2,4,5),true,(20077/62500)⟩,
   ⟨areaIndex (2,3,8),true,(356613/1000000)⟩, ⟨areaIndex (4,7,9),true,(128589/1000000)⟩, ⟨areaIndex (2,4,7),true,(238853/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[297, 331, 341, 32, 346, 6],⟨areaIndex (2,4,7),false,(403851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 6,2,9, false⟩,[45, 22, 335, 340, 346, 31, 324],⟨areaIndex (2,6,9),true,(104301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[46, 22, 4, 339, 347, 32, 325],⟨areaIndex (2,8,9),true,(1861/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[217, 314, 5, 28, 347, 325, 26],⟨areaIndex (3,4,8),true,(188457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[10, 27, 15, 335, 300, 298],⟨areaIndex (1,4,7),false,(10878/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[230, 267, 23, 336, 11, 288],⟨areaIndex (3,4,7),false,(314509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[6, 325, 45, 337, 14, 328, 9],⟨areaIndex (4,5,7),true,(137473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[292, 322, 31, 336, 330, 17, 40],⟨areaIndex (7,8,9),true,(7419/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[287, 41, 216, 270, 44, 336, 6],⟨areaIndex (2,6,7),true,(45793/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[286, 318, 26, 324, 355, 16, 354],⟨areaIndex (1,2,8),true,(319803/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[341, 1, 329],⟨areaIndex (2,3,6),true,(82993/200000)⟩⟩, .regular ⟨.polynomial 66,[264, 15, 323],⟨areaIndex (3,5,6),true,(25511/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(25511/62500)⟩, ⟨areaIndex (2,3,6),true,(82993/200000)⟩, ⟨areaIndex (1,2,8),true,(319803/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(45793/200000)⟩, ⟨areaIndex (7,8,9),true,(7419/50000)⟩, ⟨areaIndex (4,5,7),true,(137473/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(314509/1000000)⟩, ⟨areaIndex (1,4,7),false,(10878/15625)⟩, ⟨areaIndex (3,4,8),true,(188457/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(1861/15625)⟩, ⟨areaIndex (2,6,9),true,(104301/1000000)⟩, ⟨areaIndex (2,4,7),false,(403851/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 53,[324, 323, 13],⟨areaIndex (5,6,7),true,(150943/500000)⟩⟩, .regular ⟨.polynomial 54,[324, 322, 5],⟨areaIndex (5,7,9),true,(16719/50000)⟩⟩,
   .regular ⟨.polynomial 55,[360, 29, 359, 352, 303],⟨areaIndex (1,2,7),true,(20099/62500)⟩⟩, .regular ⟨.polynomial 56,[361, 338, 360, 26, 27],⟨areaIndex (2,4,9),true,(89981/500000)⟩⟩,
   .regular ⟨.polynomial 70,[23, 339, 361, 34, 28],⟨areaIndex (2,5,9),true,(177777/1000000)⟩⟩, .regular ⟨.polynomial 57,[380, 355, 324, 16, 313],⟨areaIndex (0,4,7),true,(26963/62500)⟩⟩,
   .regular ⟨.polynomial 15,[364, 28, 356, 2, 307],⟨areaIndex (2,4,7),true,(243239/1000000)⟩⟩, .regular ⟨.polynomial 68,[26, 339, 362, 2, 244],⟨areaIndex (1,5,9),true,(545261/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[356, 329, 0, 331, 296],⟨areaIndex (1,5,8),true,(122367/500000)⟩⟩, .regular ⟨.polynomial 21,[353, 330, 4, 274, 300],⟨areaIndex (2,5,8),true,(135811/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[363, 3, 360, 353, 34],⟨areaIndex (3,4,7),true,(22601/125000)⟩⟩, .regular ⟨.polynomial 23,[35, 17, 364, 4, 361],⟨areaIndex (2,3,7),false,(185873/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(185873/1000000)⟩, ⟨areaIndex (3,4,7),true,(22601/125000)⟩, ⟨areaIndex (2,5,8),true,(135811/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(122367/500000)⟩, ⟨areaIndex (1,5,9),true,(545261/1000000)⟩, ⟨areaIndex (2,4,7),true,(243239/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(26963/62500)⟩, ⟨areaIndex (2,5,9),true,(177777/1000000)⟩, ⟨areaIndex (2,4,9),true,(89981/500000)⟩,
   ⟨areaIndex (1,2,7),true,(20099/62500)⟩, ⟨areaIndex (5,7,9),true,(16719/50000)⟩, ⟨areaIndex (5,6,7),true,(150943/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 25,[362, 11, 358, 17, 238],⟨areaIndex (4,6,7),true,(55243/200000)⟩⟩, .regular ⟨.polynomial 58,[363, 336, 27, 18, 239],⟨areaIndex (4,7,8),true,(116893/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[372, 374, 10, 392, 371, 31, 315],⟨areaIndex (0,2,6),true,(14091/125000)⟩⟩, .regular ⟨.polynomial 30,[13, 373, 350, 367, 10, 365, 316],⟨areaIndex (2,5,7),true,(26413/62500)⟩⟩,
   .regular ⟨.polynomial 71,[366, 25, 38, 18, 43, 357, 317],⟨areaIndex (2,7,8),true,(1391/8000)⟩⟩, .regular ⟨.polynomial 69,[358, 349, 26, 351, 13, 282, 254],⟨areaIndex (4,8,9),true,(23829/200000)⟩⟩,
   .regular ⟨.polynomial 36,[43, 16, 373, 353, 37, 238, 255],⟨areaIndex (1,7,9),true,(321247/1000000)⟩⟩, .regular ⟨.polynomial 37,[19, 354, 359, 239, 20, 17, 256],⟨areaIndex (6,7,9),true,(102217/500000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 373, 363],⟨areaIndex (1,2,3),true,(7931/15625)⟩⟩, .regular ⟨.polynomial 63,[329, 371, 32],⟨areaIndex (1,2,7),false,(240947/500000)⟩⟩,
   .regular ⟨.polynomial 63,[330, 19, 372],⟨areaIndex (2,4,7),true,(243541/1000000)⟩⟩, .regular ⟨.polynomial 67,[373, 324, 4],⟨areaIndex (4,7,9),true,(16863/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(16863/125000)⟩, ⟨areaIndex (2,4,7),true,(243541/1000000)⟩, ⟨areaIndex (1,2,7),false,(240947/500000)⟩,
   ⟨areaIndex (1,2,3),true,(7931/15625)⟩, ⟨areaIndex (6,7,9),true,(102217/500000)⟩, ⟨areaIndex (1,7,9),true,(321247/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(23829/200000)⟩, ⟨areaIndex (2,7,8),true,(1391/8000)⟩, ⟨areaIndex (2,5,7),true,(26413/62500)⟩,
   ⟨areaIndex (0,2,6),true,(14091/125000)⟩, ⟨areaIndex (4,7,8),true,(116893/1000000)⟩, ⟨areaIndex (4,6,7),true,(55243/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 72,[367, 1, 13],⟨areaIndex (2,3,4),true,(517349/1000000)⟩⟩, .regular ⟨.polynomial 65,[368, 8, 355],⟨areaIndex (2,3,8),true,(2879/8000)⟩⟩,
   .regular ⟨.polynomial 43,[367, 16, 353],⟨areaIndex (2,4,5),true,(321811/1000000)⟩⟩, .regular ⟨.polynomial 48,[6],⟨areaIndex (1,2,5),true,(7931/15625)⟩⟩,
   .regular ⟨.polynomial 50,[3],⟨areaIndex (2,4,5),false,(482651/1000000)⟩⟩, .regular ⟨.polynomial 50,[2],⟨areaIndex (2,3,4),false,(678189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,0,4, true⟩,[345, 33, 392, 15, 405, 24],⟨areaIndex (0,4,6),true,(96673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,3,8, false⟩,[346, 34, 393, 16, 400, 5, 361],⟨areaIndex (3,6,8),true,(135401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,4,5, false⟩,[347, 35, 394, 17, 399, 5, 37],⟨areaIndex (4,5,6),true,(68959/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[347, 41, 233, 402, 410, 386, 383],⟨areaIndex (1,7,8),true,(107521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,7), 6,2,3, true⟩,[95, 14, 394, 396, 351, 22, 376],⟨areaIndex (2,3,6),false,(71287/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[344, 378, 388, 32, 393, 5],⟨areaIndex (2,4,7),false,(403427/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(403427/1000000)⟩, ⟨areaIndex (2,3,6),false,(71287/125000)⟩, ⟨areaIndex (1,7,8),true,(107521/500000)⟩,
   ⟨areaIndex (4,5,6),true,(68959/500000)⟩, ⟨areaIndex (3,6,8),true,(135401/1000000)⟩, ⟨areaIndex (0,4,6),true,(96673/500000)⟩,
   ⟨areaIndex (2,3,4),false,(678189/1000000)⟩, ⟨areaIndex (2,4,5),false,(482651/1000000)⟩, ⟨areaIndex (1,2,5),true,(7931/15625)⟩,
   ⟨areaIndex (2,4,5),true,(321811/1000000)⟩, ⟨areaIndex (2,3,8),true,(2879/8000)⟩, ⟨areaIndex (2,3,4),true,(517349/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 6,2,9, false⟩,[43, 23, 382, 387, 393, 32, 371],⟨areaIndex (2,6,9),true,(13077/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[44, 23, 3, 386, 394, 33, 372],⟨areaIndex (2,8,9),true,(119861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[264, 361, 4, 29, 394, 372, 27],⟨areaIndex (3,4,8),true,(189153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[9, 28, 16, 382, 347, 345],⟨areaIndex (1,4,7),false,(695969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[277, 314, 24, 383, 10, 335],⟨areaIndex (3,4,7),false,(311283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[6, 372, 44, 384, 14, 375, 8],⟨areaIndex (4,5,7),true,(137637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[13, 369, 32, 383, 377, 18, 40],⟨areaIndex (7,8,9),true,(151301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[334, 41, 263, 317, 44, 383, 6],⟨areaIndex (2,6,7),true,(231751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[333, 365, 26, 371, 402, 16, 401],⟨areaIndex (1,2,8),true,(321483/1000000)⟩⟩, .regular ⟨.polynomial 1,[388, 1, 376],⟨areaIndex (2,3,6),true,(417751/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[311, 14, 370],⟨areaIndex (3,5,6),true,(204347/500000)⟩⟩, .regular ⟨.polynomial 54,[370, 368, 4],⟨areaIndex (5,7,9),true,(337301/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(337301/1000000)⟩, ⟨areaIndex (3,5,6),true,(204347/500000)⟩, ⟨areaIndex (2,3,6),true,(417751/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(321483/1000000)⟩, ⟨areaIndex (2,6,7),true,(231751/1000000)⟩, ⟨areaIndex (7,8,9),true,(151301/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(137637/1000000)⟩, ⟨areaIndex (3,4,7),false,(311283/1000000)⟩, ⟨areaIndex (1,4,7),false,(695969/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(189153/1000000)⟩, ⟨areaIndex (2,8,9),true,(119861/1000000)⟩, ⟨areaIndex (2,6,9),true,(13077/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 55,[406, 29, 405, 398, 349],⟨areaIndex (1,2,7),true,(326563/1000000)⟩⟩, .regular ⟨.polynomial 56,[407, 384, 406, 26, 27],⟨areaIndex (2,4,9),true,(90467/500000)⟩⟩,
   .regular ⟨.polynomial 70,[22, 385, 407, 34, 28],⟨areaIndex (2,5,9),true,(44879/250000)⟩⟩, .regular ⟨.polynomial 57,[426, 401, 370, 15, 359],⟨areaIndex (0,4,7),true,(43161/100000)⟩⟩,
   .regular ⟨.polynomial 15,[410, 28, 402, 2, 353],⟨areaIndex (2,4,7),true,(31123/125000)⟩⟩, .regular ⟨.polynomial 68,[25, 385, 408, 2, 290],⟨areaIndex (1,5,9),true,(275209/500000)⟩⟩,
   .regular ⟨.polynomial 19,[402, 375, 0, 377, 342],⟨areaIndex (1,5,8),true,(30719/125000)⟩⟩, .regular ⟨.polynomial 21,[399, 376, 4, 320, 346],⟨areaIndex (2,5,8),true,(68103/500000)⟩⟩,
   .regular ⟨.polynomial 23,[409, 3, 406, 399, 34],⟨areaIndex (3,4,7),true,(36397/200000)⟩⟩, .regular ⟨.polynomial 23,[35, 16, 410, 4, 407],⟨areaIndex (2,3,7),false,(182781/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[408, 57, 404, 16, 284],⟨areaIndex (4,6,7),true,(138117/500000)⟩⟩, .regular ⟨.polynomial 58,[409, 382, 25, 17, 285],⟨areaIndex (4,7,8),true,(4679/40000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(4679/40000)⟩, ⟨areaIndex (4,6,7),true,(138117/500000)⟩, ⟨areaIndex (2,3,7),false,(182781/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(36397/200000)⟩, ⟨areaIndex (2,5,8),true,(68103/500000)⟩, ⟨areaIndex (1,5,8),true,(30719/125000)⟩,
   ⟨areaIndex (1,5,9),true,(275209/500000)⟩, ⟨areaIndex (2,4,7),true,(31123/125000)⟩, ⟨areaIndex (0,4,7),true,(43161/100000)⟩,
   ⟨areaIndex (2,5,9),true,(44879/250000)⟩, ⟨areaIndex (2,4,9),true,(90467/500000)⟩, ⟨areaIndex (1,2,7),true,(326563/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 28,[418, 420, 10, 438, 417, 29, 361],⟨areaIndex (0,2,6),true,(112853/1000000)⟩⟩, .regular ⟨.polynomial 30,[13, 419, 396, 413, 10, 411, 362],⟨areaIndex (2,5,7),true,(213141/500000)⟩⟩,
   .regular ⟨.polynomial 71,[412, 24, 38, 17, 43, 403, 363],⟨areaIndex (2,7,8),true,(17769/100000)⟩⟩, .regular ⟨.polynomial 36,[42, 15, 418, 398, 35, 283, 300],⟨areaIndex (1,7,9),true,(162547/500000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 399, 404, 284, 18, 16, 301],⟨areaIndex (6,7,9),true,(10343/50000)⟩⟩, .regular ⟨.polynomial 41,[16, 418, 408],⟨areaIndex (1,2,3),true,(512563/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[374, 416, 30],⟨areaIndex (1,2,7),false,(48147/100000)⟩⟩, .regular ⟨.polynomial 67,[417, 368, 3],⟨areaIndex (4,7,9),true,(138751/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[411, 15, 11],⟨areaIndex (2,3,4),true,(523969/1000000)⟩⟩, .regular ⟨.polynomial 65,[412, 6, 399],⟨areaIndex (2,3,8),true,(36369/100000)⟩⟩,
   .regular ⟨.polynomial 43,[411, 14, 397],⟨areaIndex (2,4,5),true,(161103/500000)⟩⟩, .regular ⟨.polynomial 48,[5],⟨areaIndex (1,2,5),true,(512563/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(512563/1000000)⟩, ⟨areaIndex (2,4,5),true,(161103/500000)⟩, ⟨areaIndex (2,3,8),true,(36369/100000)⟩,
   ⟨areaIndex (2,3,4),true,(523969/1000000)⟩, ⟨areaIndex (4,7,9),true,(138751/1000000)⟩, ⟨areaIndex (1,2,7),false,(48147/100000)⟩,
   ⟨areaIndex (1,2,3),true,(512563/1000000)⟩, ⟨areaIndex (6,7,9),true,(10343/50000)⟩, ⟨areaIndex (1,7,9),true,(162547/500000)⟩,
   ⟨areaIndex (2,7,8),true,(17769/100000)⟩, ⟨areaIndex (2,5,7),true,(213141/500000)⟩, ⟨areaIndex (0,2,6),true,(112853/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 50,[3],⟨areaIndex (2,4,5),false,(476031/1000000)⟩⟩, .regular ⟨.polynomial 50,[2],⟨areaIndex (2,3,4),false,(338897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,0,4, true⟩,[389, 30, 436, 13, 449, 22],⟨areaIndex (0,4,6),true,(193477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,3,8, false⟩,[390, 31, 437, 14, 444, 5, 405],⟨areaIndex (3,6,8),true,(136007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,4,5, false⟩,[391, 32, 438, 15, 443, 5, 34],⟨areaIndex (4,5,6),true,(69011/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[391, 38, 277, 446, 454, 430, 427],⟨areaIndex (1,7,8),true,(43043/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,7), 6,2,3, true⟩,[139, 13, 438, 440, 395, 20, 420],⟨areaIndex (2,3,6),false,(569767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 6,2,9, false⟩,[39, 20, 425, 430, 436, 29, 414],⟨areaIndex (2,6,9),true,(419/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[40, 20, 2, 429, 437, 30, 415],⟨areaIndex (2,8,9),true,(120191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[307, 404, 3, 26, 437, 415, 24],⟨areaIndex (3,4,8),true,(189623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[8, 25, 29, 425, 390, 388],⟨areaIndex (1,4,7),false,(10872/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[9, 26, 30, 426, 9],⟨areaIndex (2,4,7),false,(402809/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(402809/1000000)⟩, ⟨areaIndex (1,4,7),false,(10872/15625)⟩, ⟨areaIndex (3,4,8),true,(189623/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(120191/1000000)⟩, ⟨areaIndex (2,6,9),true,(419/4000)⟩, ⟨areaIndex (2,3,6),false,(569767/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(43043/200000)⟩, ⟨areaIndex (4,5,6),true,(69011/500000)⟩, ⟨areaIndex (3,6,8),true,(136007/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(193477/1000000)⟩, ⟨areaIndex (2,3,4),false,(338897/500000)⟩, ⟨areaIndex (2,4,5),false,(476031/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[321, 358, 22, 427, 10, 379],⟨areaIndex (3,4,7),false,(308367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[6, 416, 41, 428, 14, 419, 8],⟨areaIndex (4,5,7),true,(861/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[13, 413, 30, 427, 421, 18, 38],⟨areaIndex (7,8,9),true,(76909/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[378, 39, 307, 361, 41, 427, 7],⟨areaIndex (2,6,7),true,(46831/200000)⟩⟩,
   .regular ⟨.polynomial 1,[431, 0, 419],⟨areaIndex (2,3,6),true,(84031/200000)⟩⟩, .regular ⟨.polynomial 66,[354, 13, 413],⟨areaIndex (3,5,6),true,(4093/10000)⟩⟩,
   .regular ⟨.polynomial 54,[413, 411, 3],⟨areaIndex (5,7,9),true,(169909/500000)⟩⟩, .regular ⟨.polynomial 55,[449, 27, 448, 441, 392],⟨areaIndex (1,2,7),true,(65919/200000)⟩⟩,
   .regular ⟨.polynomial 56,[450, 427, 449, 39, 25],⟨areaIndex (2,4,9),true,(36429/200000)⟩⟩, .regular ⟨.polynomial 70,[21, 428, 450, 31, 26],⟨areaIndex (2,5,9),true,(36269/200000)⟩⟩,
   .regular ⟨.polynomial 57,[469, 444, 413, 10, 402],⟨areaIndex (0,4,7),true,(86381/200000)⟩⟩, .regular ⟨.polynomial 15,[453, 27, 445, 2, 396],⟨areaIndex (2,4,7),true,(252971/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(252971/1000000)⟩, ⟨areaIndex (0,4,7),true,(86381/200000)⟩, ⟨areaIndex (2,5,9),true,(36269/200000)⟩,
   ⟨areaIndex (2,4,9),true,(36429/200000)⟩, ⟨areaIndex (1,2,7),true,(65919/200000)⟩, ⟨areaIndex (5,7,9),true,(169909/500000)⟩,
   ⟨areaIndex (3,5,6),true,(4093/10000)⟩, ⟨areaIndex (2,3,6),true,(84031/200000)⟩, ⟨areaIndex (2,6,7),true,(46831/200000)⟩,
   ⟨areaIndex (7,8,9),true,(76909/500000)⟩, ⟨areaIndex (4,5,7),true,(861/6250)⟩, ⟨areaIndex (3,4,7),false,(308367/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 68,[24, 428, 451, 2, 333],⟨areaIndex (1,5,9),true,(277939/500000)⟩⟩, .regular ⟨.polynomial 19,[445, 418, 0, 420, 385],⟨areaIndex (1,5,8),true,(246831/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[442, 419, 4, 363, 389],⟨areaIndex (2,5,8),true,(136621/1000000)⟩⟩, .regular ⟨.polynomial 23,[452, 3, 449, 442, 32],⟨areaIndex (3,4,7),true,(36583/200000)⟩⟩,
   .regular ⟨.polynomial 23,[33, 15, 453, 4, 450],⟨areaIndex (2,3,7),false,(90017/500000)⟩⟩, .regular ⟨.polynomial 25,[451, 100, 447, 15, 327],⟨areaIndex (4,6,7),true,(34531/125000)⟩⟩,
   .regular ⟨.polynomial 58,[452, 425, 24, 16, 328],⟨areaIndex (4,7,8),true,(117037/1000000)⟩⟩, .regular ⟨.polynomial 28,[461, 463, 10, 481, 460, 28, 404],⟨areaIndex (0,2,6),true,(22599/200000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 462, 439, 456, 10, 454, 405],⟨areaIndex (2,5,7),true,(107427/250000)⟩⟩, .regular ⟨.polynomial 69,[446, 437, 24, 439, 12, 370, 342],⟨areaIndex (4,8,9),true,(11969/100000)⟩⟩,
   .regular ⟨.polynomial 36,[40, 15, 461, 441, 34, 326, 343],⟨areaIndex (1,7,9),true,(164441/500000)⟩⟩, .regular ⟨.polynomial 37,[17, 442, 447, 327, 18, 16, 344],⟨areaIndex (6,7,9),true,(104491/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (6,7,9),true,(104491/500000)⟩, ⟨areaIndex (1,7,9),true,(164441/500000)⟩, ⟨areaIndex (4,8,9),true,(11969/100000)⟩,
   ⟨areaIndex (2,5,7),true,(107427/250000)⟩, ⟨areaIndex (0,2,6),true,(22599/200000)⟩, ⟨areaIndex (4,7,8),true,(117037/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(34531/125000)⟩, ⟨areaIndex (2,3,7),false,(90017/500000)⟩, ⟨areaIndex (3,4,7),true,(36583/200000)⟩,
   ⟨areaIndex (2,5,8),true,(136621/1000000)⟩, ⟨areaIndex (1,5,8),true,(246831/1000000)⟩, ⟨areaIndex (1,5,9),true,(277939/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 41,[16, 461, 451],⟨areaIndex (1,2,3),true,(103119/200000)⟩⟩, .regular ⟨.polynomial 63,[417, 459, 25],⟨areaIndex (1,2,7),false,(120213/250000)⟩⟩,
   .regular ⟨.polynomial 67,[460, 411, 3],⟨areaIndex (4,7,9),true,(142539/1000000)⟩⟩, .regular ⟨.polynomial 72,[454, 15, 11],⟨areaIndex (2,3,4),true,(264443/500000)⟩⟩,
   .regular ⟨.polynomial 43,[453, 13, 439],⟨areaIndex (2,4,5),true,(322621/1000000)⟩⟩, .regular ⟨.polynomial 48,[4],⟨areaIndex (1,2,5),true,(103119/200000)⟩⟩,
   .regular ⟨.polynomial 50,[2],⟨areaIndex (2,4,5),false,(235557/500000)⟩⟩, .regular ⟨.polynomial 50,[2],⟨areaIndex (2,3,4),false,(677379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,0,4, true⟩,[431, 28, 478, 12, 491, 21],⟨areaIndex (0,4,6),true,(193639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,4,5, false⟩,[432, 29, 479, 13, 484, 4, 31],⟨areaIndex (4,5,6),true,(138123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[432, 36, 318, 487, 495, 471, 468],⟨areaIndex (1,7,8),true,(215333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,7), 6,2,3, true⟩,[180, 11, 479, 481, 436, 18, 461],⟨areaIndex (2,3,6),false,(569297/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,6),false,(569297/1000000)⟩, ⟨areaIndex (1,7,8),true,(215333/1000000)⟩, ⟨areaIndex (4,5,6),true,(138123/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(193639/1000000)⟩, ⟨areaIndex (2,3,4),false,(677379/1000000)⟩, ⟨areaIndex (2,4,5),false,(235557/500000)⟩,
   ⟨areaIndex (1,2,5),true,(103119/200000)⟩, ⟨areaIndex (2,4,5),true,(322621/1000000)⟩, ⟨areaIndex (2,3,4),true,(264443/500000)⟩,
   ⟨areaIndex (4,7,9),true,(142539/1000000)⟩, ⟨areaIndex (1,2,7),false,(120213/250000)⟩, ⟨areaIndex (1,2,3),true,(103119/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 6,2,9, false⟩,[37, 18, 466, 471, 477, 27, 455],⟨areaIndex (2,6,9),true,(52457/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[38, 18, 2, 470, 478, 28, 456],⟨areaIndex (2,8,9),true,(120587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[348, 445, 3, 24, 478, 456, 22],⟨areaIndex (3,4,8),true,(47507/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[7, 23, 27, 466, 431, 429],⟨areaIndex (1,4,7),false,(695663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[8, 24, 28, 467, 8],⟨areaIndex (2,4,7),false,(50183/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[5, 456, 37, 468, 12, 459, 7],⟨areaIndex (4,5,7),true,(68941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[11, 453, 27, 467, 461, 15, 35],⟨areaIndex (7,8,9),true,(156089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[418, 36, 347, 401, 38, 467, 6],⟨areaIndex (2,6,7),true,(118129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[417, 449, 22, 455, 486, 14, 485],⟨areaIndex (1,2,8),true,(162027/500000)⟩⟩, .regular ⟨.polynomial 1,[472, 1, 460],⟨areaIndex (2,3,6),true,(211129/500000)⟩⟩,
   .regular ⟨.polynomial 52,[460, 350, 3],⟨areaIndex (3,8,9),true,(342699/1000000)⟩⟩, .regular ⟨.polynomial 54,[454, 452, 4],⟨areaIndex (5,7,9),true,(342089/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(342089/1000000)⟩, ⟨areaIndex (3,8,9),true,(342699/1000000)⟩, ⟨areaIndex (2,3,6),true,(211129/500000)⟩,
   ⟨areaIndex (1,2,8),true,(162027/500000)⟩, ⟨areaIndex (2,6,7),true,(118129/500000)⟩, ⟨areaIndex (7,8,9),true,(156089/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(68941/500000)⟩, ⟨areaIndex (2,4,7),false,(50183/125000)⟩, ⟨areaIndex (1,4,7),false,(695663/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(47507/250000)⟩, ⟨areaIndex (2,8,9),true,(120587/1000000)⟩, ⟨areaIndex (2,6,9),true,(52457/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 55,[490, 25, 489, 482, 433],⟨areaIndex (1,2,7),true,(166291/500000)⟩⟩, .regular ⟨.polynomial 56,[491, 468, 490, 37, 23],⟨areaIndex (2,4,9),true,(3663/20000)⟩⟩,
   .regular ⟨.polynomial 70,[20, 469, 491, 29, 24],⟨areaIndex (2,5,9),true,(182827/1000000)⟩⟩, .regular ⟨.polynomial 57,[510, 485, 454, 10, 443],⟨areaIndex (0,4,7),true,(216273/500000)⟩⟩,
   .regular ⟨.polynomial 15,[494, 25, 486, 2, 437],⟨areaIndex (2,4,7),true,(1027/4000)⟩⟩, .regular ⟨.polynomial 68,[23, 469, 492, 2, 374],⟨areaIndex (1,5,9),true,(34971/62500)⟩⟩,
   .regular ⟨.polynomial 19,[486, 459, 0, 461, 426],⟨areaIndex (1,5,8),true,(247553/1000000)⟩⟩, .regular ⟨.polynomial 21,[483, 460, 4, 404, 430],⟨areaIndex (2,5,8),true,(68479/500000)⟩⟩,
   .regular ⟨.polynomial 23,[493, 3, 490, 483, 30],⟨areaIndex (3,4,7),true,(183881/1000000)⟩⟩, .regular ⟨.polynomial 25,[491, 140, 487, 15, 367],⟨areaIndex (4,6,7),true,(138131/500000)⟩⟩,
   .regular ⟨.polynomial 58,[492, 465, 23, 16, 368],⟨areaIndex (4,7,8),true,(11709/100000)⟩⟩, .regular ⟨.polynomial 28,[501, 503, 9, 521, 500, 26, 444],⟨areaIndex (0,2,6),true,(56559/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(56559/500000)⟩, ⟨areaIndex (4,7,8),true,(11709/100000)⟩, ⟨areaIndex (4,6,7),true,(138131/500000)⟩,
   ⟨areaIndex (3,4,7),true,(183881/1000000)⟩, ⟨areaIndex (2,5,8),true,(68479/500000)⟩, ⟨areaIndex (1,5,8),true,(247553/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(34971/62500)⟩, ⟨areaIndex (2,4,7),true,(1027/4000)⟩, ⟨areaIndex (0,4,7),true,(216273/500000)⟩,
   ⟨areaIndex (2,5,9),true,(182827/1000000)⟩, ⟨areaIndex (2,4,9),true,(3663/20000)⟩, ⟨areaIndex (1,2,7),true,(166291/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 73,[500, 506, 3, 522, 497, 27, 20],⟨areaIndex (0,3,6),true,(71623/500000)⟩⟩, .regular ⟨.polynomial 30,[13, 503, 480, 497, 10, 495, 446],⟨areaIndex (2,5,7),true,(432667/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[496, 24, 35, 17, 39, 487, 447],⟨areaIndex (2,7,8),true,(91137/500000)⟩⟩, .regular ⟨.polynomial 36,[38, 15, 502, 482, 33, 367, 384],⟨areaIndex (1,7,9),true,(165811/500000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 501, 491],⟨areaIndex (1,2,3),true,(259291/500000)⟩⟩, .regular ⟨.polynomial 63,[457, 499, 24],⟨areaIndex (1,2,7),false,(479507/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[500, 451, 2],⟨areaIndex (4,7,9),true,(145279/1000000)⟩⟩, .regular ⟨.polynomial 72,[494, 14, 10],⟨areaIndex (2,3,4),true,(533631/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[495, 5, 482],⟨areaIndex (2,3,8),true,(184137/500000)⟩⟩, .regular ⟨.polynomial 43,[494, 13, 480],⟨areaIndex (2,4,5),true,(161479/500000)⟩⟩,
   .regular ⟨.polynomial 48,[5],⟨areaIndex (1,2,5),true,(259291/500000)⟩⟩, .regular ⟨.polynomial 50,[3],⟨areaIndex (2,4,5),false,(466369/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(466369/1000000)⟩, ⟨areaIndex (1,2,5),true,(259291/500000)⟩, ⟨areaIndex (2,4,5),true,(161479/500000)⟩,
   ⟨areaIndex (2,3,8),true,(184137/500000)⟩, ⟨areaIndex (2,3,4),true,(533631/1000000)⟩, ⟨areaIndex (4,7,9),true,(145279/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(479507/1000000)⟩, ⟨areaIndex (1,2,3),true,(259291/500000)⟩, ⟨areaIndex (1,7,9),true,(165811/500000)⟩,
   ⟨areaIndex (2,7,8),true,(91137/500000)⟩, ⟨areaIndex (2,5,7),true,(432667/1000000)⟩, ⟨areaIndex (0,3,6),true,(71623/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 50,[2],⟨areaIndex (2,3,4),false,(338521/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,0,4, true⟩,[472, 29, 519, 13, 532, 21],⟨areaIndex (0,4,6),true,(193853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,3,8, false⟩,[473, 30, 520, 14, 527, 5, 488],⟨areaIndex (3,6,8),true,(27347/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[473, 36, 359, 528, 536, 512, 509],⟨areaIndex (1,7,8),true,(107717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 6,2,9, false⟩,[36, 18, 506, 511, 517, 26, 495],⟨areaIndex (2,6,9),true,(105051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[37, 18, 1, 510, 518, 27, 496],⟨areaIndex (2,8,9),true,(120917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[388, 485, 2, 23, 518, 496, 21],⟨areaIndex (3,4,8),true,(95203/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[6, 22, 26, 506, 471, 469],⟨areaIndex (1,4,7),false,(86941/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[7, 23, 27, 507, 7],⟨areaIndex (2,4,7),false,(400161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 492, 25, 506, 500, 14, 33],⟨areaIndex (7,8,9),true,(19753/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[457, 34, 386, 440, 36, 506, 5],⟨areaIndex (2,6,7),true,(238137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,6, true⟩,[458, 488, 36, 432, 37, 507, 6],⟨areaIndex (2,6,8),true,(134289/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(134289/1000000)⟩, ⟨areaIndex (2,6,7),true,(238137/1000000)⟩, ⟨areaIndex (7,8,9),true,(19753/125000)⟩,
   ⟨areaIndex (2,4,7),false,(400161/1000000)⟩, ⟨areaIndex (1,4,7),false,(86941/125000)⟩, ⟨areaIndex (3,4,8),true,(95203/500000)⟩,
   ⟨areaIndex (2,8,9),true,(120917/1000000)⟩, ⟨areaIndex (2,6,9),true,(105051/1000000)⟩, ⟨areaIndex (1,7,8),true,(107717/500000)⟩,
   ⟨areaIndex (3,6,8),true,(27347/200000)⟩, ⟨areaIndex (0,4,6),true,(193853/1000000)⟩, ⟨areaIndex (2,3,4),false,(338521/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 1,[511, 1, 499],⟨areaIndex (2,3,6),true,(424137/1000000)⟩⟩, .regular ⟨.polynomial 66,[434, 10, 493],⟨areaIndex (3,5,6),true,(102507/250000)⟩⟩,
   .regular ⟨.polynomial 54,[493, 491, 4],⟨areaIndex (5,7,9),true,(43003/125000)⟩⟩, .regular ⟨.polynomial 55,[529, 23, 528, 521, 472],⟨areaIndex (1,2,7),true,(167371/500000)⟩⟩,
   .regular ⟨.polynomial 56,[530, 507, 529, 35, 22],⟨areaIndex (2,4,9),true,(184397/1000000)⟩⟩, .regular ⟨.polynomial 70,[18, 508, 530, 27, 23],⟨areaIndex (2,5,9),true,(184493/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[549, 524, 493, 9, 482],⟨areaIndex (0,4,7),true,(216583/500000)⟩⟩, .regular ⟨.polynomial 15,[533, 24, 525, 2, 476],⟨areaIndex (2,4,7),true,(259893/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[21, 508, 531, 2, 413],⟨areaIndex (1,5,9),true,(22533/40000)⟩⟩, .regular ⟨.polynomial 19,[525, 498, 0, 500, 465],⟨areaIndex (1,5,8),true,(248301/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[522, 499, 4, 443, 469],⟨areaIndex (2,5,8),true,(17167/125000)⟩⟩, .regular ⟨.polynomial 23,[532, 3, 529, 522, 29],⟨areaIndex (3,4,7),true,(92503/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(92503/500000)⟩, ⟨areaIndex (2,5,8),true,(17167/125000)⟩, ⟨areaIndex (1,5,8),true,(248301/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(22533/40000)⟩, ⟨areaIndex (2,4,7),true,(259893/1000000)⟩, ⟨areaIndex (0,4,7),true,(216583/500000)⟩,
   ⟨areaIndex (2,5,9),true,(184493/1000000)⟩, ⟨areaIndex (2,4,9),true,(184397/1000000)⟩, ⟨areaIndex (1,2,7),true,(167371/500000)⟩,
   ⟨areaIndex (5,7,9),true,(43003/125000)⟩, ⟨areaIndex (3,5,6),true,(102507/250000)⟩, ⟨areaIndex (2,3,6),true,(424137/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 74,[12, 548, 18, 35, 19, 549, 497],⟨areaIndex (6,8,9),true,(142721/1000000)⟩⟩, .regular ⟨.polynomial 28,[539, 541, 8, 559, 538, 23, 482],⟨areaIndex (0,2,6),true,(113273/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[538, 544, 2, 560, 535, 24, 18],⟨areaIndex (0,3,6),true,(143453/1000000)⟩⟩, .regular ⟨.polynomial 37,[13, 518, 523, 403, 14, 12, 420],⟨areaIndex (6,7,9),true,(42503/200000)⟩⟩,
   .regular ⟨.polynomial 75,[562, 1, 538],⟨areaIndex (0,1,3),true,(329453/1000000)⟩⟩, .regular ⟨.polynomial 40,[547, 545, 1],⟨areaIndex (0,7,9),true,(79703/200000)⟩⟩,
   .regular ⟨.polynomial 76,[547, 546, 5],⟨areaIndex (0,8,9),true,(328721/1000000)⟩⟩, .regular ⟨.polynomial 41,[15, 540, 530],⟨areaIndex (1,2,3),true,(260371/500000)⟩⟩,
   .regular ⟨.polynomial 43,[529, 9, 515],⟨areaIndex (2,4,5),true,(40417/125000)⟩⟩, .regular ⟨.polynomial 50,[0],⟨areaIndex (2,3,4),false,(84583/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,0,4, true⟩,[505, 23, 552, 8, 565, 15],⟨areaIndex (0,4,6),true,(24261/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[505, 28, 391, 560, 568, 544, 541],⟨areaIndex (1,7,8),true,(26941/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(26941/125000)⟩, ⟨areaIndex (0,4,6),true,(24261/125000)⟩, ⟨areaIndex (2,3,4),false,(84583/125000)⟩,
   ⟨areaIndex (2,4,5),true,(40417/125000)⟩, ⟨areaIndex (1,2,3),true,(260371/500000)⟩, ⟨areaIndex (0,8,9),true,(328721/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(79703/200000)⟩, ⟨areaIndex (0,1,3),true,(329453/1000000)⟩, ⟨areaIndex (6,7,9),true,(42503/200000)⟩,
   ⟨areaIndex (0,3,6),true,(143453/1000000)⟩, ⟨areaIndex (0,2,6),true,(113273/1000000)⟩, ⟨areaIndex (6,8,9),true,(142721/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[418, 515, 0, 14, 548, 526, 12],⟨areaIndex (3,4,8),true,(190837/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(190837/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(329453/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,6),true,(113273/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,4,6),true,(24261/125000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(79703/200000)⟩, ⟨areaIndex (0,8,9),true,(328721/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(260371/500000)⟩, ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(248301/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(84583/125000)⟩, ⟨areaIndex (2,3,6),true,(424137/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(40417/125000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(190837/1000000)⟩, ⟨areaIndex (5,7,9),true,(43003/125000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmllmpmmStage0
