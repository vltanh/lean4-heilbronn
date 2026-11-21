module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((6061/31250),(145153/250000)), ((115377/1000000),(293631/1000000)), ((93/250),(881577/1000000)), ((210259/500000),(907/1000)), ((115377/1000000),(293631/1000000)), ((30667/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((531613/1000000),(435539/500000)), ((54667/200000),(374469/500000)), ((27517/100000),(598707/1000000)), ((217497/500000),(739703/1000000)), ((71/100),(1)), ((60689/500000),(65161/125000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (5,7,9) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(146773568629/250000000000)⟩, ⟨areaIndex (3,5,9),false,(50787/62500)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (2,8,9),false,(6437622513/12500000000)⟩, ⟨areaIndex (2,4,9),false,(95221811303/125000000000)⟩, ⟨areaIndex (2,3,9),false,(61671327/125000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(860757061/1000000000)⟩, ⟨areaIndex (1,4,5),false,(293631/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(989269939/1000000000)⟩, ⟨areaIndex (1,3,4),false,(884623/1000000)⟩, ⟨areaIndex (0,3,5),false,(25189/31250)⟩,
   ⟨areaIndex (0,1,5),false,(7396271259/31250000000)⟩, ⟨areaIndex (0,1,4),false,(293631/1000000)⟩, ⟨areaIndex (0,1,3),false,(169112408707/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(115377/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,5,9),true,(145508052989/500000000000)⟩, ⟨areaIndex (1,4,9),true,(416369/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(115377/1000000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(706369/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(80887591293/250000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(55750401681/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(58197971903/500000000000)⟩, ⟨areaIndex (0,1,7),true,(112266376967/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(115377/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (146773568629/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (50787/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (6437622513/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (95221811303/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (61671327/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (860757061/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (293631/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989269939/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (884623/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (25189/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (7396271259/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (293631/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (169112408707/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (115377/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (145508052989/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (416369/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (115377/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (706369/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (80887591293/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (55750401681/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (58197971903/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (112266376967/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (115377/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 0 2 4 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 2 4 5 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 2 4 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 1 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 9 1 3 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 9 0 1 3 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,1,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,4,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((620711683/628000000),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((439311/500000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((439311/500000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,2,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,5,7) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,4,9) 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 4 3 5 7 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 4 8 1 2 3 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 4 9 2 3 7 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 5 7 0 2 4 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 8 2 3 4 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,4,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,3,5,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (3,7,8,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (5,7,8,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (0,3,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,3,5) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 3 2 4 5 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (1,4,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (2,4,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (2,5,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((-1),[(2,4,9),(4,5,9)]), ((1023/1000),[(2,4,9)]), ((-1023/1000),[(2,5,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation56 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 0 3 1 4 7 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 0 3 2 4 7 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 7 9 0 2 3 5

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,3,7,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,5,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def terms62 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation63 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 4 8 0 1 2 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (2,5,7,9)

def clause66 : Clause := [(relation66.index facts false).getD []]

def terms67 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms68 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation69 : Relation := .fan (1,5,7) 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 5 7 1 2 4 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (1,3,5,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (1,3,5) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (2,3,8) 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 5 7 2 3 4 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (3,5,8,9)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (1,3,5,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (1,3,5) 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def terms80 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   clause62_holds S hs,
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   clause67_holds S hbox hs,
   clause68_holds S hs,
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   clause80_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[61, 55, 44],⟨areaIndex (0,1,3),true,(149133/500000)⟩⟩, .regular ⟨.polynomial 1,[65, 54, 63, 60, 14],⟨areaIndex (0,2,5),true,(20017/200000)⟩⟩,
   .regular ⟨.polynomial 2,[66, 48, 65, 50, 16],⟨areaIndex (1,2,4),true,(4519/40000)⟩⟩, .regular ⟨.polynomial 3,[67, 48, 65, 51, 17],⟨areaIndex (1,2,5),true,(54099/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 38, 51, 42, 8],⟨areaIndex (1,2,3),true,(49259/500000)⟩⟩, .regular ⟨.polynomial 5,[62, 49, 60, 51, 19],⟨areaIndex (3,4,7),true,(28319/200000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 50, 61, 51, 20],⟨areaIndex (3,5,7),true,(13377/100000)⟩⟩, .regular ⟨.polynomial 7,[2, 34, 52, 41, 13],⟨areaIndex (1,3,9),true,(34419/250000)⟩⟩,
   .regular ⟨.polynomial 8,[70, 30, 61, 47, 16],⟨areaIndex (0,5,9),true,(180537/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 25, 36, 27, 9],⟨areaIndex (3,5,8),true,(32781/250000)⟩⟩,
   .regular ⟨.polynomial 10,[69, 54, 42, 9, 62, 5, 20],⟨areaIndex (0,2,7),true,(29717/200000)⟩⟩, .regular ⟨.polynomial 11,[44, 54, 34, 6, 42, 56, 21],⟨areaIndex (2,5,8),true,(23941/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(23941/200000)⟩, ⟨areaIndex (0,2,7),true,(29717/200000)⟩, ⟨areaIndex (3,5,8),true,(32781/250000)⟩,
   ⟨areaIndex (0,5,9),true,(180537/1000000)⟩, ⟨areaIndex (1,3,9),true,(34419/250000)⟩, ⟨areaIndex (3,5,7),true,(13377/100000)⟩,
   ⟨areaIndex (3,4,7),true,(28319/200000)⟩, ⟨areaIndex (1,2,3),true,(49259/500000)⟩, ⟨areaIndex (1,2,5),true,(54099/500000)⟩,
   ⟨areaIndex (1,2,4),true,(4519/40000)⟩, ⟨areaIndex (0,2,5),true,(20017/200000)⟩, ⟨areaIndex (0,1,3),true,(149133/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 4, 31, 7, 42, 55, 22],⟨areaIndex (2,8,9),true,(14103/125000)⟩⟩, .regular ⟨.polynomial 13,[58, 44, 3, 10, 56, 46, 20],⟨areaIndex (1,5,8),true,(12959/100000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 33, 40, 54, 57, 34, 16],⟨areaIndex (1,7,8),true,(21129/200000)⟩⟩, .regular ⟨.polynomial 15,[14, 32, 59, 6, 70, 54, 16],⟨areaIndex (0,1,7),true,(19547/125000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 71, 60],⟨areaIndex (0,1,3),true,(42797/125000)⟩⟩, .regular ⟨.polynomial 17,[6, 72, 53],⟨areaIndex (0,2,3),true,(66917/200000)⟩⟩,
   .regular ⟨.polynomial 18,[72, 68, 8],⟨areaIndex (0,3,5),true,(79281/250000)⟩⟩, .regular ⟨.polynomial 19,[63, 4, 45],⟨areaIndex (1,3,8),true,(58329/200000)⟩⟩,
   .regular ⟨.polynomial 20,[51, 7, 39],⟨areaIndex (2,4,9),true,(37353/125000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (0,3,4),false,(82203/125000)⟩⟩,
   .regular ⟨.polynomial 22,[44],⟨areaIndex (2,5,9),false,(141879/200000)⟩⟩, .regular ⟨.polynomial 23,[45],⟨areaIndex (3,4,9),false,(299811/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(299811/500000)⟩, ⟨areaIndex (2,5,9),false,(141879/200000)⟩, ⟨areaIndex (0,3,4),false,(82203/125000)⟩,
   ⟨areaIndex (2,4,9),true,(37353/125000)⟩, ⟨areaIndex (1,3,8),true,(58329/200000)⟩, ⟨areaIndex (0,3,5),true,(79281/250000)⟩,
   ⟨areaIndex (0,2,3),true,(66917/200000)⟩, ⟨areaIndex (0,1,3),true,(42797/125000)⟩, ⟨areaIndex (0,1,7),true,(19547/125000)⟩,
   ⟨areaIndex (1,7,8),true,(21129/200000)⟩, ⟨areaIndex (1,5,8),true,(12959/100000)⟩, ⟨areaIndex (2,8,9),true,(14103/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[52],⟨areaIndex (3,5,9),false,(392811/500000)⟩⟩, .regular ⟨.polynomial 24,[52],⟨areaIndex (3,4,5),false,(92311/500000)⟩⟩,
   .regular ⟨.polynomial 25,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[41, 71, 82, 11, 39, 38],⟨areaIndex (0,5,7),false,(616953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[42, 72, 83, 12, 90, 37],⟨areaIndex (1,5,7),false,(70447/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[43, 73, 84, 13, 88, 26, 36],⟨areaIndex (2,4,7),false,(577889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[44, 74, 85, 14, 28, 26, 3],⟨areaIndex (2,5,7),false,(157243/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[45, 75, 86, 15, 12, 76],⟨areaIndex (3,5,7),true,(139011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[46, 76, 87, 16, 23, 71, 7],⟨areaIndex (5,7,9),false,(252387/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[5, 51, 82, 83, 90, 61, 27],⟨areaIndex (3,4,8),true,(67539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[44, 0, 75, 14, 81, 68, 13],⟨areaIndex (2,8,9),true,(20107/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[45, 1, 76, 15, 43, 9],⟨areaIndex (4,5,8),false,(92683/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(92683/500000)⟩, ⟨areaIndex (2,8,9),true,(20107/125000)⟩, ⟨areaIndex (3,4,8),true,(67539/500000)⟩,
   ⟨areaIndex (5,7,9),false,(252387/500000)⟩, ⟨areaIndex (3,5,7),true,(139011/1000000)⟩, ⟨areaIndex (2,5,7),false,(157243/250000)⟩,
   ⟨areaIndex (2,4,7),false,(577889/1000000)⟩, ⟨areaIndex (1,5,7),false,(70447/100000)⟩, ⟨areaIndex (0,5,7),false,(616953/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,4,5),false,(92311/500000)⟩, ⟨areaIndex (3,5,9),false,(392811/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 54, 21, 22, 82, 64, 30],⟨areaIndex (3,4,8),true,(2858/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[44, 0, 68, 72, 33, 82, 79],⟨areaIndex (1,5,8),true,(173817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[45, 1, 69, 73, 43, 14],⟨areaIndex (3,8,9),false,(256129/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[9, 60, 68, 70, 37, 92, 90],⟨areaIndex (0,5,8),true,(124073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 58, 69, 28, 78, 68, 34],⟨areaIndex (3,4,8),true,(23889/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[16, 58, 66, 9, 24, 103, 101],⟨areaIndex (0,1,7),true,(185701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[17, 59, 67, 10, 24, 40, 100],⟨areaIndex (0,2,7),true,(179633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[18, 59, 67, 33, 25, 41, 101],⟨areaIndex (0,2,8),true,(62057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[5, 59, 69, 70, 34, 71],⟨areaIndex (3,5,7),true,(749/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[6, 60, 70, 71, 73, 68, 67],⟨areaIndex (4,5,7),true,(7923/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[13, 61, 62, 64, 1, 73],⟨areaIndex (3,5,8),true,(77731/500000)⟩⟩, .regular ⟨.polynomial 0,[5, 102, 91],⟨areaIndex (0,1,3),true,(371701/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(371701/1000000)⟩, ⟨areaIndex (3,5,8),true,(77731/500000)⟩, ⟨areaIndex (4,5,7),true,(7923/62500)⟩,
   ⟨areaIndex (3,5,7),true,(749/5000)⟩, ⟨areaIndex (0,2,8),true,(62057/500000)⟩, ⟨areaIndex (0,2,7),true,(179633/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(185701/1000000)⟩, ⟨areaIndex (3,4,8),true,(23889/125000)⟩, ⟨areaIndex (0,5,8),true,(124073/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(256129/500000)⟩, ⟨areaIndex (1,5,8),true,(173817/1000000)⟩, ⟨areaIndex (3,4,8),true,(2858/15625)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[5, 103, 84],⟨areaIndex (0,2,3),true,(365633/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 98, 67],⟨areaIndex (0,5,7),true,(310073/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[81, 15, 69],⟨areaIndex (2,4,9),true,(43357/125000)⟩⟩, .regular ⟨.polynomial 2,[115, 97, 114, 46, 65],⟨areaIndex (1,2,4),true,(28479/250000)⟩⟩,
   .regular ⟨.polynomial 3,[116, 97, 114, 47, 66],⟨areaIndex (1,2,5),true,(108957/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 87, 100, 90, 30],⟨areaIndex (1,2,3),true,(21053/200000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 79, 81, 80, 15],⟨areaIndex (3,5,7),true,(154219/1000000)⟩⟩, .regular ⟨.polynomial 31,[114, 83, 108, 93, 33],⟨areaIndex (2,4,5),true,(1621/12500)⟩⟩,
   .regular ⟨.polynomial 32,[77, 72, 75, 74, 20],⟨areaIndex (7,8,9),true,(46659/500000)⟩⟩, .regular ⟨.polynomial 11,[1, 37, 80, 3, 88, 102, 67],⟨areaIndex (2,5,8),true,(126779/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 89, 76, 96, 84, 2, 28],⟨areaIndex (3,5,8),true,(157373/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 82, 104, 90, 6, 18, 32],⟨areaIndex (1,4,8),true,(104911/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(104911/1000000)⟩, ⟨areaIndex (3,5,8),true,(157373/1000000)⟩, ⟨areaIndex (2,5,8),true,(126779/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(46659/500000)⟩, ⟨areaIndex (2,4,5),true,(1621/12500)⟩, ⟨areaIndex (3,5,7),true,(154219/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(21053/200000)⟩, ⟨areaIndex (1,2,5),true,(108957/1000000)⟩, ⟨areaIndex (1,2,4),true,(28479/250000)⟩,
   ⟨areaIndex (2,4,9),true,(43357/125000)⟩, ⟨areaIndex (0,5,7),true,(310073/1000000)⟩, ⟨areaIndex (0,2,3),true,(365633/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 14,[104, 79, 86, 100, 40, 80, 36],⟨areaIndex (1,7,8),true,(24847/200000)⟩⟩, .regular ⟨.polynomial 35,[97, 80, 87, 10, 96, 81, 37],⟨areaIndex (2,7,8),true,(27873/250000)⟩⟩,
   .regular ⟨.polynomial 36,[121, 80, 93, 12, 18, 16, 31],⟨areaIndex (0,4,8),true,(20767/200000)⟩⟩, .regular ⟨.polynomial 15,[15, 80, 107, 54, 118, 102, 38],⟨areaIndex (0,1,7),true,(11739/62500)⟩⟩,
   .regular ⟨.polynomial 37,[102, 82, 92, 2, 8, 90, 37],⟨areaIndex (4,7,8),true,(5993/62500)⟩⟩, .regular ⟨.polynomial 16,[1, 120, 109],⟨areaIndex (0,1,3),true,(5841/15625)⟩⟩,
   .regular ⟨.polynomial 38,[120, 3, 25],⟨areaIndex (0,3,4),true,(387947/1000000)⟩⟩, .regular ⟨.polynomial 18,[121, 27, 8],⟨areaIndex (0,3,5),true,(187223/500000)⟩⟩,
   .regular ⟨.polynomial 19,[112, 7, 94],⟨areaIndex (1,3,8),true,(62047/200000)⟩⟩, .regular ⟨.polynomial 39,[42, 74, 96],⟨areaIndex (2,5,9),false,(706371/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[106, 8, 96],⟨areaIndex (2,3,8),true,(74373/250000)⟩⟩, .regular ⟨.polynomial 41,[97, 96, 14],⟨areaIndex (3,8,9),true,(139659/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(139659/500000)⟩, ⟨areaIndex (2,3,8),true,(74373/250000)⟩, ⟨areaIndex (2,5,9),false,(706371/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(62047/200000)⟩, ⟨areaIndex (0,3,5),true,(187223/500000)⟩, ⟨areaIndex (0,3,4),true,(387947/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(5841/15625)⟩, ⟨areaIndex (4,7,8),true,(5993/62500)⟩, ⟨areaIndex (0,1,7),true,(11739/62500)⟩,
   ⟨areaIndex (0,4,8),true,(20767/200000)⟩, ⟨areaIndex (2,7,8),true,(27873/250000)⟩, ⟨areaIndex (1,7,8),true,(24847/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[90, 88, 15],⟨areaIndex (5,7,9),true,(139659/500000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (0,1,3),false,(612053/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[8],⟨areaIndex (0,3,4),false,(9784/15625)⟩⟩, .support 43 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [25, 44] ⟨areaIndex (0,2,5),true,(11943/100000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[2, 120, 131, 12, 138, 85],⟨areaIndex (1,5,7),false,(134901/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[3, 121, 132, 13, 136, 25, 84],⟨areaIndex (2,4,7),false,(34249/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[4, 122, 133, 14, 2, 25, 51],⟨areaIndex (2,5,7),false,(119333/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 123, 134, 15, 12, 125],⟨areaIndex (3,4,7),true,(83139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 124, 135, 16, 12, 125],⟨areaIndex (3,5,7),true,(162347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[7, 125, 136, 17, 72, 120, 56],⟨areaIndex (5,7,9),false,(59403/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[92, 41, 22, 13, 129, 116, 31],⟨areaIndex (2,8,9),true,(91013/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[93, 42, 23, 14, 91, 57],⟨areaIndex (4,5,8),false,(2777/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(2777/15625)⟩, ⟨areaIndex (2,8,9),true,(91013/500000)⟩, ⟨areaIndex (5,7,9),false,(59403/125000)⟩,
   ⟨areaIndex (3,5,7),true,(162347/1000000)⟩, ⟨areaIndex (3,4,7),true,(83139/500000)⟩, ⟨areaIndex (2,5,7),false,(119333/200000)⟩,
   ⟨areaIndex (2,4,7),false,(34249/62500)⟩, ⟨areaIndex (1,5,7),false,(134901/200000)⟩, ⟨areaIndex (0,2,5),true,(11943/100000)⟩,
   ⟨areaIndex (0,3,4),false,(9784/15625)⟩, ⟨areaIndex (0,1,3),false,(612053/1000000)⟩, ⟨areaIndex (5,7,9),true,(139659/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 102, 23, 46, 130, 112, 4],⟨areaIndex (3,4,8),true,(98227/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[92, 0, 116, 14, 90, 61],⟨areaIndex (3,8,9),false,(510587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[8, 21, 24, 117, 10, 139, 36],⟨areaIndex (0,5,8),true,(2101/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 105, 25, 29, 125, 115, 7],⟨areaIndex (3,4,8),true,(40449/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[63, 15, 113, 7, 22, 150, 148],⟨areaIndex (0,1,7),true,(98839/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[64, 16, 114, 8, 40, 13, 147],⟨areaIndex (0,2,7),true,(193059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[65, 106, 18, 31, 41, 14, 148],⟨areaIndex (0,2,8),true,(13467/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[5, 34, 116, 117, 96, 94],⟨areaIndex (2,7,9),false,(1669/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[6, 35, 117, 118, 120, 115, 114],⟨areaIndex (4,5,7),true,(63439/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,9, true⟩,[11, 36, 109, 111, 23, 1],⟨areaIndex (2,8,9),false,(511557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[12, 37, 110, 112, 13, 121],⟨areaIndex (3,5,8),true,(5237/31250)⟩⟩, .regular ⟨.polynomial 44,[121, 30],⟨areaIndex (2,3,4),true,(347869/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(347869/500000)⟩, ⟨areaIndex (3,5,8),true,(5237/31250)⟩, ⟨areaIndex (2,8,9),false,(511557/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(63439/500000)⟩, ⟨areaIndex (2,7,9),false,(1669/4000)⟩, ⟨areaIndex (0,2,8),true,(13467/100000)⟩,
   ⟨areaIndex (0,2,7),true,(193059/1000000)⟩, ⟨areaIndex (0,1,7),true,(98839/500000)⟩, ⟨areaIndex (3,4,8),true,(40449/200000)⟩,
   ⟨areaIndex (0,5,8),true,(2101/15625)⟩, ⟨areaIndex (3,8,9),false,(510587/1000000)⟩, ⟨areaIndex (3,4,8),true,(98227/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 0,[7, 151, 140],⟨areaIndex (0,1,3),true,(191839/500000)⟩⟩, .regular ⟨.polynomial 26,[7, 152, 133],⟨areaIndex (0,2,3),true,(379059/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[152, 35, 10],⟨areaIndex (0,3,4),true,(9977/25000)⟩⟩, .regular ⟨.polynomial 46,[153, 12, 4],⟨areaIndex (0,3,5),true,(49381/125000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 149, 118],⟨areaIndex (0,5,7),true,(20029/62500)⟩⟩, .regular ⟨.polynomial 28,[132, 18, 120],⟨areaIndex (2,4,9),true,(184013/500000)⟩⟩,
   .regular ⟨.polynomial 2,[166, 148, 165, 48, 28],⟨areaIndex (1,2,4),true,(63587/500000)⟩⟩, .regular ⟨.polynomial 3,[167, 148, 165, 49, 29],⟨areaIndex (1,2,5),true,(60723/500000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 138, 151, 141, 34],⟨areaIndex (1,2,3),true,(671/6250)⟩⟩, .regular ⟨.polynomial 5,[6, 149, 160, 151, 31],⟨areaIndex (3,4,7),true,(16797/100000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 150, 161, 151, 32],⟨areaIndex (3,5,7),true,(82739/500000)⟩⟩, .regular ⟨.polynomial 47,[2, 1, 151, 11, 117],⟨areaIndex (2,3,7),true,(93527/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(93527/1000000)⟩, ⟨areaIndex (3,5,7),true,(82739/500000)⟩, ⟨areaIndex (3,4,7),true,(16797/100000)⟩,
   ⟨areaIndex (1,2,3),true,(671/6250)⟩, ⟨areaIndex (1,2,5),true,(60723/500000)⟩, ⟨areaIndex (1,2,4),true,(63587/500000)⟩,
   ⟨areaIndex (2,4,9),true,(184013/500000)⟩, ⟨areaIndex (0,5,7),true,(20029/62500)⟩, ⟨areaIndex (0,3,5),true,(49381/125000)⟩,
   ⟨areaIndex (0,3,4),true,(9977/25000)⟩, ⟨areaIndex (0,2,3),true,(379059/1000000)⟩, ⟨areaIndex (0,1,3),true,(191839/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 48,[12, 135, 113, 82, 81],⟨areaIndex (3,4,9),true,(107981/250000)⟩⟩, .regular ⟨.polynomial 49,[172, 137, 162, 155, 34],⟨areaIndex (1,4,5),true,(61023/500000)⟩⟩,
   .regular ⟨.polynomial 31,[169, 138, 163, 14, 35],⟨areaIndex (2,4,5),true,(136451/1000000)⟩⟩, .regular ⟨.polynomial 50,[173, 138, 11, 150, 120],⟨areaIndex (0,5,9),true,(90727/500000)⟩⟩,
   .regular ⟨.polynomial 32,[47, 128, 131, 130, 28],⟨areaIndex (7,8,9),true,(98839/1000000)⟩⟩, .regular ⟨.polynomial 51,[2, 167, 136, 15, 144, 13, 38],⟨areaIndex (2,5,8),true,(33809/250000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 145, 132, 18, 140, 3, 36],⟨areaIndex (3,5,8),true,(169317/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 138, 160, 146, 11, 27, 88],⟨areaIndex (1,4,8),true,(1707/15625)⟩⟩,
   .regular ⟨.polynomial 14,[160, 135, 142, 156, 47, 136, 92],⟨areaIndex (1,7,8),true,(63559/500000)⟩⟩, .regular ⟨.polynomial 35,[9, 136, 143, 15, 46, 137, 93],⟨areaIndex (2,7,8),true,(58863/500000)⟩⟩,
   .regular ⟨.polynomial 36,[177, 136, 149, 17, 27, 25, 39],⟨areaIndex (0,4,8),true,(1771/15625)⟩⟩, .regular ⟨.polynomial 37,[23, 137, 147, 1, 8, 145, 92],⟨areaIndex (4,7,8),true,(487/5000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(487/5000)⟩, ⟨areaIndex (0,4,8),true,(1771/15625)⟩, ⟨areaIndex (2,7,8),true,(58863/500000)⟩,
   ⟨areaIndex (1,7,8),true,(63559/500000)⟩, ⟨areaIndex (1,4,8),true,(1707/15625)⟩, ⟨areaIndex (3,5,8),true,(169317/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(33809/250000)⟩, ⟨areaIndex (7,8,9),true,(98839/1000000)⟩, ⟨areaIndex (0,5,9),true,(90727/500000)⟩,
   ⟨areaIndex (2,4,5),true,(136451/1000000)⟩, ⟨areaIndex (1,4,5),true,(61023/500000)⟩, ⟨areaIndex (3,4,9),true,(107981/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 17,[30, 175, 12],⟨areaIndex (0,2,3),true,(189793/500000)⟩⟩, .regular ⟨.polynomial 38,[175, 2, 33],⟨areaIndex (0,3,4),true,(408589/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[176, 35, 7],⟨areaIndex (0,3,5),true,(396781/1000000)⟩⟩, .regular ⟨.polynomial 19,[167, 6, 149],⟨areaIndex (1,3,8),true,(156559/500000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 7, 4],⟨areaIndex (1,4,7),true,(166883/500000)⟩⟩, .regular ⟨.polynomial 40,[17, 7, 151],⟨areaIndex (2,3,8),true,(304253/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[157, 8, 6],⟨areaIndex (2,4,7),true,(154063/500000)⟩⟩, .regular ⟨.polynomial 54,[13, 9, 145],⟨areaIndex (2,5,7),true,(172981/500000)⟩⟩,
   .regular ⟨.polynomial 41,[154, 153, 15],⟨areaIndex (3,8,9),true,(284839/1000000)⟩⟩, .regular ⟨.polynomial 42,[147, 145, 16],⟨areaIndex (5,7,9),true,(284839/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[8],⟨areaIndex (0,1,3),false,(591411/1000000)⟩⟩, .regular ⟨.polynomial 21,[34],⟨areaIndex (0,3,4),false,(308161/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(308161/500000)⟩, ⟨areaIndex (0,1,3),false,(591411/1000000)⟩, ⟨areaIndex (5,7,9),true,(284839/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(284839/1000000)⟩, ⟨areaIndex (2,5,7),true,(172981/500000)⟩, ⟨areaIndex (2,4,7),true,(154063/500000)⟩,
   ⟨areaIndex (2,3,8),true,(304253/1000000)⟩, ⟨areaIndex (1,4,7),true,(166883/500000)⟩, ⟨areaIndex (1,3,8),true,(156559/500000)⟩,
   ⟨areaIndex (0,3,5),true,(396781/1000000)⟩, ⟨areaIndex (0,3,4),true,(408589/1000000)⟩, ⟨areaIndex (0,2,3),true,(189793/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 23,[23],⟨areaIndex (4,5,9),false,(223349/500000)⟩⟩, .support 43 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [32, 54] ⟨areaIndex (0,2,5),true,(133553/1000000)⟩,
   .support 55 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [32, 1] ⟨areaIndex (2,5,9),true,(8293/40000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[4, 179, 190, 46, 194, 32, 142],⟨areaIndex (2,4,7),false,(267491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 180, 191, 47, 2, 32, 109],⟨areaIndex (2,5,7),false,(36353/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[6, 181, 192, 48, 15, 183],⟨areaIndex (3,4,7),true,(5479/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 182, 193, 49, 15, 183],⟨areaIndex (3,5,7),true,(85763/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[8, 183, 194, 50, 27, 178, 114],⟨areaIndex (5,7,9),false,(232123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[150, 2, 15, 184, 35, 44],⟨areaIndex (2,3,7),true,(4721/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[151, 3, 16, 185, 188, 175, 39],⟨areaIndex (2,7,9),true,(121913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[152, 54, 26, 18, 189, 176, 40],⟨areaIndex (2,8,9),true,(190347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[153, 55, 27, 19, 151, 117],⟨areaIndex (4,5,8),false,(176237/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(176237/1000000)⟩, ⟨areaIndex (2,8,9),true,(190347/1000000)⟩, ⟨areaIndex (2,7,9),true,(121913/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(4721/50000)⟩, ⟨areaIndex (5,7,9),false,(232123/500000)⟩, ⟨areaIndex (3,5,7),true,(85763/500000)⟩,
   ⟨areaIndex (3,4,7),true,(5479/31250)⟩, ⟨areaIndex (2,5,7),false,(36353/62500)⟩, ⟨areaIndex (2,4,7),false,(267491/500000)⟩,
   ⟨areaIndex (2,5,9),true,(8293/40000)⟩, ⟨areaIndex (0,2,5),true,(133553/1000000)⟩, ⟨areaIndex (4,5,9),false,(223349/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[151, 56, 175, 18, 40, 189, 34],⟨areaIndex (1,5,8),true,(183519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[152, 57, 176, 19, 150, 121],⟨areaIndex (3,8,9),false,(31867/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[119, 7, 18, 5, 210, 49, 208],⟨areaIndex (0,1,7),true,(101937/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[11, 27, 29, 178, 13, 200, 46],⟨areaIndex (0,5,8),true,(34981/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 166, 30, 34, 52, 176, 10],⟨areaIndex (3,4,8),true,(208513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[124, 19, 174, 10, 28, 15, 207],⟨areaIndex (0,2,7),true,(100853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[125, 166, 21, 35, 29, 16, 208],⟨areaIndex (0,2,8),true,(35407/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[5, 38, 176, 177, 156, 57],⟨areaIndex (2,7,9),false,(16589/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[6, 39, 177, 178, 180, 175, 174],⟨areaIndex (4,5,7),true,(63463/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,9, true⟩,[13, 40, 169, 171, 83, 1],⟨areaIndex (2,8,9),false,(126611/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[14, 41, 170, 172, 15, 181],⟨areaIndex (3,5,8),true,(86693/500000)⟩⟩, .regular ⟨.polynomial 44,[181, 35],⟨areaIndex (2,3,4),true,(2789/4000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(2789/4000)⟩, ⟨areaIndex (3,5,8),true,(86693/500000)⟩, ⟨areaIndex (2,8,9),false,(126611/250000)⟩,
   ⟨areaIndex (4,5,7),true,(63463/500000)⟩, ⟨areaIndex (2,7,9),false,(16589/40000)⟩, ⟨areaIndex (0,2,8),true,(35407/250000)⟩,
   ⟨areaIndex (0,2,7),true,(100853/500000)⟩, ⟨areaIndex (3,4,8),true,(208513/1000000)⟩, ⟨areaIndex (0,5,8),true,(34981/250000)⟩,
   ⟨areaIndex (0,1,7),true,(101937/500000)⟩, ⟨areaIndex (3,8,9),false,(31867/62500)⟩, ⟨areaIndex (1,5,8),true,(183519/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 0,[9, 211, 200],⟨areaIndex (0,1,3),true,(194937/500000)⟩⟩, .regular ⟨.polynomial 26,[7, 212, 16],⟨areaIndex (0,2,3),true,(194563/500000)⟩⟩,
   .regular ⟨.polynomial 45,[212, 39, 9],⟨areaIndex (0,3,4),true,(414857/1000000)⟩⟩, .regular ⟨.polynomial 46,[213, 11, 4],⟨areaIndex (0,3,5),true,(40631/100000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 209, 178],⟨areaIndex (0,5,7),true,(81481/250000)⟩⟩, .regular ⟨.polynomial 28,[192, 18, 180],⟨areaIndex (2,4,9),true,(376347/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[226, 208, 225, 57, 31],⟨areaIndex (1,2,4),true,(132021/1000000)⟩⟩, .regular ⟨.polynomial 3,[227, 208, 225, 58, 32],⟨areaIndex (1,2,5),true,(63007/500000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 198, 211, 201, 94],⟨areaIndex (1,2,3),true,(53981/500000)⟩⟩, .regular ⟨.polynomial 5,[6, 209, 220, 211, 34],⟨areaIndex (3,4,7),true,(176313/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 210, 221, 211, 35],⟨areaIndex (3,5,7),true,(5407/31250)⟩⟩, .regular ⟨.polynomial 47,[2, 1, 211, 11, 177],⟨areaIndex (2,3,7),true,(94819/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(94819/1000000)⟩, ⟨areaIndex (3,5,7),true,(5407/31250)⟩, ⟨areaIndex (3,4,7),true,(176313/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(53981/500000)⟩, ⟨areaIndex (1,2,5),true,(63007/500000)⟩, ⟨areaIndex (1,2,4),true,(132021/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(376347/1000000)⟩, ⟨areaIndex (0,5,7),true,(81481/250000)⟩, ⟨areaIndex (0,3,5),true,(40631/100000)⟩,
   ⟨areaIndex (0,3,4),true,(414857/1000000)⟩, ⟨areaIndex (0,2,3),true,(194563/500000)⟩, ⟨areaIndex (0,1,3),true,(194937/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 48,[12, 195, 173, 142, 141],⟨areaIndex (3,4,9),true,(10827/25000)⟩⟩, .regular ⟨.polynomial 49,[232, 197, 222, 215, 37],⟨areaIndex (1,4,5),true,(123997/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[229, 198, 223, 14, 38],⟨areaIndex (2,4,5),true,(138861/1000000)⟩⟩, .regular ⟨.polynomial 56,[37, 198, 11, 36, 144],⟨areaIndex (0,5,9),true,(39013/200000)⟩⟩,
   .regular ⟨.polynomial 32,[52, 188, 191, 190, 28],⟨areaIndex (7,8,9),true,(100473/1000000)⟩⟩, .regular ⟨.polynomial 57,[48, 227, 53, 16, 57, 228, 41],⟨areaIndex (1,7,8),true,(64231/500000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 228, 197, 16, 205, 14, 42],⟨areaIndex (2,5,8),true,(7049/50000)⟩⟩, .regular ⟨.polynomial 58,[48, 229, 55, 17, 206, 230, 43],⟨areaIndex (2,7,8),true,(122023/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 207, 194, 20, 202, 5, 40],⟨areaIndex (3,5,8),true,(7017/40000)⟩⟩, .regular ⟨.polynomial 34,[12, 200, 222, 208, 13, 28, 150],⟨areaIndex (1,4,8),true,(111199/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[237, 196, 209, 17, 27, 25, 41],⟨areaIndex (0,4,8),true,(118673/1000000)⟩⟩, .regular ⟨.polynomial 37,[23, 197, 207, 3, 8, 205, 152],⟨areaIndex (4,7,8),true,(98243/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(98243/1000000)⟩, ⟨areaIndex (0,4,8),true,(118673/1000000)⟩, ⟨areaIndex (1,4,8),true,(111199/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(7017/40000)⟩, ⟨areaIndex (2,7,8),true,(122023/1000000)⟩, ⟨areaIndex (2,5,8),true,(7049/50000)⟩,
   ⟨areaIndex (1,7,8),true,(64231/500000)⟩, ⟨areaIndex (7,8,9),true,(100473/1000000)⟩, ⟨areaIndex (0,5,9),true,(39013/200000)⟩,
   ⟨areaIndex (2,4,5),true,(138861/1000000)⟩, ⟨areaIndex (1,4,5),true,(123997/1000000)⟩, ⟨areaIndex (3,4,9),true,(10827/25000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 59,[22, 50, 20, 38, 46, 205, 153],⟨areaIndex (0,7,9),true,(19051/100000)⟩⟩, .regular ⟨.polynomial 17,[31, 236, 13],⟨areaIndex (0,2,3),true,(15581/40000)⟩⟩,
   .regular ⟨.polynomial 38,[236, 3, 33],⟨areaIndex (0,3,4),true,(210093/500000)⟩⟩, .regular ⟨.polynomial 18,[237, 35, 6],⟨areaIndex (0,3,5),true,(408349/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[239, 3, 209],⟨areaIndex (0,3,9),true,(37651/100000)⟩⟩, .regular ⟨.polynomial 19,[229, 11, 211],⟨areaIndex (1,3,8),true,(157231/500000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 12, 6],⟨areaIndex (1,4,7),true,(21119/62500)⟩⟩, .regular ⟨.polynomial 61,[42, 13, 205],⟨areaIndex (1,5,7),true,(404981/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 12, 214],⟨areaIndex (2,3,8),true,(154921/500000)⟩⟩, .regular ⟨.polynomial 53,[220, 13, 9],⟨areaIndex (2,4,7),true,(156633/500000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 14, 208],⟨areaIndex (2,5,7),true,(356003/1000000)⟩⟩, .regular ⟨.polynomial 41,[217, 216, 18],⟨areaIndex (3,8,9),true,(286473/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(286473/1000000)⟩, ⟨areaIndex (2,5,7),true,(356003/1000000)⟩, ⟨areaIndex (2,4,7),true,(156633/500000)⟩,
   ⟨areaIndex (2,3,8),true,(154921/500000)⟩, ⟨areaIndex (1,5,7),true,(404981/1000000)⟩, ⟨areaIndex (1,4,7),true,(21119/62500)⟩,
   ⟨areaIndex (1,3,8),true,(157231/500000)⟩, ⟨areaIndex (0,3,9),true,(37651/100000)⟩, ⟨areaIndex (0,3,5),true,(408349/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(210093/500000)⟩, ⟨areaIndex (0,2,3),true,(15581/40000)⟩, ⟨areaIndex (0,7,9),true,(19051/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 42,[210, 208, 19],⟨areaIndex (5,7,9),true,(286473/1000000)⟩⟩, .regular ⟨.polynomial 21,[10],⟨areaIndex (0,1,3),false,(289907/500000)⟩⟩,
   .regular ⟨.polynomial 21,[37],⟨areaIndex (0,3,4),false,(305063/500000)⟩⟩, .regular ⟨.polynomial 23,[26],⟨areaIndex (4,5,9),false,(222771/500000)⟩⟩,
   .support 62 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [11, 2] ⟨areaIndex (1,3,9),true,(20389/125000)⟩, .support 43 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [36, 60] ⟨areaIndex (0,2,5),true,(140613/1000000)⟩,
   .support 55 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [36, 2] ⟨areaIndex (2,5,9),true,(106219/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 243, 254, 52, 212, 4],⟨areaIndex (0,4,7),false,(923/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[6, 244, 255, 53, 263, 210],⟨areaIndex (1,4,7),false,(582337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[7, 245, 256, 54, 260, 38, 208],⟨areaIndex (2,4,7),false,(527689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[8, 246, 257, 55, 4, 38, 175],⟨areaIndex (2,5,7),false,(143319/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 247, 258, 56, 20, 249],⟨areaIndex (3,4,7),true,(36139/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(36139/200000)⟩, ⟨areaIndex (2,5,7),false,(143319/250000)⟩, ⟨areaIndex (2,4,7),false,(527689/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(582337/1000000)⟩, ⟨areaIndex (0,4,7),false,(923/2000)⟩, ⟨areaIndex (2,5,9),true,(106219/500000)⟩,
   ⟨areaIndex (0,2,5),true,(140613/1000000)⟩, ⟨areaIndex (1,3,9),true,(20389/125000)⟩, ⟨areaIndex (4,5,9),false,(222771/500000)⟩,
   ⟨areaIndex (0,3,4),false,(305063/500000)⟩, ⟨areaIndex (0,1,3),false,(289907/500000)⟩, ⟨areaIndex (5,7,9),true,(286473/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[10, 248, 259, 57, 20, 249],⟨areaIndex (3,5,7),true,(44203/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[11, 249, 260, 58, 33, 244, 180],⟨areaIndex (5,7,9),false,(91127/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[6, 26, 255, 27, 269, 5],⟨areaIndex (1,4,8),false,(316459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[217, 3, 20, 251, 42, 51],⟨areaIndex (2,3,7),true,(47677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[218, 4, 21, 252, 255, 242, 46],⟨areaIndex (2,7,9),true,(30697/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[219, 60, 31, 23, 256, 243, 47],⟨areaIndex (2,8,9),true,(96861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[220, 61, 32, 24, 218, 184],⟨areaIndex (4,5,8),false,(3511/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[220, 6, 23, 255, 14, 238],⟨areaIndex (3,7,9),true,(18879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[219, 63, 243, 23, 48, 257, 42],⟨areaIndex (1,5,8),true,(186071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[220, 64, 244, 24, 218, 189],⟨areaIndex (3,8,9),false,(254549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[187, 9, 23, 6, 278, 57, 276],⟨areaIndex (0,1,7),true,(52381/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[13, 35, 39, 246, 17, 268, 54],⟨areaIndex (0,5,8),true,(71457/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(71457/500000)⟩, ⟨areaIndex (0,1,7),true,(52381/250000)⟩, ⟨areaIndex (3,8,9),false,(254549/500000)⟩,
   ⟨areaIndex (1,5,8),true,(186071/1000000)⟩, ⟨areaIndex (3,7,9),true,(18879/200000)⟩, ⟨areaIndex (4,5,8),false,(3511/20000)⟩,
   ⟨areaIndex (2,8,9),true,(96861/500000)⟩, ⟨areaIndex (2,7,9),true,(30697/250000)⟩, ⟨areaIndex (2,3,7),true,(47677/500000)⟩,
   ⟨areaIndex (1,4,8),false,(316459/1000000)⟩, ⟨areaIndex (5,7,9),false,(91127/200000)⟩, ⟨areaIndex (3,5,7),true,(44203/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 234, 40, 41, 60, 244, 12],⟨areaIndex (3,4,8),true,(21259/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[192, 24, 5, 12, 35, 19, 275],⟨areaIndex (0,2,7),true,(206847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[193, 234, 26, 41, 36, 20, 276],⟨areaIndex (0,2,8),true,(145463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[5, 46, 7, 245, 224, 65],⟨areaIndex (2,7,9),false,(411349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[6, 47, 8, 246, 248, 243, 242],⟨areaIndex (4,5,7),true,(126977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,9, true⟩,[15, 48, 237, 239, 151, 1],⟨areaIndex (2,8,9),false,(62747/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[16, 49, 238, 240, 17, 249],⟨areaIndex (3,5,8),true,(88871/500000)⟩⟩, .regular ⟨.polynomial 44,[249, 43],⟨areaIndex (2,3,4),true,(698093/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[9, 279, 268],⟨areaIndex (0,1,3),true,(98881/250000)⟩⟩, .regular ⟨.polynomial 26,[7, 280, 17],⟨areaIndex (0,2,3),true,(395201/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[280, 47, 9],⟨areaIndex (0,3,4),true,(424263/1000000)⟩⟩, .regular ⟨.polynomial 46,[281, 11, 4],⟨areaIndex (0,3,5),true,(51707/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(51707/125000)⟩, ⟨areaIndex (0,3,4),true,(424263/1000000)⟩, ⟨areaIndex (0,2,3),true,(395201/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(98881/250000)⟩, ⟨areaIndex (2,3,4),true,(698093/1000000)⟩, ⟨areaIndex (3,5,8),true,(88871/500000)⟩,
   ⟨areaIndex (2,8,9),false,(62747/125000)⟩, ⟨areaIndex (4,5,7),true,(126977/1000000)⟩, ⟨areaIndex (2,7,9),false,(411349/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(145463/1000000)⟩, ⟨areaIndex (0,2,7),true,(206847/1000000)⟩, ⟨areaIndex (3,4,8),true,(21259/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 27,[12, 277, 246],⟨areaIndex (0,5,7),true,(164457/500000)⟩⟩, .regular ⟨.polynomial 28,[260, 19, 248],⟨areaIndex (2,4,9),true,(189861/500000)⟩⟩,
   .regular ⟨.polynomial 2,[294, 276, 293, 65, 36],⟨areaIndex (1,2,4),true,(67391/500000)⟩⟩, .regular ⟨.polynomial 3,[295, 276, 293, 66, 37],⟨areaIndex (1,2,5),true,(128631/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[7, 62, 294, 278, 241],⟨areaIndex (0,1,4),true,(5799/50000)⟩⟩, .regular ⟨.polynomial 29,[1, 267, 280, 270, 163],⟨areaIndex (1,2,3),true,(54153/500000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 278, 289, 280, 40],⟨areaIndex (3,4,7),true,(181349/1000000)⟩⟩, .regular ⟨.polynomial 6,[7, 279, 290, 280, 41],⟨areaIndex (3,5,7),true,(177663/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 1, 280, 12, 246],⟨areaIndex (2,3,7),true,(95593/1000000)⟩⟩, .regular ⟨.polynomial 64,[281, 264, 40, 1, 246],⟨areaIndex (3,7,9),true,(18907/200000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 265, 243, 212, 211],⟨areaIndex (3,4,9),true,(17349/40000)⟩⟩, .regular ⟨.polynomial 49,[6, 267, 292, 285, 44],⟨areaIndex (1,4,5),true,(31337/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(31337/250000)⟩, ⟨areaIndex (3,4,9),true,(17349/40000)⟩, ⟨areaIndex (3,7,9),true,(18907/200000)⟩,
   ⟨areaIndex (2,3,7),true,(95593/1000000)⟩, ⟨areaIndex (3,5,7),true,(177663/1000000)⟩, ⟨areaIndex (3,4,7),true,(181349/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(54153/500000)⟩, ⟨areaIndex (0,1,4),true,(5799/50000)⟩, ⟨areaIndex (1,2,5),true,(128631/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(67391/500000)⟩, ⟨areaIndex (2,4,9),true,(189861/500000)⟩, ⟨areaIndex (0,5,7),true,(164457/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 31,[299, 268, 293, 16, 45],⟨areaIndex (2,4,5),true,(351/2500)⟩⟩, .regular ⟨.polynomial 56,[43, 268, 13, 42, 214],⟨areaIndex (0,5,9),true,(102239/500000)⟩⟩,
   .regular ⟨.polynomial 32,[62, 258, 261, 260, 31],⟨areaIndex (7,8,9),true,(101313/1000000)⟩⟩, .regular ⟨.polynomial 57,[56, 297, 63, 18, 65, 298, 48],⟨areaIndex (1,7,8),true,(132143/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 298, 267, 18, 275, 16, 49],⟨areaIndex (2,5,8),true,(36173/250000)⟩⟩, .regular ⟨.polynomial 58,[55, 299, 65, 19, 276, 300, 50],⟨areaIndex (2,7,8),true,(125561/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 277, 264, 22, 272, 5, 44],⟨areaIndex (3,5,8),true,(179087/1000000)⟩⟩, .regular ⟨.polynomial 65,[311, 266, 294, 68, 307, 278, 40],⟨areaIndex (0,2,9),true,(96411/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 271, 293, 279, 16, 31, 221],⟨areaIndex (1,4,8),true,(56207/500000)⟩⟩, .regular ⟨.polynomial 36,[308, 267, 280, 20, 30, 28, 46],⟨areaIndex (0,4,8),true,(121753/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 268, 278, 4, 9, 276, 223],⟨areaIndex (4,7,8),true,(1977/20000)⟩⟩, .regular ⟨.polynomial 59,[25, 58, 23, 42, 53, 13, 224],⟨areaIndex (0,7,9),true,(97739/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(97739/500000)⟩, ⟨areaIndex (4,7,8),true,(1977/20000)⟩, ⟨areaIndex (0,4,8),true,(121753/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(56207/500000)⟩, ⟨areaIndex (0,2,9),true,(96411/1000000)⟩, ⟨areaIndex (3,5,8),true,(179087/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(125561/1000000)⟩, ⟨areaIndex (2,5,8),true,(36173/250000)⟩, ⟨areaIndex (1,7,8),true,(132143/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(101313/1000000)⟩, ⟨areaIndex (0,5,9),true,(102239/500000)⟩, ⟨areaIndex (2,4,5),true,(351/2500)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 17,[34, 307, 15],⟨areaIndex (0,2,3),true,(4943/12500)⟩⟩, .regular ⟨.polynomial 38,[307, 3, 36],⟨areaIndex (0,3,4),true,(427343/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[308, 38, 7],⟨areaIndex (0,3,5),true,(415001/1000000)⟩⟩, .regular ⟨.polynomial 60,[310, 3, 17],⟨areaIndex (0,3,9),true,(383013/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[300, 12, 282],⟨areaIndex (1,3,8),true,(318143/1000000)⟩⟩, .regular ⟨.polynomial 52,[8, 13, 6],⟨areaIndex (1,4,7),true,(343407/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[45, 14, 276],⟨areaIndex (1,5,7),true,(205607/500000)⟩⟩, .regular ⟨.polynomial 40,[22, 13, 285],⟨areaIndex (2,3,8),true,(157077/500000)⟩⟩,
   .regular ⟨.polynomial 53,[291, 14, 9],⟨areaIndex (2,4,7),true,(317411/1000000)⟩⟩, .regular ⟨.polynomial 54,[16, 15, 279],⟨areaIndex (2,5,7),true,(363253/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[59, 42, 69],⟨areaIndex (2,5,9),false,(87269/125000)⟩⟩, .regular ⟨.polynomial 41,[289, 25, 20],⟨areaIndex (3,8,9),true,(18053/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(18053/62500)⟩, ⟨areaIndex (2,5,9),false,(87269/125000)⟩, ⟨areaIndex (2,5,7),true,(363253/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(317411/1000000)⟩, ⟨areaIndex (2,3,8),true,(157077/500000)⟩, ⟨areaIndex (1,5,7),true,(205607/500000)⟩,
   ⟨areaIndex (1,4,7),true,(343407/1000000)⟩, ⟨areaIndex (1,3,8),true,(318143/1000000)⟩, ⟨areaIndex (0,3,9),true,(383013/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(415001/1000000)⟩, ⟨areaIndex (0,3,4),true,(427343/1000000)⟩, ⟨areaIndex (0,2,3),true,(4943/12500)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 42,[282, 280, 21],⟨areaIndex (5,7,9),true,(287313/1000000)⟩⟩, .regular ⟨.polynomial 21,[11],⟨areaIndex (0,1,3),false,(572657/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[41],⟨areaIndex (0,3,4),false,(151119/250000)⟩⟩, .regular ⟨.polynomial 67,[34],⟨areaIndex (1,3,4),false,(44201/50000)⟩⟩,
   .regular ⟨.polynomial 23,[29],⟨areaIndex (4,5,9),false,(444897/1000000)⟩⟩, .support 62 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [13, 3] ⟨areaIndex (1,3,9),true,(168609/1000000)⟩,
   .support 43 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [41, 67] ⟨areaIndex (0,2,5),true,(72297/500000)⟩, .support 55 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [41, 2] ⟨areaIndex (2,5,9),true,(214583/1000000)⟩,
   .regular ⟨.polynomial 68,[31],⟨areaIndex (2,3,4),false,(2149/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 317, 328, 58, 286, 6],⟨areaIndex (0,4,7),false,(113957/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 318, 329, 59, 41, 6],⟨areaIndex (1,4,7),false,(289027/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[9, 319, 330, 60, 334, 44, 2],⟨areaIndex (2,4,7),false,(522297/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(522297/1000000)⟩, ⟨areaIndex (1,4,7),false,(289027/500000)⟩, ⟨areaIndex (0,4,7),false,(113957/250000)⟩,
   ⟨areaIndex (2,3,4),false,(2149/2500)⟩, ⟨areaIndex (2,5,9),true,(214583/1000000)⟩, ⟨areaIndex (0,2,5),true,(72297/500000)⟩,
   ⟨areaIndex (1,3,9),true,(168609/1000000)⟩, ⟨areaIndex (4,5,9),false,(444897/1000000)⟩, ⟨areaIndex (1,3,4),false,(44201/50000)⟩,
   ⟨areaIndex (0,3,4),false,(151119/250000)⟩, ⟨areaIndex (0,1,3),false,(572657/1000000)⟩, ⟨areaIndex (5,7,9),true,(287313/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[10, 320, 331, 61, 5, 44, 249],⟨areaIndex (2,5,7),false,(568033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[11, 321, 332, 62, 23, 323],⟨areaIndex (3,4,7),true,(36823/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[12, 322, 333, 63, 23, 323],⟨areaIndex (3,5,7),true,(90051/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[13, 323, 334, 64, 37, 318, 254],⟨areaIndex (5,7,9),false,(224991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[6, 29, 329, 30, 47, 5],⟨areaIndex (1,4,8),false,(309611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[13, 3, 23, 325, 47, 57],⟨areaIndex (2,3,7),true,(95997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[14, 4, 24, 326, 329, 316, 52],⟨areaIndex (2,7,9),true,(123163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[15, 66, 34, 26, 330, 317, 53],⟨areaIndex (2,8,9),true,(98093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[16, 67, 35, 27, 292, 258],⟨areaIndex (4,5,8),false,(174097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[294, 6, 26, 329, 15, 312],⟨areaIndex (3,7,9),true,(47969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[13, 69, 317, 26, 54, 331, 46],⟨areaIndex (1,5,8),true,(93841/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[14, 70, 318, 27, 292, 263],⟨areaIndex (3,8,9),false,(63559/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(63559/125000)⟩, ⟨areaIndex (1,5,8),true,(93841/500000)⟩, ⟨areaIndex (3,7,9),true,(47969/500000)⟩,
   ⟨areaIndex (4,5,8),false,(174097/1000000)⟩, ⟨areaIndex (2,8,9),true,(98093/500000)⟩, ⟨areaIndex (2,7,9),true,(123163/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(95997/1000000)⟩, ⟨areaIndex (1,4,8),false,(309611/1000000)⟩, ⟨areaIndex (5,7,9),false,(224991/500000)⟩,
   ⟨areaIndex (3,5,7),true,(90051/500000)⟩, ⟨areaIndex (3,4,7),true,(36823/200000)⟩, ⟨areaIndex (2,5,7),false,(568033/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[261, 9, 26, 6, 352, 63, 350],⟨areaIndex (0,1,7),true,(2677/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[13, 38, 43, 320, 18, 342, 60],⟨areaIndex (0,5,8),true,(144771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 308, 44, 45, 66, 318, 12],⟨areaIndex (3,4,8),true,(53819/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[266, 26, 5, 12, 38, 20, 43],⟨areaIndex (0,2,7),true,(105827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[267, 308, 28, 45, 39, 21, 44],⟨areaIndex (0,2,8),true,(37381/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[5, 50, 7, 319, 298, 71],⟨areaIndex (2,7,9),false,(8169/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[6, 51, 8, 320, 322, 317, 316],⟨areaIndex (4,5,7),true,(127019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[26, 311, 314, 318, 64, 63, 342],⟨areaIndex (1,2,8),true,(54591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,2,9, true⟩,[16, 53, 312, 314, 33, 2],⟨areaIndex (2,8,9),false,(123497/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[17, 54, 313, 315, 18, 324],⟨areaIndex (3,5,8),true,(90327/500000)⟩⟩,
   .regular ⟨.polynomial 44,[324, 47],⟨areaIndex (2,3,4),true,(6987/10000)⟩⟩, .regular ⟨.polynomial 0,[10, 354, 343],⟨areaIndex (0,1,3),true,(2501/6250)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(2501/6250)⟩, ⟨areaIndex (2,3,4),true,(6987/10000)⟩, ⟨areaIndex (3,5,8),true,(90327/500000)⟩,
   ⟨areaIndex (2,8,9),false,(123497/250000)⟩, ⟨areaIndex (1,2,8),true,(54591/500000)⟩, ⟨areaIndex (4,5,7),true,(127019/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(8169/20000)⟩, ⟨areaIndex (0,2,8),true,(37381/250000)⟩, ⟨areaIndex (0,2,7),true,(105827/500000)⟩,
   ⟨areaIndex (3,4,8),true,(53819/250000)⟩, ⟨areaIndex (0,5,8),true,(144771/1000000)⟩, ⟨areaIndex (0,1,7),true,(2677/12500)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 26,[8, 355, 18],⟨areaIndex (0,2,3),true,(400651/1000000)⟩⟩, .regular ⟨.polynomial 45,[355, 51, 10],⟨areaIndex (0,3,4),true,(430029/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[356, 12, 4],⟨areaIndex (0,3,5),true,(16737/40000)⟩⟩, .regular ⟨.polynomial 27,[13, 352, 321],⟨areaIndex (0,5,7),true,(330771/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[17, 60, 322],⟨areaIndex (1,5,7),true,(16513/40000)⟩⟩, .regular ⟨.polynomial 28,[336, 21, 324],⟨areaIndex (2,4,9),true,(191093/500000)⟩⟩,
   .regular ⟨.polynomial 2,[370, 352, 73, 72, 40],⟨areaIndex (1,2,4),true,(2733/20000)⟩⟩, .regular ⟨.polynomial 3,[371, 352, 369, 73, 41],⟨areaIndex (1,2,5),true,(26059/200000)⟩⟩,
   .regular ⟨.polynomial 63,[8, 68, 370, 354, 317],⟨areaIndex (0,1,4),true,(29277/250000)⟩⟩, .regular ⟨.polynomial 29,[1, 343, 356, 346, 46],⟨areaIndex (1,2,3),true,(109803/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 354, 365, 356, 44],⟨areaIndex (3,4,7),true,(23069/125000)⟩⟩, .regular ⟨.polynomial 6,[8, 355, 366, 356, 45],⟨areaIndex (3,5,7),true,(90329/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(90329/500000)⟩, ⟨areaIndex (3,4,7),true,(23069/125000)⟩, ⟨areaIndex (1,2,3),true,(109803/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(29277/250000)⟩, ⟨areaIndex (1,2,5),true,(26059/200000)⟩, ⟨areaIndex (1,2,4),true,(2733/20000)⟩,
   ⟨areaIndex (2,4,9),true,(191093/500000)⟩, ⟨areaIndex (1,5,7),true,(16513/40000)⟩, ⟨areaIndex (0,5,7),true,(330771/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(16737/40000)⟩, ⟨areaIndex (0,3,4),true,(430029/1000000)⟩, ⟨areaIndex (0,2,3),true,(400651/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 47,[2, 1, 356, 13, 44],⟨areaIndex (2,3,7),true,(96427/1000000)⟩⟩, .regular ⟨.polynomial 64,[357, 340, 43, 1, 322],⟨areaIndex (3,7,9),true,(96033/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 341, 319, 288, 287],⟨areaIndex (3,4,9),true,(43419/100000)⟩⟩, .regular ⟨.polynomial 49,[6, 343, 368, 361, 48],⟨areaIndex (1,4,5),true,(126693/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[375, 344, 369, 17, 49],⟨areaIndex (2,4,5),true,(28361/200000)⟩⟩, .regular ⟨.polynomial 56,[46, 344, 14, 45, 290],⟨areaIndex (0,5,9),true,(20963/100000)⟩⟩,
   .regular ⟨.polynomial 32,[67, 334, 337, 336, 33],⟨areaIndex (7,8,9),true,(102483/1000000)⟩⟩, .regular ⟨.polynomial 57,[61, 373, 68, 19, 70, 374, 52],⟨areaIndex (1,7,8),true,(135567/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 374, 343, 19, 351, 17, 53],⟨areaIndex (2,5,8),true,(147833/1000000)⟩⟩, .regular ⟨.polynomial 58,[60, 375, 70, 20, 352, 376, 54],⟨areaIndex (2,7,8),true,(128661/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 353, 340, 23, 348, 5, 46],⟨areaIndex (3,5,8),true,(181827/1000000)⟩⟩, .regular ⟨.polynomial 65,[387, 342, 370, 73, 383, 354, 42],⟨areaIndex (0,2,9),true,(99469/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(99469/1000000)⟩, ⟨areaIndex (3,5,8),true,(181827/1000000)⟩, ⟨areaIndex (2,7,8),true,(128661/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(147833/1000000)⟩, ⟨areaIndex (1,7,8),true,(135567/1000000)⟩, ⟨areaIndex (7,8,9),true,(102483/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(20963/100000)⟩, ⟨areaIndex (2,4,5),true,(28361/200000)⟩, ⟨areaIndex (1,4,5),true,(126693/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(43419/100000)⟩, ⟨areaIndex (3,7,9),true,(96033/1000000)⟩, ⟨areaIndex (2,3,7),true,(96427/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 36,[383, 342, 355, 20, 31, 29, 47],⟨areaIndex (0,4,8),true,(1241/10000)⟩⟩, .regular ⟨.polynomial 70,[18, 343, 356, 20, 29, 30, 48],⟨areaIndex (1,4,8),true,(14297/125000)⟩⟩,
   .regular ⟨.polynomial 37,[27, 344, 354, 4, 9, 352, 299],⟨areaIndex (4,7,8),true,(49687/500000)⟩⟩, .regular ⟨.polynomial 59,[26, 62, 24, 44, 56, 13, 300],⟨areaIndex (0,7,9),true,(199043/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[36, 383, 15],⟨areaIndex (0,2,3),true,(401081/1000000)⟩⟩, .regular ⟨.polynomial 38,[383, 4, 38],⟨areaIndex (0,3,4),true,(54047/125000)⟩⟩,
   .regular ⟨.polynomial 18,[384, 40, 7],⟨areaIndex (0,3,5),true,(209799/500000)⟩⟩, .regular ⟨.polynomial 60,[386, 3, 17],⟨areaIndex (0,3,9),true,(97019/250000)⟩⟩,
   .regular ⟨.polynomial 19,[376, 12, 358],⟨areaIndex (1,3,8),true,(321567/1000000)⟩⟩, .regular ⟨.polynomial 52,[7, 13, 6],⟨areaIndex (1,4,7),true,(349317/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[47, 14, 352],⟨areaIndex (1,5,7),true,(416249/1000000)⟩⟩, .regular ⟨.polynomial 40,[22, 13, 361],⟨areaIndex (2,3,8),true,(39761/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(39761/125000)⟩, ⟨areaIndex (1,5,7),true,(416249/1000000)⟩, ⟨areaIndex (1,4,7),true,(349317/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(321567/1000000)⟩, ⟨areaIndex (0,3,9),true,(97019/250000)⟩, ⟨areaIndex (0,3,5),true,(209799/500000)⟩,
   ⟨areaIndex (0,3,4),true,(54047/125000)⟩, ⟨areaIndex (0,2,3),true,(401081/1000000)⟩, ⟨areaIndex (0,7,9),true,(199043/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(49687/500000)⟩, ⟨areaIndex (1,4,8),true,(14297/125000)⟩, ⟨areaIndex (0,4,8),true,(1241/10000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 53,[367, 14, 9],⟨areaIndex (2,4,7),true,(64207/200000)⟩⟩, .regular ⟨.polynomial 54,[16, 15, 355],⟨areaIndex (2,5,7),true,(184747/500000)⟩⟩,
   .regular ⟨.polynomial 66,[61, 44, 73],⟨areaIndex (2,5,9),false,(68917/100000)⟩⟩, .regular ⟨.polynomial 41,[365, 25, 20],⟨areaIndex (3,8,9),true,(72879/250000)⟩⟩,
   .regular ⟨.polynomial 42,[358, 356, 21],⟨areaIndex (5,7,9),true,(288483/1000000)⟩⟩, .regular ⟨.polynomial 21,[11],⟨areaIndex (0,1,3),false,(70953/125000)⟩⟩,
   .regular ⟨.polynomial 21,[42],⟨areaIndex (0,3,4),false,(3749/6250)⟩⟩, .regular ⟨.polynomial 67,[34],⟨areaIndex (1,3,4),false,(220723/250000)⟩⟩,
   .regular ⟨.polynomial 23,[29],⟨areaIndex (4,5,9),false,(27777/62500)⟩⟩, .support 62 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [13, 3] ⟨areaIndex (1,3,9),true,(172747/1000000)⟩,
   .support 43 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [42, 69] ⟨areaIndex (0,2,5),true,(73553/500000)⟩, .support 55 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [41, 2] ⟨areaIndex (2,5,9),true,(216149/1000000)⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(216149/1000000)⟩, ⟨areaIndex (0,2,5),true,(73553/500000)⟩, ⟨areaIndex (1,3,9),true,(172747/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(27777/62500)⟩, ⟨areaIndex (1,3,4),false,(220723/250000)⟩, ⟨areaIndex (0,3,4),false,(3749/6250)⟩,
   ⟨areaIndex (0,1,3),false,(70953/125000)⟩, ⟨areaIndex (5,7,9),true,(288483/1000000)⟩, ⟨areaIndex (3,8,9),true,(72879/250000)⟩,
   ⟨areaIndex (2,5,9),false,(68917/100000)⟩, ⟨areaIndex (2,5,7),true,(184747/500000)⟩, ⟨areaIndex (2,4,7),true,(64207/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 68,[31],⟨areaIndex (2,3,4),false,(171639/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 393, 404, 60, 362, 6],⟨areaIndex (0,4,7),false,(451393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 394, 405, 61, 41, 6],⟨areaIndex (1,4,7),false,(287199/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[9, 395, 406, 62, 410, 44, 2],⟨areaIndex (2,4,7),false,(103611/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[10, 396, 407, 63, 5, 44, 325],⟨areaIndex (2,5,7),false,(70543/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[11, 397, 408, 64, 23, 399],⟨areaIndex (3,4,7),true,(46643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[12, 398, 409, 65, 23, 399],⟨areaIndex (3,5,7),true,(45613/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[13, 399, 410, 66, 37, 394, 330],⟨areaIndex (5,7,9),false,(223081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[6, 29, 405, 31, 47, 5],⟨areaIndex (1,4,8),false,(303821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[13, 3, 23, 401, 47, 58],⟨areaIndex (2,3,7),true,(96801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[14, 4, 24, 402, 405, 392, 52],⟨areaIndex (2,7,9),true,(123461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[15, 68, 33, 26, 406, 393, 53],⟨areaIndex (2,8,9),true,(198327/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(198327/1000000)⟩, ⟨areaIndex (2,7,9),true,(123461/1000000)⟩, ⟨areaIndex (2,3,7),true,(96801/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(303821/1000000)⟩, ⟨areaIndex (5,7,9),false,(223081/500000)⟩, ⟨areaIndex (3,5,7),true,(45613/250000)⟩,
   ⟨areaIndex (3,4,7),true,(46643/250000)⟩, ⟨areaIndex (2,5,7),false,(70543/125000)⟩, ⟨areaIndex (2,4,7),false,(103611/200000)⟩,
   ⟨areaIndex (1,4,7),false,(287199/500000)⟩, ⟨areaIndex (0,4,7),false,(451393/1000000)⟩, ⟨areaIndex (2,3,4),false,(171639/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[16, 69, 34, 27, 368, 334],⟨areaIndex (4,5,8),false,(172563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[370, 6, 26, 405, 15, 388],⟨areaIndex (3,7,9),true,(97101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[13, 71, 393, 26, 54, 407, 46],⟨areaIndex (1,5,8),true,(189073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[14, 72, 394, 27, 368, 339],⟨areaIndex (3,8,9),false,(50799/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[337, 9, 26, 6, 428, 64, 426],⟨areaIndex (0,1,7),true,(21813/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[13, 38, 43, 396, 18, 418, 61],⟨areaIndex (0,5,8),true,(73031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 384, 44, 45, 67, 394, 12],⟨areaIndex (3,4,8),true,(108663/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[342, 26, 5, 12, 38, 20, 43],⟨areaIndex (0,2,7),true,(216109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[343, 384, 28, 45, 39, 21, 44],⟨areaIndex (0,2,8),true,(152849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[5, 50, 7, 395, 374, 72],⟨areaIndex (2,7,9),false,(403427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[6, 51, 8, 396, 398, 393, 392],⟨areaIndex (4,5,7),true,(127051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[26, 387, 390, 394, 64, 63, 418],⟨areaIndex (1,2,8),true,(54969/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(54969/500000)⟩, ⟨areaIndex (4,5,7),true,(127051/1000000)⟩, ⟨areaIndex (2,7,9),false,(403427/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(152849/1000000)⟩, ⟨areaIndex (0,2,7),true,(216109/1000000)⟩, ⟨areaIndex (3,4,8),true,(108663/500000)⟩,
   ⟨areaIndex (0,5,8),true,(73031/500000)⟩, ⟨areaIndex (0,1,7),true,(21813/100000)⟩, ⟨areaIndex (3,8,9),false,(50799/100000)⟩,
   ⟨areaIndex (1,5,8),true,(189073/1000000)⟩, ⟨areaIndex (3,7,9),true,(97101/1000000)⟩, ⟨areaIndex (4,5,8),false,(172563/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,2,9, true⟩,[16, 53, 388, 390, 33, 2],⟨areaIndex (2,8,9),false,(97191/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[17, 54, 389, 391, 18, 400],⟨areaIndex (3,5,8),true,(182691/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[400, 47],⟨areaIndex (2,3,4),true,(87403/125000)⟩⟩, .regular ⟨.polynomial 0,[10, 430, 419],⟨areaIndex (0,1,3),true,(40413/100000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 431, 18],⟨areaIndex (0,2,3),true,(40591/100000)⟩⟩, .regular ⟨.polynomial 45,[431, 52, 10],⟨areaIndex (0,3,4),true,(217213/500000)⟩⟩,
   .regular ⟨.polynomial 46,[432, 12, 4],⟨areaIndex (0,3,5),true,(421753/1000000)⟩⟩, .regular ⟨.polynomial 27,[13, 428, 397],⟨areaIndex (0,5,7),true,(166031/500000)⟩⟩,
   .regular ⟨.polynomial 69,[17, 60, 398],⟨areaIndex (1,5,7),true,(10441/25000)⟩⟩, .regular ⟨.polynomial 28,[412, 21, 400],⟨areaIndex (2,4,9),true,(384327/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[446, 428, 73, 72, 40],⟨areaIndex (1,2,4),true,(27677/200000)⟩⟩, .regular ⟨.polynomial 3,[447, 428, 445, 73, 41],⟨areaIndex (1,2,5),true,(26339/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(26339/200000)⟩, ⟨areaIndex (1,2,4),true,(27677/200000)⟩, ⟨areaIndex (2,4,9),true,(384327/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(10441/25000)⟩, ⟨areaIndex (0,5,7),true,(166031/500000)⟩, ⟨areaIndex (0,3,5),true,(421753/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(217213/500000)⟩, ⟨areaIndex (0,2,3),true,(40591/100000)⟩, ⟨areaIndex (0,1,3),true,(40413/100000)⟩,
   ⟨areaIndex (2,3,4),true,(87403/125000)⟩, ⟨areaIndex (3,5,8),true,(182691/1000000)⟩, ⟨areaIndex (2,8,9),false,(97191/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 63,[8, 68, 446, 430, 393],⟨areaIndex (0,1,4),true,(1477/12500)⟩⟩, .regular ⟨.polynomial 29,[1, 419, 432, 422, 46],⟨areaIndex (1,2,3),true,(111423/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 430, 441, 432, 44],⟨areaIndex (3,4,7),true,(46727/250000)⟩⟩, .regular ⟨.polynomial 6,[8, 431, 442, 432, 45],⟨areaIndex (3,5,7),true,(36561/200000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 1, 432, 13, 44],⟨areaIndex (2,3,7),true,(97241/1000000)⟩⟩, .regular ⟨.polynomial 64,[433, 416, 43, 1, 398],⟨areaIndex (3,7,9),true,(97163/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 417, 395, 364, 363],⟨areaIndex (3,4,9),true,(434591/1000000)⟩⟩, .regular ⟨.polynomial 49,[6, 419, 444, 437, 48],⟨areaIndex (1,4,5),true,(31959/250000)⟩⟩,
   .regular ⟨.polynomial 31,[451, 420, 445, 17, 49],⟨areaIndex (2,4,5),true,(142983/1000000)⟩⟩, .regular ⟨.polynomial 56,[46, 420, 14, 45, 366],⟨areaIndex (0,5,9),true,(53267/250000)⟩⟩,
   .regular ⟨.polynomial 32,[67, 410, 413, 412, 33],⟨areaIndex (7,8,9),true,(25919/250000)⟩⟩, .regular ⟨.polynomial 57,[61, 449, 68, 19, 69, 450, 52],⟨areaIndex (1,7,8),true,(69421/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(69421/500000)⟩, ⟨areaIndex (7,8,9),true,(25919/250000)⟩, ⟨areaIndex (0,5,9),true,(53267/250000)⟩,
   ⟨areaIndex (2,4,5),true,(142983/1000000)⟩, ⟨areaIndex (1,4,5),true,(31959/250000)⟩, ⟨areaIndex (3,4,9),true,(434591/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(97163/1000000)⟩, ⟨areaIndex (2,3,7),true,(97241/1000000)⟩, ⟨areaIndex (3,5,7),true,(36561/200000)⟩,
   ⟨areaIndex (3,4,7),true,(46727/250000)⟩, ⟨areaIndex (1,2,3),true,(111423/1000000)⟩, ⟨areaIndex (0,1,4),true,(1477/12500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 51,[3, 450, 419, 19, 427, 17, 53],⟨areaIndex (2,5,8),true,(15049/100000)⟩⟩, .regular ⟨.polynomial 58,[60, 451, 70, 20, 428, 452, 54],⟨areaIndex (2,7,8),true,(65719/500000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 429, 416, 23, 424, 5, 46],⟨areaIndex (3,5,8),true,(184007/1000000)⟩⟩, .regular ⟨.polynomial 65,[463, 418, 446, 74, 459, 430, 42],⟨areaIndex (0,2,9),true,(102083/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[459, 418, 431, 20, 31, 29, 47],⟨areaIndex (0,4,8),true,(125881/1000000)⟩⟩, .regular ⟨.polynomial 70,[18, 419, 432, 20, 29, 30, 48],⟨areaIndex (1,4,8),true,(116379/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[27, 420, 430, 4, 9, 428, 375],⟨areaIndex (4,7,8),true,(99833/1000000)⟩⟩, .regular ⟨.polynomial 59,[26, 62, 24, 44, 56, 13, 376],⟨areaIndex (0,7,9),true,(6321/31250)⟩⟩,
   .regular ⟨.polynomial 17,[36, 459, 15],⟨areaIndex (0,2,3),true,(8127/20000)⟩⟩, .regular ⟨.polynomial 38,[459, 4, 38],⟨areaIndex (0,3,4),true,(436207/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[460, 40, 7],⟨areaIndex (0,3,5),true,(423069/1000000)⟩⟩, .regular ⟨.polynomial 60,[462, 3, 17],⟨areaIndex (0,3,9),true,(78487/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(78487/200000)⟩, ⟨areaIndex (0,3,5),true,(423069/1000000)⟩, ⟨areaIndex (0,3,4),true,(436207/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(8127/20000)⟩, ⟨areaIndex (0,7,9),true,(6321/31250)⟩, ⟨areaIndex (4,7,8),true,(99833/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(116379/1000000)⟩, ⟨areaIndex (0,4,8),true,(125881/1000000)⟩, ⟨areaIndex (0,2,9),true,(102083/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(184007/1000000)⟩, ⟨areaIndex (2,7,8),true,(65719/500000)⟩, ⟨areaIndex (2,5,8),true,(15049/100000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 71,[75, 45, 9],⟨areaIndex (1,3,5),true,(694647/1000000)⟩⟩, .regular ⟨.polynomial 19,[453, 13, 435],⟨areaIndex (1,3,8),true,(162421/500000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 14, 7],⟨areaIndex (1,4,7),true,(177527/500000)⟩⟩, .regular ⟨.polynomial 61,[48, 15, 429],⟨areaIndex (1,5,7),true,(84183/200000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 14, 438],⟨areaIndex (2,3,8),true,(321679/1000000)⟩⟩, .regular ⟨.polynomial 53,[444, 15, 10],⟨areaIndex (2,4,7),true,(324271/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[17, 16, 432],⟨areaIndex (2,5,7),true,(23433/62500)⟩⟩, .regular ⟨.polynomial 66,[62, 45, 74],⟨areaIndex (2,5,9),false,(84911/125000)⟩⟩,
   .regular ⟨.polynomial 41,[442, 26, 21],⟨areaIndex (3,8,9),true,(293839/1000000)⟩⟩, .regular ⟨.polynomial 42,[435, 433, 22],⟨areaIndex (5,7,9),true,(72419/250000)⟩⟩,
   .regular ⟨.polynomial 21,[12],⟨areaIndex (0,1,3),false,(563793/1000000)⟩⟩, .regular ⟨.polynomial 21,[43],⟨areaIndex (0,3,4),false,(59587/100000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(59587/100000)⟩, ⟨areaIndex (0,1,3),false,(563793/1000000)⟩, ⟨areaIndex (5,7,9),true,(72419/250000)⟩,
   ⟨areaIndex (3,8,9),true,(293839/1000000)⟩, ⟨areaIndex (2,5,9),false,(84911/125000)⟩, ⟨areaIndex (2,5,7),true,(23433/62500)⟩,
   ⟨areaIndex (2,4,7),true,(324271/1000000)⟩, ⟨areaIndex (2,3,8),true,(321679/1000000)⟩, ⟨areaIndex (1,5,7),true,(84183/200000)⟩,
   ⟨areaIndex (1,4,7),true,(177527/500000)⟩, ⟨areaIndex (1,3,8),true,(162421/500000)⟩, ⟨areaIndex (1,3,5),true,(694647/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 67,[35],⟨areaIndex (1,3,4),false,(11023/12500)⟩⟩, .regular ⟨.polynomial 23,[30],⟨areaIndex (4,5,9),false,(444031/1000000)⟩⟩,
   .support 62 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [14, 3] ⟨areaIndex (1,3,9),true,(176157/1000000)⟩, .support 43 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [43, 70] ⟨areaIndex (0,2,5),true,(74439/500000)⟩,
   .regular ⟨.polynomial 68,[31],⟨areaIndex (2,3,4),false,(857017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[6, 469, 480, 60, 6],⟨areaIndex (0,1,7),false,(377793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 470, 481, 61, 439, 6],⟨areaIndex (0,4,7),false,(111931/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 471, 482, 62, 42, 6],⟨areaIndex (1,4,7),false,(571423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[9, 472, 483, 63, 487, 45, 3],⟨areaIndex (2,4,7),false,(128667/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[10, 473, 484, 64, 5, 45, 402],⟨areaIndex (2,5,7),false,(140373/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[11, 474, 485, 65, 24, 476],⟨areaIndex (3,4,7),true,(23559/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[12, 475, 486, 66, 24, 22],⟨areaIndex (3,5,7),true,(184371/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(184371/1000000)⟩, ⟨areaIndex (3,4,7),true,(23559/125000)⟩, ⟨areaIndex (2,5,7),false,(140373/250000)⟩,
   ⟨areaIndex (2,4,7),false,(128667/250000)⟩, ⟨areaIndex (1,4,7),false,(571423/1000000)⟩, ⟨areaIndex (0,4,7),false,(111931/250000)⟩,
   ⟨areaIndex (0,1,7),false,(377793/1000000)⟩, ⟨areaIndex (2,3,4),false,(857017/1000000)⟩, ⟨areaIndex (0,2,5),true,(74439/500000)⟩,
   ⟨areaIndex (1,3,9),true,(176157/1000000)⟩, ⟨areaIndex (4,5,9),false,(444031/1000000)⟩, ⟨areaIndex (1,3,4),false,(11023/12500)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[13, 476, 487, 67, 38, 471, 407],⟨areaIndex (5,7,9),false,(55411/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[6, 30, 482, 32, 48, 5],⟨areaIndex (1,4,8),false,(298967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[13, 3, 23, 478, 48, 59],⟨areaIndex (2,3,7),true,(19511/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[14, 4, 24, 479, 482, 469, 53],⟨areaIndex (2,7,9),true,(123723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[15, 69, 34, 26, 483, 470, 54],⟨areaIndex (2,8,9),true,(40063/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[16, 70, 35, 27, 445, 411],⟨areaIndex (4,5,8),false,(171081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[447, 6, 26, 482, 15, 465],⟨areaIndex (3,7,9),true,(12259/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[14, 72, 470, 26, 55, 30, 47],⟨areaIndex (1,5,8),true,(95161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[15, 73, 471, 27, 445, 416],⟨areaIndex (3,8,9),false,(50761/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[414, 9, 26, 6, 505, 65, 503],⟨areaIndex (0,1,7),true,(55403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[13, 39, 44, 473, 18, 495, 62],⟨areaIndex (0,5,8),true,(147037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 461, 45, 46, 68, 471, 12],⟨areaIndex (3,4,8),true,(218997/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(218997/1000000)⟩, ⟨areaIndex (0,5,8),true,(147037/1000000)⟩, ⟨areaIndex (0,1,7),true,(55403/250000)⟩,
   ⟨areaIndex (3,8,9),false,(50761/100000)⟩, ⟨areaIndex (1,5,8),true,(95161/500000)⟩, ⟨areaIndex (3,7,9),true,(12259/125000)⟩,
   ⟨areaIndex (4,5,8),false,(171081/1000000)⟩, ⟨areaIndex (2,8,9),true,(40063/200000)⟩, ⟨areaIndex (2,7,9),true,(123723/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(19511/200000)⟩, ⟨areaIndex (1,4,8),false,(298967/1000000)⟩, ⟨areaIndex (5,7,9),false,(55411/125000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[419, 26, 5, 12, 39, 20, 44],⟨areaIndex (0,2,7),true,(110057/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[420, 461, 28, 46, 40, 21, 45],⟨areaIndex (0,2,8),true,(155603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[5, 51, 7, 472, 451, 73],⟨areaIndex (2,7,9),false,(401547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[6, 52, 8, 473, 475, 470, 469],⟨areaIndex (4,5,7),true,(127077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[26, 464, 467, 471, 65, 64, 495],⟨areaIndex (1,2,8),true,(11061/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,9, true⟩,[16, 54, 465, 467, 33, 2],⟨areaIndex (2,8,9),false,(119627/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[17, 55, 466, 468, 18, 477],⟨areaIndex (3,5,8),true,(92139/500000)⟩⟩, .regular ⟨.polynomial 44,[477, 48],⟨areaIndex (2,3,4),true,(699683/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 507, 496],⟨areaIndex (0,1,3),true,(101903/250000)⟩⟩, .regular ⟨.polynomial 26,[8, 508, 18],⟨areaIndex (0,2,3),true,(410669/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[508, 53, 10],⟨areaIndex (0,3,4),true,(218939/500000)⟩⟩, .regular ⟨.polynomial 46,[509, 12, 4],⟨areaIndex (0,3,5),true,(84863/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(84863/200000)⟩, ⟨areaIndex (0,3,4),true,(218939/500000)⟩, ⟨areaIndex (0,2,3),true,(410669/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(101903/250000)⟩, ⟨areaIndex (2,3,4),true,(699683/1000000)⟩, ⟨areaIndex (3,5,8),true,(92139/500000)⟩,
   ⟨areaIndex (2,8,9),false,(119627/250000)⟩, ⟨areaIndex (1,2,8),true,(11061/100000)⟩, ⟨areaIndex (4,5,7),true,(127077/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(401547/1000000)⟩, ⟨areaIndex (0,2,8),true,(155603/1000000)⟩, ⟨areaIndex (0,2,7),true,(110057/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 27,[13, 505, 474],⟨areaIndex (0,5,7),true,(333037/1000000)⟩⟩, .regular ⟨.polynomial 72,[47, 17, 6],⟨areaIndex (1,3,5),true,(349721/500000)⟩⟩,
   .regular ⟨.polynomial 69,[18, 62, 476],⟨areaIndex (1,5,7),true,(105541/250000)⟩⟩, .regular ⟨.polynomial 73,[24, 61, 485],⟨areaIndex (2,3,8),true,(321993/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[491, 23, 479],⟨areaIndex (2,4,9),true,(77263/200000)⟩⟩, .regular ⟨.polynomial 2,[525, 507, 76, 75, 42],⟨areaIndex (1,2,4),true,(13987/100000)⟩⟩,
   .regular ⟨.polynomial 3,[526, 4, 524, 76, 43],⟨areaIndex (1,2,5),true,(26751/200000)⟩⟩, .regular ⟨.polynomial 63,[10, 71, 525, 509, 472],⟨areaIndex (0,1,4),true,(119077/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 498, 511, 501, 48],⟨areaIndex (1,2,3),true,(56663/500000)⟩⟩, .regular ⟨.polynomial 5,[10, 509, 520, 511, 46],⟨areaIndex (3,4,7),true,(47187/250000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 510, 521, 8, 47],⟨areaIndex (3,5,7),true,(23171/125000)⟩⟩, .regular ⟨.polynomial 47,[2, 1, 511, 15, 46],⟨areaIndex (2,3,7),true,(19609/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(19609/200000)⟩, ⟨areaIndex (3,5,7),true,(23171/125000)⟩, ⟨areaIndex (3,4,7),true,(47187/250000)⟩,
   ⟨areaIndex (1,2,3),true,(56663/500000)⟩, ⟨areaIndex (0,1,4),true,(119077/1000000)⟩, ⟨areaIndex (1,2,5),true,(26751/200000)⟩,
   ⟨areaIndex (1,2,4),true,(13987/100000)⟩, ⟨areaIndex (2,4,9),true,(77263/200000)⟩, ⟨areaIndex (2,3,8),true,(321993/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(105541/250000)⟩, ⟨areaIndex (1,3,5),true,(349721/500000)⟩, ⟨areaIndex (0,5,7),true,(333037/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 64,[512, 495, 45, 1, 477],⟨areaIndex (3,7,9),true,(393/4000)⟩⟩, .regular ⟨.polynomial 48,[17, 496, 474, 443, 442],⟨areaIndex (3,4,9),true,(217471/500000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 498, 523, 516, 50],⟨areaIndex (1,4,5),true,(12883/100000)⟩⟩, .regular ⟨.polynomial 31,[530, 499, 524, 19, 51],⟨areaIndex (2,4,5),true,(144007/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[527, 13, 15, 516, 46],⟨areaIndex (3,5,7),true,(37181/200000)⟩⟩, .regular ⟨.polynomial 32,[70, 489, 492, 491, 35],⟨areaIndex (7,8,9),true,(13103/125000)⟩⟩,
   .regular ⟨.polynomial 57,[63, 528, 71, 21, 72, 529, 54],⟨areaIndex (1,7,8),true,(14187/100000)⟩⟩, .regular ⟨.polynomial 51,[3, 529, 498, 21, 506, 19, 55],⟨areaIndex (2,5,8),true,(30559/200000)⟩⟩,
   .regular ⟨.polynomial 58,[62, 530, 73, 22, 507, 531, 56],⟨areaIndex (2,7,8),true,(133929/1000000)⟩⟩, .regular ⟨.polynomial 33,[4, 508, 495, 25, 503, 5, 48],⟨areaIndex (3,5,8),true,(93023/500000)⟩⟩,
   .regular ⟨.polynomial 65,[542, 497, 525, 77, 538, 509, 44],⟨areaIndex (0,2,9),true,(52147/500000)⟩⟩, .regular ⟨.polynomial 36,[538, 497, 510, 22, 33, 31, 49],⟨areaIndex (0,4,8),true,(7957/62500)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(7957/62500)⟩, ⟨areaIndex (0,2,9),true,(52147/500000)⟩, ⟨areaIndex (3,5,8),true,(93023/500000)⟩,
   ⟨areaIndex (2,7,8),true,(133929/1000000)⟩, ⟨areaIndex (2,5,8),true,(30559/200000)⟩, ⟨areaIndex (1,7,8),true,(14187/100000)⟩,
   ⟨areaIndex (7,8,9),true,(13103/125000)⟩, ⟨areaIndex (3,5,7),true,(37181/200000)⟩, ⟨areaIndex (2,4,5),true,(144007/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(12883/100000)⟩, ⟨areaIndex (3,4,9),true,(217471/500000)⟩, ⟨areaIndex (3,7,9),true,(393/4000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 70,[18, 498, 511, 21, 31, 32, 50],⟨areaIndex (1,4,8),true,(118123/1000000)⟩⟩, .regular ⟨.polynomial 75,[29, 499, 512, 8, 21, 33, 51],⟨areaIndex (3,4,8),true,(219553/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[30, 500, 510, 5, 10, 508, 455],⟨areaIndex (4,7,8),true,(1253/12500)⟩⟩, .regular ⟨.polynomial 59,[29, 65, 27, 47, 59, 14, 456],⟨areaIndex (0,7,9),true,(102583/500000)⟩⟩,
   .regular ⟨.polynomial 17,[39, 539, 16],⟨areaIndex (0,2,3),true,(411159/1000000)⟩⟩, .regular ⟨.polynomial 38,[539, 5, 3],⟨areaIndex (0,3,4),true,(87973/200000)⟩⟩,
   .regular ⟨.polynomial 18,[540, 43, 8],⟨areaIndex (0,3,5),true,(426083/1000000)⟩⟩, .regular ⟨.polynomial 60,[542, 3, 18],⟨areaIndex (0,3,9),true,(6194/15625)⟩⟩,
   .regular ⟨.polynomial 71,[78, 48, 10],⟨areaIndex (1,3,5),true,(70121/100000)⟩⟩, .regular ⟨.polynomial 19,[533, 14, 515],⟨areaIndex (1,3,8),true,(32787/100000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 15, 7],⟨areaIndex (1,4,7),true,(360233/1000000)⟩⟩, .regular ⟨.polynomial 61,[51, 16, 509],⟨areaIndex (1,5,7),true,(53149/125000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(53149/125000)⟩, ⟨areaIndex (1,4,7),true,(360233/1000000)⟩, ⟨areaIndex (1,3,8),true,(32787/100000)⟩,
   ⟨areaIndex (1,3,5),true,(70121/100000)⟩, ⟨areaIndex (0,3,9),true,(6194/15625)⟩, ⟨areaIndex (0,3,5),true,(426083/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(87973/200000)⟩, ⟨areaIndex (0,2,3),true,(411159/1000000)⟩, ⟨areaIndex (0,7,9),true,(102583/500000)⟩,
   ⟨areaIndex (4,7,8),true,(1253/12500)⟩, ⟨areaIndex (3,4,8),true,(219553/1000000)⟩, ⟨areaIndex (1,4,8),true,(118123/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 40,[24, 15, 518],⟨areaIndex (2,3,8),true,(162487/500000)⟩⟩, .regular ⟨.polynomial 53,[524, 16, 10],⟨areaIndex (2,4,7),true,(327169/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 17, 512],⟨areaIndex (2,5,7),true,(94931/250000)⟩⟩, .regular ⟨.polynomial 66,[65, 48, 77],⟨areaIndex (2,5,9),false,(673363/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[18, 471, 512],⟨areaIndex (3,8,9),false,(31661/62500)⟩⟩, .regular ⟨.polynomial 41,[523, 28, 23],⟨areaIndex (3,8,9),true,(148037/500000)⟩⟩,
   .regular ⟨.polynomial 42,[516, 514, 24],⟨areaIndex (5,7,9),true,(36353/125000)⟩⟩, .regular ⟨.polynomial 21,[13],⟨areaIndex (0,1,3),false,(112027/200000)⟩⟩,
   .regular ⟨.polynomial 21,[47],⟨areaIndex (0,3,4),false,(148097/250000)⟩⟩, .regular ⟨.polynomial 67,[37],⟨areaIndex (1,3,4),false,(880923/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[32],⟨areaIndex (4,5,9),false,(2773/6250)⟩⟩, .support 62 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [15, 3] ⟨areaIndex (1,3,9),true,(179361/1000000)⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(179361/1000000)⟩, ⟨areaIndex (4,5,9),false,(2773/6250)⟩, ⟨areaIndex (1,3,4),false,(880923/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(148097/250000)⟩, ⟨areaIndex (0,1,3),false,(112027/200000)⟩, ⟨areaIndex (5,7,9),true,(36353/125000)⟩,
   ⟨areaIndex (3,8,9),true,(148037/500000)⟩, ⟨areaIndex (3,8,9),false,(31661/62500)⟩, ⟨areaIndex (2,5,9),false,(673363/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(94931/250000)⟩, ⟨areaIndex (2,4,7),true,(327169/1000000)⟩, ⟨areaIndex (2,3,8),true,(162487/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.support 43 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [47, 74] ⟨areaIndex (0,2,5),true,(150243/1000000)⟩, .regular ⟨.polynomial 68,[33],⟨areaIndex (2,3,4),false,(855993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[6, 550, 561, 64, 6],⟨areaIndex (0,1,7),false,(74827/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 551, 562, 65, 520, 6],⟨areaIndex (0,4,7),false,(44443/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 552, 563, 66, 44, 6],⟨areaIndex (1,4,7),false,(568631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[9, 553, 564, 67, 568, 47, 3],⟨areaIndex (2,4,7),false,(255751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[10, 554, 565, 68, 5, 47, 483],⟨areaIndex (2,5,7),false,(558667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[11, 555, 566, 69, 25, 557],⟨areaIndex (3,4,7),true,(19031/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[12, 556, 567, 70, 25, 23],⟨areaIndex (3,5,7),true,(93583/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[5, 30, 562, 33, 49, 4],⟨areaIndex (1,4,8),false,(294531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[12, 2, 23, 558, 49, 62],⟨areaIndex (2,3,7),true,(24587/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[13, 3, 24, 559, 562, 549, 54],⟨areaIndex (2,7,9),true,(24793/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(24793/200000)⟩, ⟨areaIndex (2,3,7),true,(24587/250000)⟩, ⟨areaIndex (1,4,8),false,(294531/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(93583/500000)⟩, ⟨areaIndex (3,4,7),true,(19031/100000)⟩, ⟨areaIndex (2,5,7),false,(558667/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(255751/500000)⟩, ⟨areaIndex (1,4,7),false,(568631/1000000)⟩, ⟨areaIndex (0,4,7),false,(44443/100000)⟩,
   ⟨areaIndex (0,1,7),false,(74827/200000)⟩, ⟨areaIndex (2,3,4),false,(855993/1000000)⟩, ⟨areaIndex (0,2,5),true,(150243/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[14, 34, 35, 26, 563, 550, 55],⟨areaIndex (2,8,9),true,(25271/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[15, 35, 36, 27, 525, 491],⟨areaIndex (4,5,8),false,(2652/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[527, 5, 26, 562, 14, 545],⟨areaIndex (3,7,9),true,(12397/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[13, 37, 550, 26, 56, 30, 48],⟨areaIndex (1,5,8),true,(192279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[493, 7, 25, 5, 584, 67, 582],⟨areaIndex (0,1,7),true,(44943/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[11, 38, 44, 552, 16, 574, 64],⟨areaIndex (0,5,8),true,(7393/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 540, 45, 46, 70, 550, 10],⟨areaIndex (3,4,8),true,(220607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[498, 24, 4, 10, 38, 18, 44],⟨areaIndex (0,2,7),true,(22369/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[499, 540, 26, 46, 39, 19, 45],⟨areaIndex (0,2,8),true,(9871/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[28, 51, 6, 551, 530, 75],⟨areaIndex (2,7,9),false,(199943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[29, 52, 7, 552, 554, 549, 548],⟨areaIndex (4,5,7),true,(63573/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[24, 543, 546, 550, 65, 64, 574],⟨areaIndex (1,2,8),true,(111367/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(111367/1000000)⟩, ⟨areaIndex (4,5,7),true,(63573/500000)⟩, ⟨areaIndex (2,7,9),false,(199943/500000)⟩,
   ⟨areaIndex (0,2,8),true,(9871/62500)⟩, ⟨areaIndex (0,2,7),true,(22369/100000)⟩, ⟨areaIndex (3,4,8),true,(220607/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(7393/50000)⟩, ⟨areaIndex (0,1,7),true,(44943/200000)⟩, ⟨areaIndex (1,5,8),true,(192279/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(12397/125000)⟩, ⟨areaIndex (4,5,8),false,(2652/15625)⟩, ⟨areaIndex (2,8,9),true,(25271/125000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 44,[554, 45],⟨areaIndex (2,3,4),true,(70009/100000)⟩⟩, .regular ⟨.polynomial 0,[8, 584, 573],⟨areaIndex (0,1,3),true,(82143/200000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 585, 15],⟨areaIndex (0,2,3),true,(207519/500000)⟩⟩, .regular ⟨.polynomial 45,[585, 51, 8],⟨areaIndex (0,3,4),true,(440919/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[586, 10, 54],⟨areaIndex (0,3,5),true,(213453/500000)⟩⟩, .regular ⟨.polynomial 27,[11, 582, 551],⟨areaIndex (0,5,7),true,(16693/50000)⟩⟩,
   .regular ⟨.polynomial 72,[44, 14, 56],⟨areaIndex (1,3,5),true,(141239/200000)⟩⟩, .regular ⟨.polynomial 69,[15, 60, 553],⟨areaIndex (1,5,7),true,(427149/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[21, 59, 562],⟨areaIndex (2,3,8),true,(325277/1000000)⟩⟩, .regular ⟨.polynomial 28,[568, 20, 556],⟨areaIndex (2,4,9),true,(48521/125000)⟩⟩,
   .regular ⟨.polynomial 2,[602, 584, 74, 73, 38],⟨areaIndex (1,2,4),true,(14137/100000)⟩⟩, .regular ⟨.polynomial 3,[603, 4, 601, 74, 39],⟨areaIndex (1,2,5),true,(68033/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(68033/500000)⟩, ⟨areaIndex (1,2,4),true,(14137/100000)⟩, ⟨areaIndex (2,4,9),true,(48521/125000)⟩,
   ⟨areaIndex (2,3,8),true,(325277/1000000)⟩, ⟨areaIndex (1,5,7),true,(427149/1000000)⟩, ⟨areaIndex (1,3,5),true,(141239/200000)⟩,
   ⟨areaIndex (0,5,7),true,(16693/50000)⟩, ⟨areaIndex (0,3,5),true,(213453/500000)⟩, ⟨areaIndex (0,3,4),true,(440919/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(207519/500000)⟩, ⟨areaIndex (0,1,3),true,(82143/200000)⟩, ⟨areaIndex (2,3,4),true,(70009/100000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 63,[10, 69, 602, 586, 549],⟨areaIndex (0,1,4),true,(119891/1000000)⟩⟩, .regular ⟨.polynomial 29,[1, 575, 588, 578, 45],⟨areaIndex (1,2,3),true,(57321/500000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 586, 597, 588, 42],⟨areaIndex (3,4,7),true,(38097/200000)⟩⟩, .regular ⟨.polynomial 6,[10, 587, 598, 8, 43],⟨areaIndex (3,5,7),true,(18813/100000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 1, 588, 15, 42],⟨areaIndex (2,3,7),true,(49349/500000)⟩⟩, .regular ⟨.polynomial 64,[589, 572, 41, 1, 554],⟨areaIndex (3,7,9),true,(99351/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[17, 573, 551, 520, 519],⟨areaIndex (3,4,9),true,(217627/500000)⟩⟩, .regular ⟨.polynomial 49,[6, 575, 600, 593, 46],⟨areaIndex (1,4,5),true,(25943/200000)⟩⟩,
   .regular ⟨.polynomial 31,[607, 576, 601, 19, 47],⟨areaIndex (2,4,5),true,(144917/1000000)⟩⟩, .regular ⟨.polynomial 74,[604, 13, 15, 593, 42],⟨areaIndex (3,5,7),true,(94583/500000)⟩⟩,
   .regular ⟨.polynomial 32,[67, 566, 569, 568, 32],⟨areaIndex (7,8,9),true,(105883/1000000)⟩⟩, .regular ⟨.polynomial 57,[60, 605, 68, 21, 70, 606, 50],⟨areaIndex (1,7,8),true,(36149/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(36149/250000)⟩, ⟨areaIndex (7,8,9),true,(105883/1000000)⟩, ⟨areaIndex (3,5,7),true,(94583/500000)⟩,
   ⟨areaIndex (2,4,5),true,(144917/1000000)⟩, ⟨areaIndex (1,4,5),true,(25943/200000)⟩, ⟨areaIndex (3,4,9),true,(217627/500000)⟩,
   ⟨areaIndex (3,7,9),true,(99351/1000000)⟩, ⟨areaIndex (2,3,7),true,(49349/500000)⟩, ⟨areaIndex (3,5,7),true,(18813/100000)⟩,
   ⟨areaIndex (3,4,7),true,(38097/200000)⟩, ⟨areaIndex (1,2,3),true,(57321/500000)⟩, ⟨areaIndex (0,1,4),true,(119891/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 51,[3, 606, 575, 21, 583, 19, 51],⟨areaIndex (2,5,8),true,(9683/62500)⟩⟩, .regular ⟨.polynomial 58,[59, 607, 70, 22, 584, 608, 52],⟨areaIndex (2,7,8),true,(136193/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 585, 572, 25, 580, 5, 44],⟨areaIndex (3,5,8),true,(18803/100000)⟩⟩, .regular ⟨.polynomial 65,[619, 574, 602, 75, 615, 586, 41],⟨areaIndex (0,2,9),true,(106317/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[615, 574, 587, 22, 31, 29, 45],⟨areaIndex (0,4,8),true,(128643/1000000)⟩⟩, .regular ⟨.polynomial 70,[18, 575, 588, 21, 29, 30, 46],⟨areaIndex (1,4,8),true,(23997/200000)⟩⟩,
   .regular ⟨.polynomial 75,[29, 576, 589, 8, 21, 31, 47],⟨areaIndex (3,4,8),true,(222061/1000000)⟩⟩, .regular ⟨.polynomial 37,[30, 577, 587, 5, 10, 585, 532],⟨areaIndex (4,7,8),true,(1572/15625)⟩⟩,
   .regular ⟨.polynomial 59,[29, 61, 27, 44, 55, 14, 533],⟨areaIndex (0,7,9),true,(51971/250000)⟩⟩, .regular ⟨.polynomial 17,[37, 616, 16],⟨areaIndex (0,2,3),true,(103847/250000)⟩⟩,
   .regular ⟨.polynomial 38,[616, 5, 3],⟨areaIndex (0,3,4),true,(55463/125000)⟩⟩, .regular ⟨.polynomial 18,[617, 41, 8],⟨areaIndex (0,3,5),true,(42889/100000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(42889/100000)⟩, ⟨areaIndex (0,3,4),true,(55463/125000)⟩, ⟨areaIndex (0,2,3),true,(103847/250000)⟩,
   ⟨areaIndex (0,7,9),true,(51971/250000)⟩, ⟨areaIndex (4,7,8),true,(1572/15625)⟩, ⟨areaIndex (3,4,8),true,(222061/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(23997/200000)⟩, ⟨areaIndex (0,4,8),true,(128643/1000000)⟩, ⟨areaIndex (0,2,9),true,(106317/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(18803/100000)⟩, ⟨areaIndex (2,7,8),true,(136193/1000000)⟩, ⟨areaIndex (2,5,8),true,(9683/62500)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 60,[619, 3, 18],⟨areaIndex (0,3,9),true,(80047/200000)⟩⟩, .regular ⟨.polynomial 77,[609, 29, 15],⟨areaIndex (1,3,5),true,(141863/200000)⟩⟩,
   .regular ⟨.polynomial 19,[610, 14, 592],⟨areaIndex (1,3,8),true,(82649/250000)⟩⟩, .regular ⟨.polynomial 52,[9, 15, 7],⟨areaIndex (1,4,7),true,(365189/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[48, 16, 586],⟨areaIndex (1,5,7),true,(3439/8000)⟩⟩, .regular ⟨.polynomial 40,[24, 15, 595],⟨areaIndex (2,3,8),true,(327891/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[601, 16, 10],⟨areaIndex (2,4,7),true,(329801/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 17, 589],⟨areaIndex (2,5,7),true,(384121/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[61, 46, 73],⟨areaIndex (2,5,9),false,(667729/1000000)⟩⟩, .regular ⟨.polynomial 76,[18, 548, 589],⟨areaIndex (3,8,9),false,(31537/62500)⟩⟩,
   .regular ⟨.polynomial 41,[600, 28, 23],⟨areaIndex (3,8,9),true,(149117/500000)⟩⟩, .regular ⟨.polynomial 42,[593, 591, 24],⟨areaIndex (5,7,9),true,(291883/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(291883/1000000)⟩, ⟨areaIndex (3,8,9),true,(149117/500000)⟩, ⟨areaIndex (3,8,9),false,(31537/62500)⟩,
   ⟨areaIndex (2,5,9),false,(667729/1000000)⟩, ⟨areaIndex (2,5,7),true,(384121/1000000)⟩, ⟨areaIndex (2,4,7),true,(329801/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(327891/1000000)⟩, ⟨areaIndex (1,5,7),true,(3439/8000)⟩, ⟨areaIndex (1,4,7),true,(365189/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(82649/250000)⟩, ⟨areaIndex (1,3,5),true,(141863/200000)⟩, ⟨areaIndex (0,3,9),true,(80047/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 21,[13],⟨areaIndex (0,1,3),false,(69537/125000)⟩⟩, .regular ⟨.polynomial 21,[47],⟨areaIndex (0,3,4),false,(117857/200000)⟩⟩,
   .regular ⟨.polynomial 67,[37],⟨areaIndex (1,3,4),false,(880109/1000000)⟩⟩, .regular ⟨.polynomial 23,[32],⟨areaIndex (4,5,9),false,(55421/125000)⟩⟩,
   .support 62 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [15, 3] ⟨areaIndex (1,3,9),true,(182591/1000000)⟩, .support 43 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [47, 70] ⟨areaIndex (0,2,5),true,(9471/62500)⟩,
   .regular ⟨.polynomial 68,[53],⟨areaIndex (2,4,5),false,(29991/100000)⟩⟩, .regular ⟨.polynomial 68,[34],⟨areaIndex (2,3,4),false,(855083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[7, 628, 639, 63, 7],⟨areaIndex (0,1,7),false,(46287/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[8, 629, 640, 64, 644, 46, 1],⟨areaIndex (2,4,7),false,(127067/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[9, 630, 641, 65, 4, 46, 559],⟨areaIndex (2,5,7),false,(555661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[10, 631, 642, 66, 24, 633],⟨areaIndex (3,4,7),true,(38453/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(38453/200000)⟩, ⟨areaIndex (2,5,7),false,(555661/1000000)⟩, ⟨areaIndex (2,4,7),false,(127067/250000)⟩,
   ⟨areaIndex (0,1,7),false,(46287/125000)⟩, ⟨areaIndex (2,3,4),false,(855083/1000000)⟩, ⟨areaIndex (2,4,5),false,(29991/100000)⟩,
   ⟨areaIndex (0,2,5),true,(9471/62500)⟩, ⟨areaIndex (1,3,9),true,(182591/1000000)⟩, ⟨areaIndex (4,5,9),false,(55421/125000)⟩,
   ⟨areaIndex (1,3,4),false,(880109/1000000)⟩, ⟨areaIndex (0,3,4),false,(117857/200000)⟩, ⟨areaIndex (0,1,3),false,(69537/125000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[11, 632, 643, 67, 24, 22],⟨areaIndex (3,5,7),true,(190281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[10, 1, 21, 633, 47, 60],⟨areaIndex (2,3,7),true,(99021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 2, 22, 634, 637, 624, 52],⟨areaIndex (2,7,9),true,(12419/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[12, 32, 33, 24, 638, 625, 53],⟨areaIndex (2,8,9),true,(101937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[13, 33, 34, 25, 600, 566],⟨areaIndex (4,5,8),false,(84237/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[602, 4, 24, 637, 12, 620],⟨areaIndex (3,7,9),true,(50181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[10, 35, 625, 24, 54, 28, 46],⟨areaIndex (1,5,8),true,(97201/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[568, 6, 23, 5, 659, 65, 657],⟨areaIndex (0,1,7),true,(113777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[10, 36, 42, 627, 14, 649, 62],⟨areaIndex (0,5,8),true,(148657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[572, 21, 3, 8, 35, 15, 41],⟨areaIndex (0,2,7),true,(226923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[573, 614, 23, 43, 36, 16, 42],⟨areaIndex (0,2,8),true,(160069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[25, 48, 5, 625, 627, 622, 621],⟨areaIndex (4,5,7),true,(127281/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(127281/1000000)⟩, ⟨areaIndex (0,2,8),true,(160069/1000000)⟩, ⟨areaIndex (0,2,7),true,(226923/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(148657/1000000)⟩, ⟨areaIndex (0,1,7),true,(113777/500000)⟩, ⟨areaIndex (1,5,8),true,(97201/500000)⟩,
   ⟨areaIndex (3,7,9),true,(50181/500000)⟩, ⟨areaIndex (4,5,8),false,(84237/500000)⟩, ⟨areaIndex (2,8,9),true,(101937/500000)⟩,
   ⟨areaIndex (2,7,9),true,(12419/100000)⟩, ⟨areaIndex (2,3,7),true,(99021/1000000)⟩, ⟨areaIndex (3,5,7),true,(190281/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[20, 616, 619, 623, 61, 60, 647],⟨areaIndex (1,2,8),true,(112179/1000000)⟩⟩, .regular ⟨.polynomial 44,[627, 41],⟨areaIndex (2,3,4),true,(350229/500000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 657, 646],⟨areaIndex (0,1,3),true,(206777/500000)⟩⟩, .regular ⟨.polynomial 26,[5, 658, 13],⟨areaIndex (0,2,3),true,(6546/15625)⟩⟩,
   .regular ⟨.polynomial 46,[658, 7, 49],⟨areaIndex (0,3,5),true,(429687/1000000)⟩⟩, .regular ⟨.polynomial 27,[8, 654, 623],⟨areaIndex (0,5,7),true,(334657/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[650, 37, 17],⟨areaIndex (1,3,5),true,(178289/250000)⟩⟩, .regular ⟨.polynomial 69,[12, 55, 625],⟨areaIndex (1,5,7),true,(215999/500000)⟩⟩,
   .regular ⟨.polynomial 73,[18, 54, 634],⟨areaIndex (2,3,8),true,(164107/500000)⟩⟩, .regular ⟨.polynomial 28,[640, 17, 628],⟨areaIndex (2,4,9),true,(194937/500000)⟩⟩,
   .regular ⟨.polynomial 2,[674, 656, 69, 68, 33],⟨areaIndex (1,2,4),true,(35699/250000)⟩⟩, .regular ⟨.polynomial 3,[675, 4, 673, 69, 34],⟨areaIndex (1,2,5),true,(34597/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(34597/250000)⟩, ⟨areaIndex (1,2,4),true,(35699/250000)⟩, ⟨areaIndex (2,4,9),true,(194937/500000)⟩,
   ⟨areaIndex (2,3,8),true,(164107/500000)⟩, ⟨areaIndex (1,5,7),true,(215999/500000)⟩, ⟨areaIndex (1,3,5),true,(178289/250000)⟩,
   ⟨areaIndex (0,5,7),true,(334657/1000000)⟩, ⟨areaIndex (0,3,5),true,(429687/1000000)⟩, ⟨areaIndex (0,2,3),true,(6546/15625)⟩,
   ⟨areaIndex (0,1,3),true,(206777/500000)⟩, ⟨areaIndex (2,3,4),true,(350229/500000)⟩, ⟨areaIndex (1,2,8),true,(112179/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 63,[9, 64, 674, 658, 621],⟨areaIndex (0,1,4),true,(12063/100000)⟩⟩, .regular ⟨.polynomial 29,[1, 647, 660, 650, 40],⟨areaIndex (1,2,3),true,(115933/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 658, 669, 7, 37],⟨areaIndex (3,5,7),true,(191057/1000000)⟩⟩, .regular ⟨.polynomial 79,[37, 588, 11, 643, 13],⟨areaIndex (0,3,5),false,(707423/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[660, 643, 35, 1, 625],⟨areaIndex (3,7,9),true,(20101/200000)⟩⟩, .regular ⟨.polynomial 48,[15, 644, 622, 591, 590],⟨areaIndex (3,4,9),true,(87107/200000)⟩⟩,
   .regular ⟨.polynomial 31,[677, 646, 671, 16, 40],⟨areaIndex (2,4,5),true,(72869/500000)⟩⟩, .regular ⟨.polynomial 31,[41, 36, 678, 647, 17],⟨areaIndex (0,4,5),false,(111351/500000)⟩⟩,
   .regular ⟨.polynomial 74,[675, 12, 14, 664, 35],⟨areaIndex (3,5,7),true,(38509/200000)⟩⟩, .regular ⟨.polynomial 32,[61, 637, 640, 639, 28],⟨areaIndex (7,8,9),true,(53437/500000)⟩⟩,
   .regular ⟨.polynomial 57,[54, 676, 62, 19, 64, 677, 44],⟨areaIndex (1,7,8),true,(5887/40000)⟩⟩, .regular ⟨.polynomial 58,[52, 677, 63, 19, 654, 678, 45],⟨areaIndex (2,7,8),true,(138251/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(138251/1000000)⟩, ⟨areaIndex (1,7,8),true,(5887/40000)⟩, ⟨areaIndex (7,8,9),true,(53437/500000)⟩,
   ⟨areaIndex (3,5,7),true,(38509/200000)⟩, ⟨areaIndex (0,4,5),false,(111351/500000)⟩, ⟨areaIndex (2,4,5),true,(72869/500000)⟩,
   ⟨areaIndex (3,4,9),true,(87107/200000)⟩, ⟨areaIndex (3,7,9),true,(20101/200000)⟩, ⟨areaIndex (0,3,5),false,(707423/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(191057/1000000)⟩, ⟨areaIndex (1,2,3),true,(115933/1000000)⟩, ⟨areaIndex (0,1,4),true,(12063/100000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 33,[3, 655, 642, 22, 650, 5, 38],⟨areaIndex (3,5,8),true,(95031/500000)⟩⟩, .regular ⟨.polynomial 36,[684, 643, 656, 19, 26, 25, 38],⟨areaIndex (0,4,8),true,(13/100)⟩⟩,
   .regular ⟨.polynomial 70,[15, 644, 657, 18, 25, 26, 39],⟨areaIndex (1,4,8),true,(60949/500000)⟩⟩, .regular ⟨.polynomial 75,[25, 645, 658, 6, 18, 27, 40],⟨areaIndex (3,4,8),true,(224641/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 646, 656, 4, 9, 654, 601],⟨areaIndex (4,7,8),true,(100941/1000000)⟩⟩, .regular ⟨.polynomial 59,[25, 53, 24, 38, 47, 12, 602],⟨areaIndex (0,7,9),true,(210447/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[684, 4, 2],⟨areaIndex (0,3,4),true,(447641/1000000)⟩⟩, .regular ⟨.polynomial 18,[685, 34, 6],⟨areaIndex (0,3,5),true,(431719/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[687, 2, 15],⟨areaIndex (0,3,9),true,(25247/62500)⟩⟩, .regular ⟨.polynomial 77,[677, 25, 12],⟨areaIndex (1,3,5),true,(717543/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[678, 11, 660],⟨areaIndex (1,3,8),true,(13327/40000)⟩⟩, .regular ⟨.polynomial 52,[8, 12, 6],⟨areaIndex (1,4,7),true,(185007/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(185007/500000)⟩, ⟨areaIndex (1,3,8),true,(13327/40000)⟩, ⟨areaIndex (1,3,5),true,(717543/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(25247/62500)⟩, ⟨areaIndex (0,3,5),true,(431719/1000000)⟩, ⟨areaIndex (0,3,4),true,(447641/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(210447/1000000)⟩, ⟨areaIndex (4,7,8),true,(100941/1000000)⟩, ⟨areaIndex (3,4,8),true,(224641/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(60949/500000)⟩, ⟨areaIndex (0,4,8),true,(13/100)⟩, ⟨areaIndex (3,5,8),true,(95031/500000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 61,[41, 13, 654],⟨areaIndex (1,5,7),true,(434577/1000000)⟩⟩, .regular ⟨.polynomial 53,[668, 13, 8],⟨areaIndex (2,4,7),true,(10381/31250)⟩⟩,
   .regular ⟨.polynomial 42,[656, 654, 16],⟨areaIndex (5,7,9),true,(146437/500000)⟩⟩, .regular ⟨.polynomial 21,[8],⟨areaIndex (0,1,3),false,(552359/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[27],⟨areaIndex (1,3,4),false,(87937/100000)⟩⟩, .support 62 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [8, 1] ⟨areaIndex (1,3,9),true,(92921/500000)⟩,
   .regular ⟨.polynomial 80,[22],⟨areaIndex (0,1,5),false,(111351/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[3, 687, 698, 47, 0, 27],⟨areaIndex (0,5,7),false,(31669/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[4, 688, 699, 48, 31, 3],⟨areaIndex (1,4,7),false,(562943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[5, 689, 700, 49, 707, 654],⟨areaIndex (1,5,7),false,(80061/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[6, 690, 701, 50, 15, 692],⟨areaIndex (3,4,7),true,(194299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 691, 702, 51, 15, 13],⟨areaIndex (3,5,7),true,(193499/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(193499/1000000)⟩, ⟨areaIndex (3,4,7),true,(194299/1000000)⟩, ⟨areaIndex (1,5,7),false,(80061/125000)⟩,
   ⟨areaIndex (1,4,7),false,(562943/1000000)⟩, ⟨areaIndex (0,5,7),false,(31669/62500)⟩, ⟨areaIndex (0,1,5),false,(111351/500000)⟩,
   ⟨areaIndex (1,3,9),true,(92921/500000)⟩, ⟨areaIndex (1,3,4),false,(87937/100000)⟩, ⟨areaIndex (0,1,3),false,(552359/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(146437/500000)⟩, ⟨areaIndex (2,4,7),true,(10381/31250)⟩, ⟨areaIndex (1,5,7),true,(434577/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[4, 666, 697, 51, 710, 2],⟨areaIndex (1,5,8),false,(38831/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[8, 2, 13, 693, 35, 47],⟨areaIndex (2,3,7),true,(49847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 3, 14, 694, 697, 684, 40],⟨areaIndex (2,7,9),true,(31099/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[10, 23, 24, 16, 698, 685, 41],⟨areaIndex (2,8,9),true,(205479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[661, 4, 15, 696, 10, 679],⟨areaIndex (3,7,9),true,(12699/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[628, 14, 0, 5, 627, 629],⟨areaIndex (3,4,7),false,(322423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[629, 15, 1, 6, 629],⟨areaIndex (3,5,7),false,(97789/250000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(97789/250000)⟩, ⟨areaIndex (3,4,7),false,(322423/1000000)⟩, ⟨areaIndex (3,7,9),true,(12699/125000)⟩,
   ⟨areaIndex (2,8,9),true,(205479/1000000)⟩, ⟨areaIndex (2,7,9),true,(31099/250000)⟩, ⟨areaIndex (2,3,7),true,(49847/500000)⟩,
   ⟨areaIndex (1,5,8),false,(38831/100000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(206777/500000)⟩, ⟨areaIndex (0,1,3),false,(552359/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(447641/1000000)⟩, ⟨areaIndex (0,3,5),true,(431719/1000000)⟩, ⟨areaIndex (0,3,5),false,(707423/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(25247/62500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(13327/40000)⟩, ⟨areaIndex (1,4,7),false,(562943/1000000)⟩, ⟨areaIndex (1,5,7),false,(80061/125000)⟩,
   ⟨areaIndex (1,5,8),false,(38831/100000)⟩, ⟨areaIndex (2,3,4),true,(350229/500000)⟩, ⟨areaIndex (2,3,7),true,(49847/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(10381/31250)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(194937/500000)⟩, ⟨areaIndex (2,7,9),true,(31099/250000)⟩, ⟨areaIndex (2,8,9),true,(205479/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(92311/500000)⟩, ⟨areaIndex (3,4,7),true,(194299/1000000)⟩, ⟨areaIndex (3,4,7),false,(322423/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(224641/1000000)⟩, ⟨areaIndex (3,4,9),true,(87107/200000)⟩, ⟨areaIndex (3,5,7),true,(193499/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(97789/250000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(12699/125000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(146437/500000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state54.contains) = true := by decide +kernel
  intro e he
  exact hb55 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmmmmStage0
