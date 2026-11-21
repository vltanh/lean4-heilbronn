module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmmmpStage0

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
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (5,7,9) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(28472119713/50000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(25684973/31250000)⟩,
   ⟨areaIndex (2,4,9),false,(95221811303/125000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(860757061/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(118095955697/125000000000)⟩, ⟨areaIndex (1,4,9),false,(884623/1000000)⟩, ⟨areaIndex (1,3,8),false,(117432490839/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(989269939/1000000000)⟩, ⟨areaIndex (1,3,4),false,(884623/1000000)⟩, ⟨areaIndex (0,5,9),false,(25189/31250)⟩,
   ⟨areaIndex (0,2,3),false,(217087038469/250000000000)⟩, ⟨areaIndex (0,1,4),false,(293631/1000000)⟩, ⟨areaIndex (0,1,3),false,(169112408707/250000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(115377/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(416369/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(115377/1000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(706369/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(76152526287/250000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(80887591293/250000000000)⟩,
   ⟨areaIndex (0,2,4),true,(55750401681/250000000000)⟩, ⟨areaIndex (0,1,9),true,(58197971903/500000000000)⟩, ⟨areaIndex (0,1,7),true,(112266376967/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(115377/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (28472119713/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (25684973/31250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (118095955697/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (884623/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (117432490839/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (25189/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (217087038469/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (76152526287/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (80887591293/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation4 : Relation := .plucker ⟨1,3,4,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 0 2 4 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 0 4 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 2 4 5 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 4 5 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 4 3 5 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 4 0 3 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 1 3 5 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 4 3 5 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 9 1 3 4 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 3 5 1 2 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 4 9 0 1 3 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 4 9 1 3 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 9 2 3 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 9 2 3 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 8 9 1 3 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,1,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,4,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,4,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (3,4,7,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((1),[(3,4,9),(3,8,9)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,4,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,4,7) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (0,5,7) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (1,4,7) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,4,7) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,4,9) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (3,5,9) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 3 1 4 7 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 0 3 2 4 7 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 0 8 1 2 3 4

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 4 8 1 2 3 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 5 7 0 2 4 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 8 9 2 3 4 5

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,4,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,4,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (2,3,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (2,4,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def terms61 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation62 : Relation := .fan (0,2,3) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (0,3,4) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (0,3,5) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 2 4 1 3 8 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 2 4 3 5 7 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 7 9 0 2 3 4

def clause70 : Clause := [(relation70.index facts true).getD []]

def terms71 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation72 : Relation := .fan (1,5,7) 8

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 0 3 2 4 5 8

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (1,3,5,8)

def clause76 : Clause := [(relation76.index facts true).getD []]

def terms77 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause77 : Clause := [(terms77.index facts).getD []]

theorem clause77_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause77).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms77 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms77,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation78 : Relation := .fan (1,3,5) 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 2 7 0 1 3 4

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 4 8 0 2 5 7

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 4 8 1 2 5 7

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (1,3,5,7)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (2,3,8) 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (2,5,9) 8

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨1,0,2,5,7⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 2 5 1 3 8 9

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 5 7 2 3 4 8

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (1,3,4,8)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (1,3,4) 8

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨0,1,2,5,7⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨1,0,2,4,7⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 0 7 1 4 5 8

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .affine (1,5,7,8)

def clause96 : Clause := [(relation96.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hbox hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   clause61_holds S hs,
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   clause71_holds S hs,
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   clause77_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[62, 58, 43],⟨areaIndex (0,1,3),true,(149133/500000)⟩⟩, .regular ⟨.polynomial 1,[66, 56, 64, 61, 14],⟨areaIndex (0,2,5),true,(20017/200000)⟩⟩,
   .regular ⟨.polynomial 2,[67, 47, 66, 50, 16],⟨areaIndex (1,2,4),true,(4519/40000)⟩⟩, .regular ⟨.polynomial 3,[68, 47, 66, 51, 17],⟨areaIndex (1,2,5),true,(54099/500000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 42, 45, 43, 14],⟨areaIndex (1,8,9),true,(28219/200000)⟩⟩, .regular ⟨.polynomial 5,[2, 38, 51, 42, 8],⟨areaIndex (1,2,3),true,(49259/500000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 49, 64, 51, 20],⟨areaIndex (3,4,7),true,(28319/200000)⟩⟩, .regular ⟨.polynomial 7,[1, 32, 52, 40, 12],⟨areaIndex (1,3,9),true,(27063/250000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 25, 38, 33, 11],⟨areaIndex (3,4,8),true,(118787/1000000)⟩⟩, .regular ⟨.polynomial 9,[69, 52, 40, 8, 63, 3, 19],⟨areaIndex (0,2,7),true,(29717/200000)⟩⟩,
   .regular ⟨.polynomial 10,[64, 2, 28, 9, 62, 53, 20],⟨areaIndex (0,7,9),true,(97521/1000000)⟩⟩, .regular ⟨.polynomial 11,[43, 53, 31, 5, 41, 55, 21],⟨areaIndex (2,5,8),true,(23941/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(23941/200000)⟩, ⟨areaIndex (0,7,9),true,(97521/1000000)⟩, ⟨areaIndex (0,2,7),true,(29717/200000)⟩,
   ⟨areaIndex (3,4,8),true,(118787/1000000)⟩, ⟨areaIndex (1,3,9),true,(27063/250000)⟩, ⟨areaIndex (3,4,7),true,(28319/200000)⟩,
   ⟨areaIndex (1,2,3),true,(49259/500000)⟩, ⟨areaIndex (1,8,9),true,(28219/200000)⟩, ⟨areaIndex (1,2,5),true,(54099/500000)⟩,
   ⟨areaIndex (1,2,4),true,(4519/40000)⟩, ⟨areaIndex (0,2,5),true,(20017/200000)⟩, ⟨areaIndex (0,1,3),true,(149133/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[32, 4, 27, 57, 31, 54, 21],⟨areaIndex (4,8,9),true,(102809/1000000)⟩⟩, .regular ⟨.polynomial 13,[28, 58, 34, 53, 37, 52, 20],⟨areaIndex (3,5,8),true,(139979/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[71, 43, 35, 74, 70, 44, 19],⟨areaIndex (0,8,9),true,(132571/1000000)⟩⟩, .regular ⟨.polynomial 15,[59, 45, 1, 12, 57, 47, 20],⟨areaIndex (1,5,8),true,(2043/15625)⟩⟩,
   .regular ⟨.polynomial 16,[31, 53, 37, 48, 40, 46, 19],⟨areaIndex (3,5,8),true,(161043/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 63, 56, 50, 59, 46, 27],⟨areaIndex (2,8,9),true,(55129/500000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 1, 48, 62, 65, 44, 22],⟨areaIndex (1,4,8),true,(94659/1000000)⟩⟩, .regular ⟨.polynomial 19,[18, 37, 62, 71, 77, 57, 20],⟨areaIndex (0,1,7),true,(17073/125000)⟩⟩,
   .regular ⟨.polynomial 20,[63, 7, 43, 58, 62, 38, 21],⟨areaIndex (1,7,8),true,(1337/12500)⟩⟩, .regular ⟨.polynomial 21,[58, 36, 51, 45, 55, 40, 23],⟨areaIndex (3,4,8),true,(141663/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[48, 49, 54, 44, 58, 40, 27],⟨areaIndex (5,7,9),true,(12187/125000)⟩⟩, .regular ⟨.polynomial 23,[68, 38, 49, 18, 63, 44, 32],⟨areaIndex (4,8,9),true,(7013/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(7013/62500)⟩, ⟨areaIndex (5,7,9),true,(12187/125000)⟩, ⟨areaIndex (3,4,8),true,(141663/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(1337/12500)⟩, ⟨areaIndex (0,1,7),true,(17073/125000)⟩, ⟨areaIndex (1,4,8),true,(94659/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(55129/500000)⟩, ⟨areaIndex (3,5,8),true,(161043/1000000)⟩, ⟨areaIndex (1,5,8),true,(2043/15625)⟩,
   ⟨areaIndex (0,8,9),true,(132571/1000000)⟩, ⟨areaIndex (3,5,8),true,(139979/1000000)⟩, ⟨areaIndex (4,8,9),true,(102809/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[4, 82, 67],⟨areaIndex (0,1,3),true,(40323/125000)⟩⟩, .regular ⟨.polynomial 25,[15, 83, 60],⟨areaIndex (0,2,3),true,(66917/200000)⟩⟩,
   .regular ⟨.polynomial 26,[83, 79, 4],⟨areaIndex (0,3,4),true,(327663/1000000)⟩⟩, .regular ⟨.polynomial 27,[84, 77, 10],⟨areaIndex (0,3,5),true,(347043/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[86, 17, 50],⟨areaIndex (0,3,9),true,(283521/1000000)⟩⟩, .regular ⟨.polynomial 29,[82, 14, 5],⟨areaIndex (0,4,9),true,(337779/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[73, 9, 53],⟨areaIndex (1,3,8),true,(1831/6250)⟩⟩, .regular ⟨.polynomial 31,[61, 13, 7],⟨areaIndex (2,4,9),true,(157733/500000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 60, 48],⟨areaIndex (2,5,7),true,(61141/200000)⟩⟩, .regular ⟨.polynomial 33,[26, 55, 51],⟨areaIndex (3,4,9),true,(65519/200000)⟩⟩,
   .regular ⟨.polynomial 34,[7],⟨areaIndex (0,1,3),false,(672337/1000000)⟩⟩, .regular ⟨.polynomial 34,[10],⟨areaIndex (0,3,4),false,(84677/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(84677/125000)⟩, ⟨areaIndex (0,1,3),false,(672337/1000000)⟩, ⟨areaIndex (3,4,9),true,(65519/200000)⟩,
   ⟨areaIndex (2,5,7),true,(61141/200000)⟩, ⟨areaIndex (2,4,9),true,(157733/500000)⟩, ⟨areaIndex (1,3,8),true,(1831/6250)⟩,
   ⟨areaIndex (0,4,9),true,(337779/1000000)⟩, ⟨areaIndex (0,3,9),true,(283521/1000000)⟩, ⟨areaIndex (0,3,5),true,(347043/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(327663/1000000)⟩, ⟨areaIndex (0,2,3),true,(66917/200000)⟩, ⟨areaIndex (0,1,3),true,(40323/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 35 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [57, 44] ⟨areaIndex (1,3,9),true,(7429/62500)⟩, .support 36 ⟨areaIndex (3,4,9), areaIndex (3,8,9), areaIndex (3,4,8), (1023/1000)⟩ [3, 37] ⟨areaIndex (3,4,8),true,(72621/500000)⟩,
   .regular ⟨.polynomial 37,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 38,[76],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[5, 83, 98, 20, 100, 37, 45],⟨areaIndex (2,4,7),false,(288079/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 84, 99, 21, 39, 37, 2],⟨areaIndex (2,5,7),false,(627271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[7, 85, 100, 22, 15, 87],⟨areaIndex (3,4,7),true,(14303/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[8, 86, 101, 23, 15, 87],⟨areaIndex (3,5,7),true,(18/125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[9, 87, 102, 24, 99, 84, 70],⟨areaIndex (4,5,7),true,(19219/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[9, 7, 98, 102, 106, 8, 83],⟨areaIndex (1,8,9),true,(39479/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[57, 61, 31, 96, 19, 72, 12],⟨areaIndex (3,4,8),true,(147141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[58, 62, 32, 97, 101, 2, 65],⟨areaIndex (4,7,8),true,(114969/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(114969/1000000)⟩, ⟨areaIndex (3,4,8),true,(147141/1000000)⟩, ⟨areaIndex (1,8,9),true,(39479/250000)⟩,
   ⟨areaIndex (4,5,7),true,(19219/200000)⟩, ⟨areaIndex (3,5,7),true,(18/125)⟩, ⟨areaIndex (3,4,7),true,(14303/100000)⟩,
   ⟨areaIndex (2,5,7),false,(627271/1000000)⟩, ⟨areaIndex (2,4,7),false,(288079/500000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,4,8),true,(72621/500000)⟩, ⟨areaIndex (1,3,9),true,(7429/62500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[58, 1, 29, 17, 94, 81, 16],⟨areaIndex (2,8,9),true,(166673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[55, 64, 3, 33, 94, 75, 15],⟨areaIndex (3,4,8),true,(37169/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[55, 0, 80, 84, 115, 25, 114],⟨areaIndex (0,1,8),true,(62529/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[56, 1, 81, 85, 45, 61],⟨areaIndex (1,3,8),false,(72097/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[57, 2, 82, 86, 49, 97],⟨areaIndex (1,4,8),true,(100711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[58, 3, 83, 87, 49, 97, 93],⟨areaIndex (1,5,8),true,(173817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[59, 4, 84, 88, 59],⟨areaIndex (2,3,8),false,(581913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 11, 22, 90, 120, 30, 118],⟨areaIndex (0,1,7),true,(170381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[1, 79, 84, 91, 88, 82, 76],⟨areaIndex (4,5,7),true,(1509/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[16, 9, 85, 87, 55, 112, 108],⟨areaIndex (0,5,8),true,(31109/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[60, 73, 9, 46, 95, 84, 24],⟨areaIndex (3,4,8),true,(195169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[60, 77, 81, 16, 42, 79, 74],⟨areaIndex (5,7,8),true,(51059/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(51059/500000)⟩, ⟨areaIndex (3,4,8),true,(195169/1000000)⟩, ⟨areaIndex (0,5,8),true,(31109/250000)⟩,
   ⟨areaIndex (4,5,7),true,(1509/15625)⟩, ⟨areaIndex (0,1,7),true,(170381/1000000)⟩, ⟨areaIndex (2,3,8),false,(581913/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(173817/1000000)⟩, ⟨areaIndex (1,4,8),true,(100711/1000000)⟩, ⟨areaIndex (1,3,8),false,(72097/125000)⟩,
   ⟨areaIndex (0,1,8),true,(62529/500000)⟩, ⟨areaIndex (3,4,8),true,(37169/200000)⟩, ⟨areaIndex (2,8,9),true,(166673/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[83, 12],⟨areaIndex (1,3,4),true,(714819/1000000)⟩⟩, .regular ⟨.polynomial 40,[84, 1],⟨areaIndex (1,3,5),true,(43873/62500)⟩⟩,
   .regular ⟨.polynomial 41,[85, 14],⟨areaIndex (2,3,4),true,(714819/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 121, 106],⟨areaIndex (0,1,3),true,(356381/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[117, 113, 16],⟨areaIndex (0,4,7),true,(300969/1000000)⟩⟩, .regular ⟨.polynomial 43,[7, 114, 5],⟨areaIndex (0,5,7),true,(159777/500000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 45, 18],⟨areaIndex (1,4,7),true,(4033/12500)⟩⟩, .regular ⟨.polynomial 45,[97, 95, 19],⟨areaIndex (2,4,7),true,(300969/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[98, 19, 44],⟨areaIndex (2,4,9),true,(371881/1000000)⟩⟩, .regular ⟨.polynomial 47,[25, 91, 46],⟨areaIndex (3,5,9),true,(10453/31250)⟩⟩,
   .regular ⟨.polynomial 2,[135, 9, 134, 64, 35],⟨areaIndex (1,2,4),true,(57891/500000)⟩⟩, .regular ⟨.polynomial 3,[136, 9, 134, 65, 36],⟨areaIndex (1,2,5),true,(55363/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(55363/500000)⟩, ⟨areaIndex (1,2,4),true,(57891/500000)⟩, ⟨areaIndex (3,5,9),true,(10453/31250)⟩,
   ⟨areaIndex (2,4,9),true,(371881/1000000)⟩, ⟨areaIndex (2,4,7),true,(300969/1000000)⟩, ⟨areaIndex (1,4,7),true,(4033/12500)⟩,
   ⟨areaIndex (0,5,7),true,(159777/500000)⟩, ⟨areaIndex (0,4,7),true,(300969/1000000)⟩, ⟨areaIndex (0,1,3),true,(356381/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(714819/1000000)⟩, ⟨areaIndex (1,3,5),true,(43873/62500)⟩, ⟨areaIndex (1,3,4),true,(714819/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 5,[1, 105, 118, 9, 75],⟨areaIndex (1,2,3),true,(50701/500000)⟩⟩, .regular ⟨.polynomial 48,[133, 99, 128, 10, 37],⟨areaIndex (2,4,5),true,(103/800)⟩⟩,
   .regular ⟨.polynomial 49,[134, 94, 129, 104, 34],⟨areaIndex (0,4,8),true,(96039/1000000)⟩⟩, .regular ⟨.polynomial 50,[4, 16, 14, 105, 80],⟨areaIndex (1,4,8),true,(25871/250000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 133, 28, 12, 0, 134, 40],⟨areaIndex (1,7,8),true,(14873/125000)⟩⟩, .regular ⟨.polynomial 52,[9, 134, 29, 51, 107, 135, 41],⟨areaIndex (2,7,8),true,(110871/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 3, 15, 27, 7, 135, 88],⟨areaIndex (0,2,8),true,(124233/1000000)⟩⟩, .regular ⟨.polynomial 9,[139, 122, 11, 15, 14, 6, 89],⟨areaIndex (0,2,7),true,(22399/125000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 43, 98, 16, 50, 123, 90],⟨areaIndex (0,7,9),true,(14177/125000)⟩⟩, .regular ⟨.polynomial 11,[7, 50, 101, 8, 111, 19, 91],⟨areaIndex (2,5,8),true,(25419/200000)⟩⟩,
   .regular ⟨.polynomial 14,[139, 13, 103, 142, 53, 112, 87],⟨areaIndex (0,8,9),true,(71547/500000)⟩⟩, .regular ⟨.polynomial 16,[98, 20, 104, 9, 13, 113, 86],⟨areaIndex (3,5,8),true,(87629/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(87629/500000)⟩, ⟨areaIndex (0,8,9),true,(71547/500000)⟩, ⟨areaIndex (2,5,8),true,(25419/200000)⟩,
   ⟨areaIndex (0,7,9),true,(14177/125000)⟩, ⟨areaIndex (0,2,7),true,(22399/125000)⟩, ⟨areaIndex (0,2,8),true,(124233/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(110871/1000000)⟩, ⟨areaIndex (1,7,8),true,(14873/125000)⟩, ⟨areaIndex (1,4,8),true,(25871/250000)⟩,
   ⟨areaIndex (0,4,8),true,(96039/1000000)⟩, ⟨areaIndex (2,4,5),true,(103/800)⟩, ⟨areaIndex (1,2,3),true,(50701/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[11, 104, 22, 114, 12, 25, 45],⟨areaIndex (1,4,8),true,(531/5000)⟩⟩, .regular ⟨.polynomial 55,[145, 25, 115, 19, 6, 28, 43],⟨areaIndex (0,4,8),true,(12851/125000)⟩⟩,
   .regular ⟨.polynomial 56,[23, 101, 112, 37, 12, 107, 47],⟨areaIndex (4,8,9),true,(32497/250000)⟩⟩, .regular ⟨.polynomial 26,[144, 1, 28],⟨areaIndex (0,3,4),true,(390977/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[146, 7, 110],⟨areaIndex (0,3,9),true,(37427/125000)⟩⟩, .regular ⟨.polynomial 57,[3, 138, 41],⟨areaIndex (0,4,7),true,(310777/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[133, 13, 113],⟨areaIndex (1,3,8),true,(38123/125000)⟩⟩, .regular ⟨.polynomial 58,[6, 14, 43],⟨areaIndex (1,4,7),true,(340153/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[127, 14, 115],⟨areaIndex (2,3,8),true,(296871/1000000)⟩⟩, .regular ⟨.polynomial 60,[123, 15, 45],⟨areaIndex (2,4,7),true,(7971/25000)⟩⟩,
   .regular ⟨.polynomial 31,[124, 45, 7],⟨areaIndex (2,4,9),true,(389661/1000000)⟩⟩, .regular ⟨.polynomial 34,[7],⟨areaIndex (0,1,3),false,(609023/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(609023/1000000)⟩, ⟨areaIndex (2,4,9),true,(389661/1000000)⟩, ⟨areaIndex (2,4,7),true,(7971/25000)⟩,
   ⟨areaIndex (2,3,8),true,(296871/1000000)⟩, ⟨areaIndex (1,4,7),true,(340153/1000000)⟩, ⟨areaIndex (1,3,8),true,(38123/125000)⟩,
   ⟨areaIndex (0,4,7),true,(310777/1000000)⟩, ⟨areaIndex (0,3,9),true,(37427/125000)⟩, ⟨areaIndex (0,3,4),true,(390977/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(32497/250000)⟩, ⟨areaIndex (0,4,8),true,(12851/125000)⟩, ⟨areaIndex (1,4,8),true,(531/5000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[32],⟨areaIndex (0,3,4),false,(643619/1000000)⟩⟩, .support 61 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [31, 55] ⟨areaIndex (0,2,5),true,(123613/1000000)⟩,
   .support 35 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [119, 46] ⟨areaIndex (1,3,9),true,(121697/1000000)⟩, .regular ⟨.polynomial 38,[36],⟨areaIndex (2,4,5),false,(285181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 143, 158, 44, 163, 109],⟨areaIndex (1,5,7),false,(672939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[5, 144, 159, 45, 161, 30, 106],⟨areaIndex (2,4,7),false,(546143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 145, 160, 46, 4, 30, 63],⟨areaIndex (2,5,7),false,(148553/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[7, 146, 161, 47, 15, 42],⟨areaIndex (3,4,7),true,(168859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[116, 139, 162, 24, 159, 30, 130],⟨areaIndex (4,5,7),true,(24207/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[116, 120, 22, 47, 15, 0, 123],⟨areaIndex (4,7,8),true,(59403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[116, 2, 14, 149, 33, 43],⟨areaIndex (2,3,7),true,(11813/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[117, 3, 15, 150, 153, 140, 12],⟨areaIndex (2,7,9),true,(124187/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(124187/1000000)⟩, ⟨areaIndex (2,3,7),true,(11813/125000)⟩, ⟨areaIndex (4,7,8),true,(59403/500000)⟩,
   ⟨areaIndex (4,5,7),true,(24207/250000)⟩, ⟨areaIndex (3,4,7),true,(168859/1000000)⟩, ⟨areaIndex (2,5,7),false,(148553/250000)⟩,
   ⟨areaIndex (2,4,7),false,(546143/1000000)⟩, ⟨areaIndex (1,5,7),false,(672939/1000000)⟩, ⟨areaIndex (2,4,5),false,(285181/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(121697/1000000)⟩, ⟨areaIndex (0,2,5),true,(123613/1000000)⟩, ⟨areaIndex (0,3,4),false,(643619/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[118, 49, 23, 17, 154, 141, 13],⟨areaIndex (2,8,9),true,(195277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[8, 49, 32, 55, 48, 135, 5],⟨areaIndex (3,4,8),true,(103477/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[115, 6, 16, 3, 175, 46, 174],⟨areaIndex (0,1,7),true,(193017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[116, 1, 141, 18, 39, 49, 151],⟨areaIndex (1,5,8),true,(17621/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[117, 2, 142, 19, 117],⟨areaIndex (2,3,8),false,(140201/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[74, 29, 31, 20, 178, 49, 176],⟨areaIndex (0,1,8),true,(64953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[1, 137, 36, 7, 40, 140, 134],⟨areaIndex (4,5,7),true,(6183/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[13, 9, 37, 145, 17, 170, 49],⟨areaIndex (0,5,8),true,(69119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 56, 38, 34, 53, 142, 12],⟨areaIndex (3,4,8),true,(216087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,7, true⟩,[119, 132, 8, 35, 23, 2, 135],⟨areaIndex (4,7,8),true,(59981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[119, 136, 140, 14, 34, 138, 133],⟨areaIndex (5,7,8),true,(104023/1000000)⟩⟩, .regular ⟨.polynomial 39,[142, 1],⟨areaIndex (1,3,4),true,(179953/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(179953/250000)⟩, ⟨areaIndex (5,7,8),true,(104023/1000000)⟩, ⟨areaIndex (4,7,8),true,(59981/500000)⟩,
   ⟨areaIndex (3,4,8),true,(216087/1000000)⟩, ⟨areaIndex (0,5,8),true,(69119/500000)⟩, ⟨areaIndex (4,5,7),true,(6183/62500)⟩,
   ⟨areaIndex (0,1,8),true,(64953/500000)⟩, ⟨areaIndex (2,3,8),false,(140201/250000)⟩, ⟨areaIndex (1,5,8),true,(17621/100000)⟩,
   ⟨areaIndex (0,1,7),true,(193017/1000000)⟩, ⟨areaIndex (3,4,8),true,(103477/500000)⟩, ⟨areaIndex (2,8,9),true,(195277/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[143, 1],⟨areaIndex (1,3,5),true,(703873/1000000)⟩⟩, .regular ⟨.polynomial 41,[144, 3],⟨areaIndex (2,3,4),true,(179953/250000)⟩⟩,
   .regular ⟨.polynomial 0,[11, 180, 165],⟨areaIndex (0,1,3),true,(379017/1000000)⟩⟩, .regular ⟨.polynomial 62,[43, 181, 16],⟨areaIndex (0,2,3),true,(45837/125000)⟩⟩,
   .regular ⟨.polynomial 63,[181, 38, 7],⟨areaIndex (0,3,4),true,(82379/200000)⟩⟩, .regular ⟨.polynomial 64,[182, 9, 41],⟨areaIndex (0,3,5),true,(12703/31250)⟩⟩,
   .regular ⟨.polynomial 42,[40, 175, 8],⟨areaIndex (0,4,7),true,(31577/100000)⟩⟩, .regular ⟨.polynomial 43,[11, 176, 8],⟨areaIndex (0,5,7),true,(335261/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[43, 51, 10],⟨areaIndex (1,4,7),true,(172573/500000)⟩⟩, .regular ⟨.polynomial 45,[159, 51, 11],⟨areaIndex (2,4,7),true,(323833/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[160, 21, 43],⟨areaIndex (2,4,9),true,(83653/200000)⟩⟩, .regular ⟨.polynomial 2,[196, 11, 195, 58, 35],⟨areaIndex (1,2,4),true,(16141/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(16141/125000)⟩, ⟨areaIndex (2,4,9),true,(83653/200000)⟩, ⟨areaIndex (2,4,7),true,(323833/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(172573/500000)⟩, ⟨areaIndex (0,5,7),true,(335261/1000000)⟩, ⟨areaIndex (0,4,7),true,(31577/100000)⟩,
   ⟨areaIndex (0,3,5),true,(12703/31250)⟩, ⟨areaIndex (0,3,4),true,(82379/200000)⟩, ⟨areaIndex (0,2,3),true,(45837/125000)⟩,
   ⟨areaIndex (0,1,3),true,(379017/1000000)⟩, ⟨areaIndex (2,3,4),true,(179953/250000)⟩, ⟨areaIndex (1,3,5),true,(703873/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 3,[197, 11, 195, 59, 36],⟨areaIndex (1,2,5),true,(15371/125000)⟩⟩, .regular ⟨.polynomial 5,[1, 166, 179, 11, 136],⟨areaIndex (1,2,3),true,(103641/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 177, 192, 14, 38],⟨areaIndex (3,4,7),true,(34563/200000)⟩⟩, .regular ⟨.polynomial 65,[9, 178, 193, 14, 39],⟨areaIndex (3,5,7),true,(169557/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[2, 1, 179, 14, 146],⟨areaIndex (2,3,7),true,(1199/12500)⟩⟩, .regular ⟨.polynomial 67,[201, 163, 192, 17, 40],⟨areaIndex (1,4,5),true,(3017/25000)⟩⟩,
   .regular ⟨.polynomial 48,[198, 164, 193, 16, 41],⟨areaIndex (2,4,5),true,(17029/125000)⟩⟩, .regular ⟨.polynomial 49,[199, 159, 194, 169, 39],⟨areaIndex (0,4,8),true,(2061/20000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 23, 20, 170, 145],⟨areaIndex (1,4,8),true,(27547/250000)⟩⟩, .regular ⟨.polynomial 51,[12, 198, 23, 18, 0, 199, 44],⟨areaIndex (1,7,8),true,(136437/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 199, 24, 18, 172, 200, 45],⟨areaIndex (2,7,8),true,(128577/1000000)⟩⟩, .regular ⟨.polynomial 53,[9, 3, 21, 29, 11, 200, 153],⟨areaIndex (0,2,8),true,(16419/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(16419/125000)⟩, ⟨areaIndex (2,7,8),true,(128577/1000000)⟩, ⟨areaIndex (1,7,8),true,(136437/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(27547/250000)⟩, ⟨areaIndex (0,4,8),true,(2061/20000)⟩, ⟨areaIndex (2,4,5),true,(17029/125000)⟩,
   ⟨areaIndex (1,4,5),true,(3017/25000)⟩, ⟨areaIndex (2,3,7),true,(1199/12500)⟩, ⟨areaIndex (3,5,7),true,(169557/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(34563/200000)⟩, ⟨areaIndex (1,2,3),true,(103641/1000000)⟩, ⟨areaIndex (1,2,5),true,(15371/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 9,[204, 187, 14, 21, 17, 10, 154],⟨areaIndex (0,2,7),true,(39837/200000)⟩⟩, .regular ⟨.polynomial 11,[6, 54, 165, 11, 175, 24, 155],⟨areaIndex (2,5,8),true,(131861/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[203, 15, 167, 206, 57, 176, 151],⟨areaIndex (0,8,9),true,(149823/1000000)⟩⟩, .regular ⟨.polynomial 68,[56, 16, 168, 15, 48, 177, 152],⟨areaIndex (1,8,9),true,(203203/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[12, 178, 29, 26, 171, 9, 46],⟨areaIndex (3,5,8),true,(47293/250000)⟩⟩, .regular ⟨.polynomial 54,[15, 169, 28, 179, 16, 32, 110],⟨areaIndex (1,4,8),true,(22419/200000)⟩⟩,
   .regular ⟨.polynomial 55,[210, 31, 180, 22, 6, 35, 47],⟨areaIndex (0,4,8),true,(56689/500000)⟩⟩, .regular ⟨.polynomial 70,[27, 169, 26, 43, 211, 173, 156],⟨areaIndex (0,7,9),true,(6157/50000)⟩⟩,
   .regular ⟨.polynomial 56,[30, 167, 178, 43, 13, 173, 113],⟨areaIndex (4,8,9),true,(27147/200000)⟩⟩, .regular ⟨.polynomial 26,[210, 2, 36],⟨areaIndex (0,3,4),true,(84493/200000)⟩⟩,
   .regular ⟨.polynomial 28,[212, 2, 176],⟨areaIndex (0,3,9),true,(15457/50000)⟩⟩, .regular ⟨.polynomial 29,[4, 8, 2],⟨areaIndex (0,4,9),true,(49867/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(49867/125000)⟩, ⟨areaIndex (0,3,9),true,(15457/50000)⟩, ⟨areaIndex (0,3,4),true,(84493/200000)⟩,
   ⟨areaIndex (4,8,9),true,(27147/200000)⟩, ⟨areaIndex (0,7,9),true,(6157/50000)⟩, ⟨areaIndex (0,4,8),true,(56689/500000)⟩,
   ⟨areaIndex (1,4,8),true,(22419/200000)⟩, ⟨areaIndex (3,5,8),true,(47293/250000)⟩, ⟨areaIndex (1,8,9),true,(203203/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(149823/1000000)⟩, ⟨areaIndex (2,5,8),true,(131861/1000000)⟩, ⟨areaIndex (0,2,7),true,(39837/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 30,[199, 14, 179],⟨areaIndex (1,3,8),true,(322437/1000000)⟩⟩, .regular ⟨.polynomial 58,[7, 15, 39],⟨areaIndex (1,4,7),true,(184247/500000)⟩⟩,
   .regular ⟨.polynomial 59,[21, 15, 181],⟨areaIndex (2,3,8),true,(317497/1000000)⟩⟩, .regular ⟨.polynomial 60,[189, 16, 41],⟨areaIndex (2,4,7),true,(341539/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[190, 51, 7],⟨areaIndex (2,4,9),true,(106003/250000)⟩⟩, .regular ⟨.polynomial 34,[7],⟨areaIndex (0,1,3),false,(115507/200000)⟩⟩,
   .regular ⟨.polynomial 34,[39],⟨areaIndex (0,3,4),false,(620983/1000000)⟩⟩, .support 71 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [8, 1] ⟨areaIndex (1,3,9),true,(67307/500000)⟩,
   .support 61 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [36, 61] ⟨areaIndex (0,2,5),true,(140523/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[3, 208, 223, 54, 3],⟨areaIndex (0,1,7),false,(78307/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 209, 224, 55, 229, 175],⟨areaIndex (1,5,7),false,(163923/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[5, 210, 225, 56, 227, 35, 172],⟨areaIndex (2,4,7),false,(13171/25000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(13171/25000)⟩, ⟨areaIndex (1,5,7),false,(163923/250000)⟩, ⟨areaIndex (0,1,7),false,(78307/200000)⟩,
   ⟨areaIndex (0,2,5),true,(140523/1000000)⟩, ⟨areaIndex (1,3,9),true,(67307/500000)⟩, ⟨areaIndex (0,3,4),false,(620983/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(115507/200000)⟩, ⟨areaIndex (2,4,9),true,(106003/250000)⟩, ⟨areaIndex (2,4,7),true,(341539/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(317497/1000000)⟩, ⟨areaIndex (1,4,7),true,(184247/500000)⟩, ⟨areaIndex (1,3,8),true,(322437/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 211, 226, 57, 3, 35, 129],⟨areaIndex (2,5,7),false,(35779/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[7, 212, 227, 58, 15, 49],⟨areaIndex (3,4,7),true,(183939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[180, 0, 12, 213, 36, 48],⟨areaIndex (2,3,7),true,(97223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[181, 54, 21, 14, 217, 204, 10],⟨areaIndex (2,8,9),true,(4273/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 53, 30, 60, 52, 198, 2],⟨areaIndex (3,4,8),true,(2711/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[179, 188, 25, 61, 15, 58, 191],⟨areaIndex (4,7,8),true,(121393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[179, 4, 14, 3, 239, 51, 238],⟨areaIndex (0,1,7),true,(41803/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[180, 2, 205, 16, 42, 54, 37],⟨areaIndex (1,5,8),true,(184267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[181, 3, 206, 17, 181],⟨areaIndex (2,3,8),false,(275439/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[138, 28, 31, 18, 242, 54, 240],⟨areaIndex (0,1,8),true,(134581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[1, 201, 35, 7, 39, 204, 198],⟨areaIndex (4,5,7),true,(50149/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[11, 5, 36, 209, 14, 234, 51],⟨areaIndex (0,5,8),true,(29343/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(29343/200000)⟩, ⟨areaIndex (4,5,7),true,(50149/500000)⟩, ⟨areaIndex (0,1,8),true,(134581/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(275439/500000)⟩, ⟨areaIndex (1,5,8),true,(184267/1000000)⟩, ⟨areaIndex (0,1,7),true,(41803/200000)⟩,
   ⟨areaIndex (4,7,8),true,(121393/1000000)⟩, ⟨areaIndex (3,4,8),true,(2711/12500)⟩, ⟨areaIndex (2,8,9),true,(4273/20000)⟩,
   ⟨areaIndex (2,3,7),true,(97223/1000000)⟩, ⟨areaIndex (3,4,7),true,(183939/1000000)⟩, ⟨areaIndex (2,5,7),false,(35779/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 61, 37, 34, 58, 206, 10],⟨areaIndex (3,4,8),true,(45569/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,7, true⟩,[183, 196, 9, 35, 21, 2, 199],⟨areaIndex (4,7,8),true,(123019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[183, 200, 204, 12, 33, 202, 197],⟨areaIndex (5,7,8),true,(105887/1000000)⟩⟩, .regular ⟨.polynomial 39,[206, 1],⟨areaIndex (1,3,4),true,(722869/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[207, 1],⟨areaIndex (1,3,5),true,(705737/1000000)⟩⟩, .regular ⟨.polynomial 41,[208, 3],⟨areaIndex (2,3,4),true,(722869/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[11, 244, 229],⟨areaIndex (0,1,3),true,(79003/200000)⟩⟩, .regular ⟨.polynomial 62,[42, 245, 16],⟨areaIndex (0,2,3),true,(12169/31250)⟩⟩,
   .regular ⟨.polynomial 63,[245, 37, 7],⟨areaIndex (0,3,4),true,(434223/1000000)⟩⟩, .regular ⟨.polynomial 64,[246, 9, 40],⟨areaIndex (0,3,5),true,(428887/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[39, 239, 8],⟨areaIndex (0,4,7),true,(329397/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 240, 8],⟨areaIndex (0,5,7),true,(172801/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(172801/500000)⟩, ⟨areaIndex (0,4,7),true,(329397/1000000)⟩, ⟨areaIndex (0,3,5),true,(428887/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(434223/1000000)⟩, ⟨areaIndex (0,2,3),true,(12169/31250)⟩, ⟨areaIndex (0,1,3),true,(79003/200000)⟩,
   ⟨areaIndex (2,3,4),true,(722869/1000000)⟩, ⟨areaIndex (1,3,5),true,(705737/1000000)⟩, ⟨areaIndex (1,3,4),true,(722869/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(105887/1000000)⟩, ⟨areaIndex (4,7,8),true,(123019/1000000)⟩, ⟨areaIndex (3,4,8),true,(45569/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 44,[42, 50, 10],⟨areaIndex (1,4,7),true,(371551/1000000)⟩⟩, .regular ⟨.polynomial 72,[17, 51, 10],⟨areaIndex (1,5,7),true,(426591/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[224, 51, 12],⟨areaIndex (2,4,7),true,(86149/250000)⟩⟩, .regular ⟨.polynomial 46,[225, 23, 42],⟨areaIndex (2,4,9),true,(88477/200000)⟩⟩,
   .regular ⟨.polynomial 2,[261, 12, 260, 62, 34],⟨areaIndex (1,2,4),true,(137107/1000000)⟩⟩, .regular ⟨.polynomial 3,[262, 12, 260, 63, 35],⟨areaIndex (1,2,5),true,(130333/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[11, 60, 261, 14, 207],⟨areaIndex (0,1,4),true,(116143/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 232, 245, 13, 202],⟨areaIndex (1,2,3),true,(26247/250000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 243, 258, 16, 38],⟨areaIndex (3,4,7),true,(7453/40000)⟩⟩, .regular ⟨.polynomial 66,[1, 0, 244, 15, 211],⟨areaIndex (2,3,7),true,(24527/250000)⟩⟩,
   .regular ⟨.polynomial 67,[3, 228, 257, 18, 39],⟨areaIndex (1,4,5),true,(31413/250000)⟩⟩, .regular ⟨.polynomial 48,[263, 229, 258, 17, 40],⟨areaIndex (2,4,5),true,(28331/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(28331/200000)⟩, ⟨areaIndex (1,4,5),true,(31413/250000)⟩, ⟨areaIndex (2,3,7),true,(24527/250000)⟩,
   ⟨areaIndex (3,4,7),true,(7453/40000)⟩, ⟨areaIndex (1,2,3),true,(26247/250000)⟩, ⟨areaIndex (0,1,4),true,(116143/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(130333/1000000)⟩, ⟨areaIndex (1,2,4),true,(137107/1000000)⟩, ⟨areaIndex (2,4,9),true,(88477/200000)⟩,
   ⟨areaIndex (2,4,7),true,(86149/250000)⟩, ⟨areaIndex (1,5,7),true,(426591/1000000)⟩, ⟨areaIndex (1,4,7),true,(371551/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 50,[7, 23, 20, 234, 209],⟨areaIndex (1,4,8),true,(57197/500000)⟩⟩, .regular ⟨.polynomial 74,[263, 11, 13, 248, 39],⟨areaIndex (3,5,7),true,(22927/125000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 263, 24, 19, 1, 264, 43],⟨areaIndex (1,7,8),true,(15103/100000)⟩⟩, .regular ⟨.polynomial 75,[3, 264, 227, 19, 237, 17, 44],⟨areaIndex (2,5,8),true,(35941/250000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 265, 26, 20, 238, 266, 45],⟨areaIndex (2,7,8),true,(71339/500000)⟩⟩, .regular ⟨.polynomial 53,[9, 58, 23, 31, 12, 266, 219],⟨areaIndex (0,2,8),true,(68921/500000)⟩⟩,
   .regular ⟨.polynomial 9,[270, 253, 15, 23, 19, 10, 220],⟨areaIndex (0,2,7),true,(216411/1000000)⟩⟩, .regular ⟨.polynomial 10,[20, 47, 229, 24, 55, 254, 221],⟨areaIndex (0,7,9),true,(16699/125000)⟩⟩,
   .regular ⟨.polynomial 14,[269, 16, 233, 272, 57, 242, 217],⟨areaIndex (0,8,9),true,(3837/25000)⟩⟩, .regular ⟨.polynomial 68,[56, 17, 234, 16, 49, 243, 218],⟨areaIndex (1,8,9),true,(224701/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[8, 244, 31, 28, 237, 10, 46],⟨areaIndex (3,5,8),true,(50667/250000)⟩⟩, .regular ⟨.polynomial 54,[15, 235, 30, 245, 17, 34, 176],⟨areaIndex (1,4,8),true,(28967/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(28967/250000)⟩, ⟨areaIndex (3,5,8),true,(50667/250000)⟩, ⟨areaIndex (1,8,9),true,(224701/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(3837/25000)⟩, ⟨areaIndex (0,7,9),true,(16699/125000)⟩, ⟨areaIndex (0,2,7),true,(216411/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(68921/500000)⟩, ⟨areaIndex (2,7,8),true,(71339/500000)⟩, ⟨areaIndex (2,5,8),true,(35941/250000)⟩,
   ⟨areaIndex (1,7,8),true,(15103/100000)⟩, ⟨areaIndex (3,5,7),true,(22927/125000)⟩, ⟨areaIndex (1,4,8),true,(57197/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 55,[276, 33, 246, 24, 6, 37, 47],⟨areaIndex (0,4,8),true,(121543/1000000)⟩⟩, .regular ⟨.polynomial 56,[31, 232, 243, 45, 13, 238, 178],⟨areaIndex (4,8,9),true,(349/2500)⟩⟩,
   .regular ⟨.polynomial 26,[275, 1, 37],⟨areaIndex (0,3,4),true,(110597/250000)⟩⟩, .regular ⟨.polynomial 27,[276, 39, 4],⟨areaIndex (0,3,5),true,(442383/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[278, 8, 242],⟨areaIndex (0,3,9),true,(39949/125000)⟩⟩, .regular ⟨.polynomial 29,[4, 8, 3],⟨areaIndex (0,4,9),true,(414623/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[65, 46, 7],⟨areaIndex (1,3,5),true,(177343/250000)⟩⟩, .regular ⟨.polynomial 30,[266, 16, 246],⟨areaIndex (1,3,8),true,(33703/100000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 17, 42],⟨areaIndex (1,4,7),true,(389917/1000000)⟩⟩, .regular ⟨.polynomial 59,[23, 16, 248],⟨areaIndex (2,3,8),true,(166893/500000)⟩⟩,
   .regular ⟨.polynomial 60,[256, 17, 44],⟨areaIndex (2,4,7),true,(358697/1000000)⟩⟩, .regular ⟨.polynomial 31,[257, 55, 9],⟨areaIndex (2,4,9),true,(357/800)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(357/800)⟩, ⟨areaIndex (2,4,7),true,(358697/1000000)⟩, ⟨areaIndex (2,3,8),true,(166893/500000)⟩,
   ⟨areaIndex (1,4,7),true,(389917/1000000)⟩, ⟨areaIndex (1,3,8),true,(33703/100000)⟩, ⟨areaIndex (1,3,5),true,(177343/250000)⟩,
   ⟨areaIndex (0,4,9),true,(414623/1000000)⟩, ⟨areaIndex (0,3,9),true,(39949/125000)⟩, ⟨areaIndex (0,3,5),true,(442383/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(110597/250000)⟩, ⟨areaIndex (4,8,9),true,(349/2500)⟩, ⟨areaIndex (0,4,8),true,(121543/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 32,[20, 19, 45],⟨areaIndex (2,5,7),true,(392329/1000000)⟩⟩, .regular ⟨.polynomial 34,[10],⟨areaIndex (0,1,3),false,(139403/250000)⟩⟩,
   .regular ⟨.polynomial 34,[43],⟨areaIndex (0,3,4),false,(120997/200000)⟩⟩, .regular ⟨.polynomial 77,[32],⟨areaIndex (1,3,4),false,(883857/1000000)⟩⟩,
   .support 71 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [11, 2] ⟨areaIndex (1,3,9),true,(14539/100000)⟩, .support 61 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [41, 64] ⟨areaIndex (0,2,5),true,(30441/200000)⟩,
   .regular ⟨.polynomial 38,[30],⟨areaIndex (2,3,4),false,(171669/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[5, 278, 293, 60, 5],⟨areaIndex (0,1,7),false,(92903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[6, 279, 294, 61, 296, 39, 1],⟨areaIndex (2,4,7),false,(127993/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[7, 280, 295, 62, 3, 39, 198],⟨areaIndex (2,5,7),false,(278667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[8, 281, 296, 63, 19, 54],⟨areaIndex (3,4,7),true,(24293/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[9, 282, 297, 64, 19, 16],⟨areaIndex (3,5,7),true,(48023/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(48023/250000)⟩, ⟨areaIndex (3,4,7),true,(24293/125000)⟩, ⟨areaIndex (2,5,7),false,(278667/500000)⟩,
   ⟨areaIndex (2,4,7),false,(127993/250000)⟩, ⟨areaIndex (0,1,7),false,(92903/250000)⟩, ⟨areaIndex (2,3,4),false,(171669/200000)⟩,
   ⟨areaIndex (0,2,5),true,(30441/200000)⟩, ⟨areaIndex (1,3,9),true,(14539/100000)⟩, ⟨areaIndex (1,3,4),false,(883857/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(120997/200000)⟩, ⟨areaIndex (0,1,3),false,(139403/250000)⟩, ⟨areaIndex (2,5,7),true,(392329/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[8, 1, 15, 283, 40, 54],⟨areaIndex (2,3,7),true,(19829/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[9, 60, 25, 17, 287, 274, 13],⟨areaIndex (2,8,9),true,(2277/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[248, 257, 28, 66, 17, 63, 260],⟨areaIndex (4,7,8),true,(123963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[8, 62, 273, 17, 45, 20, 40],⟨areaIndex (1,5,8),true,(190139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 63, 274, 18, 9],⟨areaIndex (2,3,8),false,(43/80)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[206, 5, 16, 4, 310, 58, 308],⟨areaIndex (0,1,7),true,(111819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[1, 269, 37, 5, 42, 272, 266],⟨areaIndex (4,5,7),true,(50709/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[10, 4, 38, 277, 13, 302, 55],⟨areaIndex (0,5,8),true,(7661/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 65, 39, 40, 62, 274, 9],⟨areaIndex (3,4,8),true,(238809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,7, true⟩,[251, 264, 7, 41, 22, 2, 267],⟨areaIndex (4,7,8),true,(25079/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[251, 268, 272, 11, 50, 53, 296],⟨areaIndex (1,2,7),true,(100517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[252, 269, 273, 12, 36, 271, 266],⟨areaIndex (5,7,8),true,(6731/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(6731/62500)⟩, ⟨areaIndex (1,2,7),true,(100517/1000000)⟩, ⟨areaIndex (4,7,8),true,(25079/200000)⟩,
   ⟨areaIndex (3,4,8),true,(238809/1000000)⟩, ⟨areaIndex (0,5,8),true,(7661/50000)⟩, ⟨areaIndex (4,5,7),true,(50709/500000)⟩,
   ⟨areaIndex (0,1,7),true,(111819/500000)⟩, ⟨areaIndex (2,3,8),false,(43/80)⟩, ⟨areaIndex (1,5,8),true,(190139/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(123963/1000000)⟩, ⟨areaIndex (2,8,9),true,(2277/10000)⟩, ⟨areaIndex (2,3,7),true,(19829/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 39,[275, 2],⟨areaIndex (1,3,4),true,(145049/200000)⟩⟩, .regular ⟨.polynomial 41,[276, 3],⟨areaIndex (2,3,4),true,(145049/200000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 312, 297],⟨areaIndex (0,1,3),true,(204819/500000)⟩⟩, .regular ⟨.polynomial 62,[44, 313, 14],⟨areaIndex (0,2,3),true,(102139/250000)⟩⟩,
   .regular ⟨.polynomial 63,[313, 39, 7],⟨areaIndex (0,3,4),true,(56669/125000)⟩⟩, .regular ⟨.polynomial 64,[314, 9, 42],⟨areaIndex (0,3,5),true,(56111/125000)⟩⟩,
   .regular ⟨.polynomial 42,[41, 307, 8],⟨areaIndex (0,4,7),true,(169969/500000)⟩⟩, .regular ⟨.polynomial 43,[11, 308, 7],⟨areaIndex (0,5,7),true,(88479/250000)⟩⟩,
   .regular ⟨.polynomial 78,[36, 16, 45],⟨areaIndex (1,3,5),true,(729837/1000000)⟩⟩, .regular ⟨.polynomial 44,[45, 54, 11],⟨areaIndex (1,4,7),true,(392293/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[18, 55, 10],⟨areaIndex (1,5,7),true,(89773/200000)⟩⟩, .regular ⟨.polynomial 45,[293, 54, 13],⟨areaIndex (2,4,7),true,(361073/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(361073/1000000)⟩, ⟨areaIndex (1,5,7),true,(89773/200000)⟩, ⟨areaIndex (1,4,7),true,(392293/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(729837/1000000)⟩, ⟨areaIndex (0,5,7),true,(88479/250000)⟩, ⟨areaIndex (0,4,7),true,(169969/500000)⟩,
   ⟨areaIndex (0,3,5),true,(56111/125000)⟩, ⟨areaIndex (0,3,4),true,(56669/125000)⟩, ⟨areaIndex (0,2,3),true,(102139/250000)⟩,
   ⟨areaIndex (0,1,3),true,(204819/500000)⟩, ⟨areaIndex (2,3,4),true,(145049/200000)⟩, ⟨areaIndex (1,3,4),true,(145049/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 46,[294, 22, 46],⟨areaIndex (2,4,9),true,(4603/10000)⟩⟩, .regular ⟨.polynomial 2,[330, 12, 66, 65, 35],⟨areaIndex (1,2,4),true,(5713/40000)⟩⟩,
   .regular ⟨.polynomial 3,[331, 5, 329, 66, 36],⟨areaIndex (1,2,5),true,(69617/500000)⟩⟩, .regular ⟨.polynomial 73,[12, 64, 330, 14, 276],⟨areaIndex (0,1,4),true,(120209/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 301, 314, 14, 271],⟨areaIndex (1,2,3),true,(13247/125000)⟩⟩, .regular ⟨.polynomial 6,[12, 312, 327, 16, 39],⟨areaIndex (3,4,7),true,(196569/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[1, 0, 313, 16, 38],⟨areaIndex (2,3,7),true,(99879/1000000)⟩⟩, .regular ⟨.polynomial 67,[3, 297, 326, 18, 40],⟨areaIndex (1,4,5),true,(25993/200000)⟩⟩,
   .regular ⟨.polynomial 48,[332, 298, 327, 18, 41],⟨areaIndex (2,4,5),true,(145767/1000000)⟩⟩, .regular ⟨.polynomial 50,[7, 24, 20, 303, 38],⟨areaIndex (1,4,8),true,(23663/200000)⟩⟩,
   .regular ⟨.polynomial 74,[332, 11, 14, 317, 38],⟨areaIndex (3,5,7),true,(25113/125000)⟩⟩, .regular ⟨.polynomial 51,[13, 332, 25, 20, 1, 333, 44],⟨areaIndex (1,7,8),true,(163397/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(163397/1000000)⟩, ⟨areaIndex (3,5,7),true,(25113/125000)⟩, ⟨areaIndex (1,4,8),true,(23663/200000)⟩,
   ⟨areaIndex (2,4,5),true,(145767/1000000)⟩, ⟨areaIndex (1,4,5),true,(25993/200000)⟩, ⟨areaIndex (2,3,7),true,(99879/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(196569/1000000)⟩, ⟨areaIndex (1,2,3),true,(13247/125000)⟩, ⟨areaIndex (0,1,4),true,(120209/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(69617/500000)⟩, ⟨areaIndex (1,2,4),true,(5713/40000)⟩, ⟨areaIndex (2,4,9),true,(4603/10000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 75,[3, 333, 296, 20, 306, 18, 45],⟨areaIndex (2,5,8),true,(19277/125000)⟩⟩, .regular ⟨.polynomial 52,[13, 334, 27, 21, 307, 335, 46],⟨areaIndex (2,7,8),true,(77241/500000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 45, 296, 23, 56, 321, 46],⟨areaIndex (0,7,9),true,(142647/1000000)⟩⟩, .regular ⟨.polynomial 68,[55, 14, 300, 13, 46, 309, 44],⟨areaIndex (1,8,9),true,(121457/500000)⟩⟩,
   .regular ⟨.polynomial 69,[5, 310, 28, 26, 303, 7, 43],⟨areaIndex (3,5,8),true,(53883/250000)⟩⟩, .regular ⟨.polynomial 79,[26, 17, 24, 30, 13, 10, 49],⟨areaIndex (0,2,7),true,(116243/500000)⟩⟩,
   .regular ⟨.polynomial 80,[48, 32, 22, 312, 0, 302, 44],⟨areaIndex (0,4,8),true,(26419/200000)⟩⟩, .regular ⟨.polynomial 81,[16, 33, 20, 313, 32, 303, 45],⟨areaIndex (1,4,8),true,(122999/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[30, 299, 310, 42, 11, 305, 245],⟨areaIndex (4,8,9),true,(2851/20000)⟩⟩, .regular ⟨.polynomial 26,[342, 2, 36],⟨areaIndex (0,3,4),true,(14497/31250)⟩⟩,
   .regular ⟨.polynomial 27,[343, 38, 5],⟨areaIndex (0,3,5),true,(57719/125000)⟩⟩, .regular ⟨.polynomial 28,[345, 8, 309],⟨areaIndex (0,3,9),true,(328647/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(328647/1000000)⟩, ⟨areaIndex (0,3,5),true,(57719/125000)⟩, ⟨areaIndex (0,3,4),true,(14497/31250)⟩,
   ⟨areaIndex (4,8,9),true,(2851/20000)⟩, ⟨areaIndex (1,4,8),true,(122999/1000000)⟩, ⟨areaIndex (0,4,8),true,(26419/200000)⟩,
   ⟨areaIndex (0,2,7),true,(116243/500000)⟩, ⟨areaIndex (3,5,8),true,(53883/250000)⟩, ⟨areaIndex (1,8,9),true,(121457/500000)⟩,
   ⟨areaIndex (0,7,9),true,(142647/1000000)⟩, ⟨areaIndex (2,7,8),true,(77241/500000)⟩, ⟨areaIndex (2,5,8),true,(19277/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 82,[331, 25, 13],⟨areaIndex (1,3,5),true,(742769/1000000)⟩⟩, .regular ⟨.polynomial 30,[332, 13, 312],⟨areaIndex (1,3,8),true,(349397/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[6, 14, 40],⟨areaIndex (1,4,7),true,(411791/1000000)⟩⟩, .regular ⟨.polynomial 59,[20, 13, 314],⟨areaIndex (2,3,8),true,(347361/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[322, 14, 42],⟨areaIndex (2,4,7),true,(372877/1000000)⟩⟩, .regular ⟨.polynomial 31,[323, 51, 8],⟨areaIndex (2,4,9),true,(1853/4000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 16, 42],⟨areaIndex (2,5,7),true,(208197/500000)⟩⟩, .regular ⟨.polynomial 34,[9],⟨areaIndex (0,1,3),false,(16753/31250)⟩⟩,
   .regular ⟨.polynomial 34,[41],⟨areaIndex (0,3,4),false,(295181/500000)⟩⟩, .regular ⟨.polynomial 77,[29],⟨areaIndex (1,3,4),false,(879791/1000000)⟩⟩,
   .support 71 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [10, 2] ⟨areaIndex (1,3,9),true,(156421/1000000)⟩, .support 61 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [39, 61] ⟨areaIndex (0,2,5),true,(161101/1000000)⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(161101/1000000)⟩, ⟨areaIndex (1,3,9),true,(156421/1000000)⟩, ⟨areaIndex (1,3,4),false,(879791/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(295181/500000)⟩, ⟨areaIndex (0,1,3),false,(16753/31250)⟩, ⟨areaIndex (2,5,7),true,(208197/500000)⟩,
   ⟨areaIndex (2,4,9),true,(1853/4000)⟩, ⟨areaIndex (2,4,7),true,(372877/1000000)⟩, ⟨areaIndex (2,3,8),true,(347361/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(411791/1000000)⟩, ⟨areaIndex (1,3,8),true,(349397/1000000)⟩, ⟨areaIndex (1,3,5),true,(742769/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 38,[27],⟨areaIndex (2,3,4),false,(854233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[5, 344, 359, 55, 5],⟨areaIndex (0,1,7),false,(21881/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[6, 345, 360, 56, 362, 36, 1],⟨areaIndex (2,4,7),false,(494393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[7, 346, 361, 57, 3, 36, 264],⟨areaIndex (2,5,7),false,(540213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[8, 347, 362, 58, 18, 51],⟨areaIndex (3,4,7),true,(206289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[9, 348, 363, 59, 18, 16],⟨areaIndex (3,5,7),true,(41791/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[8, 1, 15, 349, 37, 52],⟨areaIndex (2,3,7),true,(12689/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[9, 58, 23, 17, 353, 340, 13],⟨areaIndex (2,8,9),true,(240039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[314, 323, 28, 64, 17, 61, 326],⟨areaIndex (4,7,8),true,(25309/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[8, 60, 339, 17, 42, 20, 37],⟨areaIndex (1,5,8),true,(199271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 61, 340, 18, 9],⟨areaIndex (2,3,8),false,(65303/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[272, 5, 16, 4, 376, 56, 374],⟨areaIndex (0,1,7),true,(47673/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(47673/200000)⟩, ⟨areaIndex (2,3,8),false,(65303/125000)⟩, ⟨areaIndex (1,5,8),true,(199271/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(25309/200000)⟩, ⟨areaIndex (2,8,9),true,(240039/1000000)⟩, ⟨areaIndex (2,3,7),true,(12689/125000)⟩,
   ⟨areaIndex (3,5,7),true,(41791/200000)⟩, ⟨areaIndex (3,4,7),true,(206289/1000000)⟩, ⟨areaIndex (2,5,7),false,(540213/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(494393/1000000)⟩, ⟨areaIndex (0,1,7),false,(21881/62500)⟩, ⟨areaIndex (2,3,4),false,(854233/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[1, 335, 34, 5, 39, 338, 332],⟨areaIndex (4,5,7),true,(102393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[10, 4, 35, 343, 13, 368, 53],⟨areaIndex (0,5,8),true,(159511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 62, 36, 37, 60, 340, 9],⟨areaIndex (3,4,8),true,(31423/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,7, true⟩,[317, 330, 7, 38, 22, 2, 333],⟨areaIndex (4,7,8),true,(127411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[317, 334, 338, 11, 47, 50, 362],⟨areaIndex (1,2,7),true,(20283/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[318, 335, 339, 12, 36, 337, 332],⟨areaIndex (5,7,8),true,(109419/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[341, 2],⟨areaIndex (1,3,4),true,(727261/1000000)⟩⟩, .regular ⟨.polynomial 41,[342, 3],⟨areaIndex (2,3,4),true,(727261/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 378, 363],⟨areaIndex (0,1,3),true,(84873/200000)⟩⟩, .regular ⟨.polynomial 62,[39, 379, 14],⟨areaIndex (0,2,3),true,(213499/500000)⟩⟩,
   .regular ⟨.polynomial 63,[379, 39, 7],⟨areaIndex (0,3,4),true,(476479/1000000)⟩⟩, .regular ⟨.polynomial 64,[380, 9, 42],⟨areaIndex (0,3,5),true,(468043/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(468043/1000000)⟩, ⟨areaIndex (0,3,4),true,(476479/1000000)⟩, ⟨areaIndex (0,2,3),true,(213499/500000)⟩,
   ⟨areaIndex (0,1,3),true,(84873/200000)⟩, ⟨areaIndex (2,3,4),true,(727261/1000000)⟩, ⟨areaIndex (1,3,4),true,(727261/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(109419/1000000)⟩, ⟨areaIndex (1,2,7),true,(20283/200000)⟩, ⟨areaIndex (4,7,8),true,(127411/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(31423/125000)⟩, ⟨areaIndex (0,5,8),true,(159511/1000000)⟩, ⟨areaIndex (4,5,7),true,(102393/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 43,[10, 373, 6],⟨areaIndex (0,5,7),true,(36193/100000)⟩⟩, .regular ⟨.polynomial 44,[41, 49, 9],⟨areaIndex (1,4,7),true,(413807/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[16, 50, 8],⟨areaIndex (1,5,7),true,(472087/1000000)⟩⟩, .regular ⟨.polynomial 83,[20, 49, 350],⟨areaIndex (2,3,8),true,(174497/500000)⟩⟩,
   .regular ⟨.polynomial 45,[358, 50, 12],⟨areaIndex (2,4,7),true,(374893/1000000)⟩⟩, .regular ⟨.polynomial 84,[52, 21, 344],⟨areaIndex (2,5,9),true,(97451/200000)⟩⟩,
   .regular ⟨.polynomial 2,[395, 11, 62, 61, 34],⟨areaIndex (1,2,4),true,(5997/40000)⟩⟩, .regular ⟨.polynomial 85,[396, 4, 394, 14, 29],⟨areaIndex (1,2,5),true,(30469/200000)⟩⟩,
   .regular ⟨.polynomial 73,[11, 60, 395, 13, 341],⟨areaIndex (0,1,4),true,(124119/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 366, 379, 13, 336],⟨areaIndex (1,2,3),true,(107089/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 377, 392, 15, 38],⟨areaIndex (3,4,7),true,(10441/50000)⟩⟩, .regular ⟨.polynomial 86,[38, 296, 13, 361, 15],⟨areaIndex (0,3,5),false,(10651/15625)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(10651/15625)⟩, ⟨areaIndex (3,4,7),true,(10441/50000)⟩, ⟨areaIndex (1,2,3),true,(107089/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(124119/1000000)⟩, ⟨areaIndex (1,2,5),true,(30469/200000)⟩, ⟨areaIndex (1,2,4),true,(5997/40000)⟩,
   ⟨areaIndex (2,5,9),true,(97451/200000)⟩, ⟨areaIndex (2,4,7),true,(374893/1000000)⟩, ⟨areaIndex (2,3,8),true,(174497/500000)⟩,
   ⟨areaIndex (1,5,7),true,(472087/1000000)⟩, ⟨areaIndex (1,4,7),true,(413807/1000000)⟩, ⟨areaIndex (0,5,7),true,(36193/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 66,[2, 1, 379, 16, 38],⟨areaIndex (2,3,7),true,(51147/500000)⟩⟩, .regular ⟨.polynomial 67,[4, 363, 392, 18, 40],⟨areaIndex (1,4,5),true,(67059/500000)⟩⟩,
   .regular ⟨.polynomial 48,[398, 364, 393, 18, 41],⟨areaIndex (2,4,5),true,(29939/200000)⟩⟩, .regular ⟨.polynomial 50,[8, 24, 20, 369, 38],⟨areaIndex (1,4,8),true,(3853/31250)⟩⟩,
   .regular ⟨.polynomial 74,[398, 13, 15, 383, 38],⟨areaIndex (3,5,7),true,(221549/1000000)⟩⟩, .regular ⟨.polynomial 51,[15, 398, 25, 20, 1, 399, 44],⟨areaIndex (1,7,8),true,(35239/200000)⟩⟩,
   .regular ⟨.polynomial 75,[3, 399, 362, 20, 372, 18, 45],⟨areaIndex (2,5,8),true,(164577/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 400, 27, 21, 373, 401, 46],⟨areaIndex (2,7,8),true,(165861/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[3, 374, 26, 24, 367, 5, 41],⟨areaIndex (3,5,8),true,(230791/1000000)⟩⟩, .regular ⟨.polynomial 87,[55, 15, 366, 13, 46, 2, 306],⟨areaIndex (1,8,9),true,(262947/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[25, 17, 23, 29, 13, 9, 48],⟨areaIndex (0,2,7),true,(31273/125000)⟩⟩, .regular ⟨.polynomial 80,[47, 31, 22, 377, 0, 367, 43],⟨areaIndex (0,4,8),true,(71687/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(71687/500000)⟩, ⟨areaIndex (0,2,7),true,(31273/125000)⟩, ⟨areaIndex (1,8,9),true,(262947/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(230791/1000000)⟩, ⟨areaIndex (2,7,8),true,(165861/1000000)⟩, ⟨areaIndex (2,5,8),true,(164577/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(35239/200000)⟩, ⟨areaIndex (3,5,7),true,(221549/1000000)⟩, ⟨areaIndex (1,4,8),true,(3853/31250)⟩,
   ⟨areaIndex (2,4,5),true,(29939/200000)⟩, ⟨areaIndex (1,4,5),true,(67059/500000)⟩, ⟨areaIndex (2,3,7),true,(51147/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 81,[16, 32, 21, 378, 31, 368, 44],⟨areaIndex (1,4,8),true,(134661/1000000)⟩⟩, .regular ⟨.polynomial 88,[29, 31, 379, 8, 21, 36, 45],⟨areaIndex (3,4,8),true,(125797/500000)⟩⟩,
   .regular ⟨.polynomial 26,[407, 2, 0],⟨areaIndex (0,3,4),true,(15249/31250)⟩⟩, .regular ⟨.polynomial 27,[408, 37, 6],⟨areaIndex (0,3,5),true,(241651/500000)⟩⟩,
   .regular ⟨.polynomial 89,[62, 3, 2],⟨areaIndex (1,3,4),true,(183913/250000)⟩⟩, .regular ⟨.polynomial 82,[396, 26, 12],⟨areaIndex (1,3,5),true,(196659/250000)⟩⟩,
   .regular ⟨.polynomial 30,[397, 12, 377],⟨areaIndex (1,3,8),true,(72439/200000)⟩⟩, .regular ⟨.polynomial 58,[6, 13, 39],⟨areaIndex (1,4,7),true,(438267/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[19, 12, 379],⟨areaIndex (2,3,8),true,(72231/200000)⟩⟩, .regular ⟨.polynomial 32,[14, 13, 39],⟨areaIndex (2,5,7),true,(439857/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7],⟨areaIndex (0,1,3),false,(16001/31250)⟩⟩, .regular ⟨.polynomial 34,[38],⟨areaIndex (0,3,4),false,(115127/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(115127/200000)⟩, ⟨areaIndex (0,1,3),false,(16001/31250)⟩, ⟨areaIndex (2,5,7),true,(439857/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(72231/200000)⟩, ⟨areaIndex (1,4,7),true,(438267/1000000)⟩, ⟨areaIndex (1,3,8),true,(72439/200000)⟩,
   ⟨areaIndex (1,3,5),true,(196659/250000)⟩, ⟨areaIndex (1,3,4),true,(183913/250000)⟩, ⟨areaIndex (0,3,5),true,(241651/500000)⟩,
   ⟨areaIndex (0,3,4),true,(15249/31250)⟩, ⟨areaIndex (3,4,8),true,(125797/500000)⟩, ⟨areaIndex (1,4,8),true,(134661/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 77,[7],⟨areaIndex (0,1,4),false,(66087/250000)⟩⟩, .regular ⟨.polynomial 77,[28],⟨areaIndex (1,3,4),false,(875881/1000000)⟩⟩,
   .support 61 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [37, 58] ⟨areaIndex (0,2,5),true,(85403/500000)⟩, .regular ⟨.polynomial 38,[24],⟨areaIndex (2,3,4),false,(170061/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[5, 407, 422, 52, 5],⟨areaIndex (0,1,7),false,(20377/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 408, 423, 53, 4, 5],⟨areaIndex (0,4,7),false,(82909/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[7, 409, 424, 54, 33, 4],⟨areaIndex (1,4,7),false,(535167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[8, 410, 425, 55, 427, 36, 3],⟨areaIndex (2,4,7),false,(473691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[9, 411, 426, 56, 5, 36, 329],⟨areaIndex (2,5,7),false,(518831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[10, 412, 427, 57, 18, 16],⟨areaIndex (3,4,7),true,(44449/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[11, 413, 428, 58, 18, 16],⟨areaIndex (3,5,7),true,(230657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[9, 1, 15, 414, 37, 51],⟨areaIndex (2,3,7),true,(13049/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(13049/125000)⟩, ⟨areaIndex (3,5,7),true,(230657/1000000)⟩, ⟨areaIndex (3,4,7),true,(44449/200000)⟩,
   ⟨areaIndex (2,5,7),false,(518831/1000000)⟩, ⟨areaIndex (2,4,7),false,(473691/1000000)⟩, ⟨areaIndex (1,4,7),false,(535167/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(82909/200000)⟩, ⟨areaIndex (0,1,7),false,(20377/62500)⟩, ⟨areaIndex (2,3,4),false,(170061/200000)⟩,
   ⟨areaIndex (0,2,5),true,(85403/500000)⟩, ⟨areaIndex (1,3,4),false,(875881/1000000)⟩, ⟨areaIndex (0,1,4),false,(66087/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[378, 387, 26, 62, 16, 59, 390],⟨areaIndex (4,7,8),true,(129601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[9, 23, 403, 16, 41, 19, 35],⟨areaIndex (1,5,8),true,(105439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[10, 24, 404, 17, 10],⟨areaIndex (2,3,8),false,(505711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[336, 4, 17, 3, 440, 54, 438],⟨areaIndex (0,1,7),true,(126849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[1, 399, 32, 4, 37, 402, 396],⟨areaIndex (4,5,7),true,(51713/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[9, 4, 33, 407, 14, 432, 52],⟨areaIndex (0,5,8),true,(83543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 60, 34, 35, 58, 404, 8],⟨areaIndex (3,4,8),true,(3347/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[380, 397, 401, 9, 45, 48, 425],⟨areaIndex (1,2,7),true,(25629/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[381, 398, 402, 10, 35, 400, 395],⟨areaIndex (5,7,8),true,(13933/125000)⟩⟩, .regular ⟨.polynomial 41,[404, 8],⟨areaIndex (2,3,4),true,(729451/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 440, 425],⟨areaIndex (0,1,3),true,(219849/500000)⟩⟩, .regular ⟨.polynomial 63,[440, 35, 4],⟨areaIndex (0,3,4),true,(252067/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(252067/500000)⟩, ⟨areaIndex (0,1,3),true,(219849/500000)⟩, ⟨areaIndex (2,3,4),true,(729451/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(13933/125000)⟩, ⟨areaIndex (1,2,7),true,(25629/250000)⟩, ⟨areaIndex (3,4,8),true,(3347/12500)⟩,
   ⟨areaIndex (0,5,8),true,(83543/500000)⟩, ⟨areaIndex (4,5,7),true,(51713/500000)⟩, ⟨areaIndex (0,1,7),true,(126849/500000)⟩,
   ⟨areaIndex (2,3,8),false,(505711/1000000)⟩, ⟨areaIndex (1,5,8),true,(105439/500000)⟩, ⟨areaIndex (4,7,8),true,(129601/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 43,[6, 433, 3],⟨areaIndex (0,5,7),true,(7431/20000)⟩⟩, .regular ⟨.polynomial 90,[30, 36, 6],⟨areaIndex (1,3,4),true,(95577/125000)⟩⟩,
   .regular ⟨.polynomial 44,[37, 44, 13],⟨areaIndex (1,4,7),true,(440457/1000000)⟩⟩, .regular ⟨.polynomial 72,[13, 45, 6],⟨areaIndex (1,5,7),true,(498537/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[16, 44, 411],⟨areaIndex (2,3,8),true,(363253/1000000)⟩⟩, .regular ⟨.polynomial 45,[419, 45, 16],⟨areaIndex (2,4,7),true,(194231/500000)⟩⟩,
   .regular ⟨.polynomial 91,[455, 5, 453, 43, 25],⟨areaIndex (0,2,5),true,(44337/250000)⟩⟩, .regular ⟨.polynomial 92,[8, 446, 454, 7, 55],⟨areaIndex (0,1,4),true,(128767/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[457, 5, 0, 12, 27],⟨areaIndex (1,2,4),true,(10383/62500)⟩⟩, .regular ⟨.polynomial 85,[458, 5, 456, 13, 28],⟨areaIndex (1,2,5),true,(171449/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[11, 56, 457, 8, 403],⟨areaIndex (0,1,4),true,(131491/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 438, 453, 9, 36],⟨areaIndex (3,4,7),true,(115221/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(115221/500000)⟩, ⟨areaIndex (0,1,4),true,(131491/1000000)⟩, ⟨areaIndex (1,2,5),true,(171449/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(10383/62500)⟩, ⟨areaIndex (0,1,4),true,(128767/1000000)⟩, ⟨areaIndex (0,2,5),true,(44337/250000)⟩,
   ⟨areaIndex (2,4,7),true,(194231/500000)⟩, ⟨areaIndex (2,3,8),true,(363253/1000000)⟩, ⟨areaIndex (1,5,7),true,(498537/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(440457/1000000)⟩, ⟨areaIndex (1,3,4),true,(95577/125000)⟩, ⟨areaIndex (0,5,7),true,(7431/20000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 67,[1, 422, 451, 10, 36],⟨areaIndex (1,4,5),true,(5791/40000)⟩⟩, .regular ⟨.polynomial 50,[4, 18, 11, 427, 33],⟨areaIndex (1,4,8),true,(135941/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[456, 10, 13, 441, 33],⟨areaIndex (3,5,7),true,(24819/100000)⟩⟩, .regular ⟨.polynomial 94,[19, 3, 442, 9, 32],⟨areaIndex (2,3,7),true,(111649/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 457, 27, 17, 2, 458, 40],⟨areaIndex (1,7,8),true,(96059/500000)⟩⟩, .regular ⟨.polynomial 95,[4, 450, 421, 25, 3, 16, 35],⟨areaIndex (1,5,8),true,(52809/250000)⟩⟩,
   .regular ⟨.polynomial 79,[19, 12, 18, 22, 7, 2, 40],⟨areaIndex (0,2,7),true,(270777/1000000)⟩⟩, .regular ⟨.polynomial 80,[12, 30, 18, 433, 0, 423, 34],⟨areaIndex (0,4,8),true,(159437/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[10, 31, 16, 434, 24, 424, 35],⟨areaIndex (1,4,8),true,(30113/200000)⟩⟩, .regular ⟨.polynomial 88,[23, 24, 435, 6, 16, 28, 36],⟨areaIndex (3,4,8),true,(273613/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[463, 2, 0],⟨areaIndex (0,3,4),true,(10521/20000)⟩⟩, .regular ⟨.polynomial 89,[52, 2, 1],⟨areaIndex (1,3,4),true,(786373/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(786373/1000000)⟩, ⟨areaIndex (0,3,4),true,(10521/20000)⟩, ⟨areaIndex (3,4,8),true,(273613/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(30113/200000)⟩, ⟨areaIndex (0,4,8),true,(159437/1000000)⟩, ⟨areaIndex (0,2,7),true,(270777/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(52809/250000)⟩, ⟨areaIndex (1,7,8),true,(96059/500000)⟩, ⟨areaIndex (2,3,7),true,(111649/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(24819/100000)⟩, ⟨areaIndex (1,4,8),true,(135941/1000000)⟩, ⟨areaIndex (1,4,5),true,(5791/40000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 58,[3, 7, 35],⟨areaIndex (1,4,7),true,(118071/250000)⟩⟩, .regular ⟨.polynomial 96,[7, 8, 28],⟨areaIndex (1,5,7),true,(257409/500000)⟩⟩,
   .regular ⟨.polynomial 34,[3],⟨areaIndex (0,1,3),false,(9479/20000)⟩⟩, .regular ⟨.polynomial 34,[28],⟨areaIndex (0,3,4),false,(280151/500000)⟩⟩,
   .regular ⟨.polynomial 77,[4],⟨areaIndex (0,1,4),false,(213627/1000000)⟩⟩, .regular ⟨.polynomial 77,[18],⟨areaIndex (1,3,4),false,(868509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[3, 457, 472, 38, 1, 2],⟨areaIndex (0,4,7),false,(382333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[4, 458, 473, 39, 20, 1],⟨areaIndex (1,4,7),false,(100373/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[5, 459, 474, 40, 479, 425],⟨areaIndex (1,5,7),false,(291393/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,7, false⟩,[2, 44, 466, 13, 41, 8],⟨areaIndex (1,7,8),true,(200877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,7, false⟩,[3, 45, 467, 14, 3],⟨areaIndex (4,7,8),false,(16237/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,5, true⟩,[3, 46, 1, 14, 22, 9],⟨areaIndex (1,5,8),true,(106199/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(106199/500000)⟩, ⟨areaIndex (4,7,8),false,(16237/125000)⟩, ⟨areaIndex (1,7,8),true,(200877/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(291393/500000)⟩, ⟨areaIndex (1,4,7),false,(100373/200000)⟩, ⟨areaIndex (0,4,7),false,(382333/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(868509/1000000)⟩, ⟨areaIndex (0,1,4),false,(213627/1000000)⟩, ⟨areaIndex (0,3,4),false,(280151/500000)⟩,
   ⟨areaIndex (0,1,3),false,(9479/20000)⟩, ⟨areaIndex (1,5,7),true,(257409/500000)⟩, ⟨areaIndex (1,4,7),true,(118071/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def zeroTest : BaryTest := ⟨(1,7,5), 8,4,8, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (1,5,7),false,(291393/500000)⟩, ⟨areaIndex (5,7,8),true,(13933/125000)⟩, ⟨areaIndex (1,7,8),true,(200877/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(106199/500000)⟩, ⟨areaIndex (1,4,8),true,(30113/200000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),false,(16237/125000)⟩]

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hsub : zeroInputs.all (state34.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-928929/1618850000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmmmpStage0
