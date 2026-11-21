module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmpmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(73253/250000)), ((105659/1000000),(282237/500000)), ((105763/250000),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(628737/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((77917/500000),(723317/1000000)), ((129479/500000),(170863/200000)), ((14261/62500),(907/1000)), ((508943/1000000),(907/1000)), ((601801/1000000),(1)), ((119813/1000000),(745807/1000000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) false, Bracket.fact (1,4,7) true,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,3,8) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (0,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(824219507/1000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(240164041/250000000)⟩,
   ⟨areaIndex (2,3,4),false,(864823451/1000000000)⟩, ⟨areaIndex (1,4,5),false,(628737/1000000)⟩, ⟨areaIndex (0,5,9),false,(880189/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,5),false,(880189/1000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (0,2,4),false,(85153924157/100000000000)⟩, ⟨areaIndex (0,1,8),false,(76542768289/125000000000)⟩, ⟨areaIndex (0,1,4),false,(145825957539/250000000000)⟩,
   ⟨areaIndex (0,1,3),false,(79949032789/125000000000)⟩, ⟨areaIndex (0,1,2),false,(3553722789/15625000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(415943/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(415943/1000000)⟩, ⟨areaIndex (1,3,4),true,(377239459/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(15318139679/62500000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (824219507/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (240164041/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (864823451/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (628737/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (85153924157/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (76542768289/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (145825957539/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (79949032789/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (3553722789/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (377239459/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15318139679/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 7 3 4 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 0 3 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 7 0 2 3 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 5 7 0 3 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 9 0 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,4,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,4,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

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

def terms21 : SignedPoly := [((1),[(0,3,4),(0,1,4)]), ((-20164/15625),[(0,3,4)]), ((20164/15625),[(1,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,4,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (1,4,5) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,5,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,3,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,4,5) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,5,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (3,4,9) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 7 0 3 4 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 5 0 3 4 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 4 7 0 1 2 3

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,1,4,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,3,5,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,4,5,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def terms38 : SignedPoly := [((1),[(0,3,5),(2,3,5)]), ((-1023/1000),[(0,3,5)]), ((1023/1000),[(0,2,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((1),[(0,1,7),(0,1,2)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,2,7)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 3) (d := 2) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((1156/625),[(2,5,9)]), ((-1156/625),[(2,4,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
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
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation41 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 4 7 2 3 5 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 4 8 2 3 5 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,2,4,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation47 : Relation := .six 0 7 2 3 4 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 1 7 2 3 5 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 4 7 0 1 2 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (1,5,7,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 7 0 3 4 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,3,5,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 4 8 1 3 5 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 60, 36],⟨areaIndex (0,4,7),false,(49663/125000)⟩⟩, .regular ⟨.polynomial 1,[9, 50, 23],⟨areaIndex (0,3,8),false,(6629/10000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 48, 54, 51, 0],⟨areaIndex (0,4,7),true,(11041/100000)⟩⟩, .regular ⟨.polynomial 3,[60, 25, 54, 34, 11],⟨areaIndex (2,3,8),true,(59273/500000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 25, 57, 33, 7],⟨areaIndex (0,3,9),true,(76849/500000)⟩⟩, .regular ⟨.polynomial 5,[35, 26, 34, 28, 8],⟨areaIndex (3,5,9),true,(164189/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 22, 54, 28, 7],⟨areaIndex (0,4,8),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 7,[35, 1, 31, 30, 9],⟨areaIndex (4,5,9),true,(128713/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 0, 32, 29, 8],⟨areaIndex (2,4,9),true,(21793/200000)⟩⟩, .regular ⟨.polynomial 9,[31, 54, 25, 61, 30, 55, 8],⟨areaIndex (3,8,9),true,(54423/500000)⟩⟩,
   .regular ⟨.polynomial 10,[62, 45, 56, 50, 61, 46, 21],⟨areaIndex (3,7,8),true,(3733/31250)⟩⟩, .regular ⟨.polynomial 11,[68, 47, 42, 71, 64, 54, 20],⟨areaIndex (1,3,7),true,(16629/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(16629/125000)⟩, ⟨areaIndex (3,7,8),true,(3733/31250)⟩, ⟨areaIndex (3,8,9),true,(54423/500000)⟩,
   ⟨areaIndex (2,4,9),true,(21793/200000)⟩, ⟨areaIndex (4,5,9),true,(128713/1000000)⟩, ⟨areaIndex (0,4,8),true,(130387/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(164189/1000000)⟩, ⟨areaIndex (0,3,9),true,(76849/500000)⟩, ⟨areaIndex (2,3,8),true,(59273/500000)⟩,
   ⟨areaIndex (0,4,7),true,(11041/100000)⟩, ⟨areaIndex (0,3,8),false,(6629/10000)⟩, ⟨areaIndex (0,4,7),false,(49663/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65, 26, 33, 59, 7, 30, 18],⟨areaIndex (3,5,7),true,(23809/200000)⟩⟩, .regular ⟨.polynomial 13,[66, 27, 36, 58, 63, 32, 20],⟨areaIndex (4,7,9),true,(14079/125000)⟩⟩,
   .regular ⟨.polynomial 14,[22, 7, 36],⟨areaIndex (0,3,8),false,(625513/1000000)⟩⟩, .regular ⟨.polynomial 15,[67, 61, 4],⟨areaIndex (0,3,8),true,(19091/62500)⟩⟩,
   .regular ⟨.polynomial 16,[13, 61, 2],⟨areaIndex (0,4,9),true,(158021/500000)⟩⟩, .regular ⟨.polynomial 17,[13, 43, 39],⟨areaIndex (2,3,4),true,(152273/500000)⟩⟩,
   .regular ⟨.polynomial 18,[40, 8, 34],⟨areaIndex (3,4,9),true,(147423/500000)⟩⟩, .regular ⟨.polynomial 19,[42],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(347727/500000)⟩⟩, .regular ⟨.polynomial 20,[49],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[33, 58, 19, 82, 77, 64, 48],⟨areaIndex (2,7,8),true,(24531/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[33, 55, 69, 83, 73, 60, 40],⟨areaIndex (4,5,7),true,(3789/31250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(3789/31250)⟩, ⟨areaIndex (2,7,8),true,(24531/200000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(347727/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,4,9),true,(147423/500000)⟩,
   ⟨areaIndex (2,3,4),true,(152273/500000)⟩, ⟨areaIndex (0,4,9),true,(158021/500000)⟩, ⟨areaIndex (0,3,8),true,(19091/62500)⟩,
   ⟨areaIndex (0,3,8),false,(625513/1000000)⟩, ⟨areaIndex (4,7,9),true,(14079/125000)⟩, ⟨areaIndex (3,5,7),true,(23809/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[32, 46, 17, 8, 36, 35],⟨areaIndex (0,1,8),false,(549269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[33, 47, 18, 9, 82, 7],⟨areaIndex (2,3,8),true,(136433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[34, 48, 19, 10, 82, 6, 5],⟨areaIndex (2,5,8),false,(77829/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[35, 49, 20, 11, 22, 8],⟨areaIndex (3,8,9),true,(122931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[35, 15, 75, 80, 86, 66, 61],⟨areaIndex (1,7,9),true,(28163/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[14, 18, 75, 81, 82, 22],⟨areaIndex (0,4,7),true,(15321/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[35, 44, 75, 77, 83, 53, 11],⟨areaIndex (3,4,7),true,(162261/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[36, 45, 76, 78, 24, 48, 47],⟨areaIndex (4,7,8),true,(1939/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[36, 8, 66, 68, 73, 23, 56],⟨areaIndex (2,7,9),true,(122873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[11, 55, 59, 7, 90, 41],⟨areaIndex (0,3,8),false,(149573/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 49, 11, 59, 96, 95, 93],⟨areaIndex (0,1,7),true,(60391/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[36, 51, 7, 57, 88, 18],⟨areaIndex (0,4,8),true,(135351/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(135351/1000000)⟩, ⟨areaIndex (0,1,7),true,(60391/500000)⟩, ⟨areaIndex (0,3,8),false,(149573/250000)⟩,
   ⟨areaIndex (2,7,9),true,(122873/1000000)⟩, ⟨areaIndex (4,7,8),true,(1939/20000)⟩, ⟨areaIndex (3,4,7),true,(162261/500000)⟩,
   ⟨areaIndex (0,4,7),true,(15321/125000)⟩, ⟨areaIndex (1,7,9),true,(28163/250000)⟩, ⟨areaIndex (3,8,9),true,(122931/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(77829/125000)⟩, ⟨areaIndex (2,3,8),true,(136433/1000000)⟩, ⟨areaIndex (0,1,8),false,(549269/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[37, 52, 8, 58, 24, 72, 7],⟨areaIndex (1,7,8),true,(50499/500000)⟩⟩, .support 21 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [90, 48] ⟨areaIndex (1,3,4),true,(47539/125000)⟩,
   .regular ⟨.polynomial 22,[84, 6],⟨areaIndex (0,3,4),true,(871/1250)⟩⟩, .regular ⟨.polynomial 23,[9, 84, 25],⟨areaIndex (0,4,9),true,(1641/5000)⟩⟩,
   .regular ⟨.polynomial 24,[76, 74, 16],⟨areaIndex (1,4,5),true,(19203/62500)⟩⟩, .regular ⟨.polynomial 25,[75, 12, 55],⟨areaIndex (1,5,9),true,(74663/250000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 68, 64],⟨areaIndex (2,3,4),true,(322433/1000000)⟩⟩, .regular ⟨.polynomial 27,[70, 68, 19],⟨areaIndex (2,4,5),true,(19203/62500)⟩⟩,
   .regular ⟨.polynomial 28,[69, 11, 58],⟨areaIndex (2,5,9),true,(308873/1000000)⟩⟩, .regular ⟨.polynomial 29,[67, 17, 61],⟨areaIndex (3,4,9),true,(308931/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 92, 98, 10, 12],⟨areaIndex (0,4,7),true,(129351/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 2, 76, 3, 27],⟨areaIndex (2,4,9),true,(177759/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(177759/1000000)⟩, ⟨areaIndex (0,4,7),true,(129351/1000000)⟩, ⟨areaIndex (3,4,9),true,(308931/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(308873/1000000)⟩, ⟨areaIndex (2,4,5),true,(19203/62500)⟩, ⟨areaIndex (2,3,4),true,(322433/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(74663/250000)⟩, ⟨areaIndex (1,4,5),true,(19203/62500)⟩, ⟨areaIndex (0,4,9),true,(1641/5000)⟩,
   ⟨areaIndex (0,3,4),true,(871/1250)⟩, ⟨areaIndex (1,3,4),true,(47539/125000)⟩, ⟨areaIndex (1,7,8),true,(50499/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[105, 70, 32, 5, 56],⟨areaIndex (2,3,8),true,(14287/100000)⟩⟩, .regular ⟨.polynomial 4,[106, 3, 10, 78, 27],⟨areaIndex (0,3,9),true,(194893/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[34, 4, 0, 72, 58],⟨areaIndex (3,8,9),true,(4141/31250)⟩⟩, .regular ⟨.polynomial 6,[12, 67, 11, 73, 52],⟨areaIndex (0,4,8),true,(27471/200000)⟩⟩,
   .regular ⟨.polynomial 10,[104, 87, 98, 14, 36, 88, 63],⟨areaIndex (3,7,8),true,(31041/250000)⟩⟩, .regular ⟨.polynomial 32,[14, 24, 7, 18, 3, 89, 59],⟨areaIndex (1,3,7),true,(30433/200000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 9, 8, 110, 4, 10, 34],⟨areaIndex (0,4,9),true,(210703/500000)⟩⟩, .regular ⟨.polynomial 34,[117, 24, 99, 8, 112, 91, 67],⟨areaIndex (2,4,7),true,(1588/15625)⟩⟩,
   .regular ⟨.polynomial 12,[17, 70, 10, 103, 6, 32, 62],⟨areaIndex (3,5,7),true,(133111/1000000)⟩⟩, .regular ⟨.polynomial 35,[22, 10, 93],⟨areaIndex (0,1,4),true,(343133/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[110, 105, 1],⟨areaIndex (0,3,5),true,(319111/1000000)⟩⟩, .regular ⟨.polynomial 15,[111, 105, 6],⟨areaIndex (0,3,8),true,(77541/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(77541/250000)⟩, ⟨areaIndex (0,3,5),true,(319111/1000000)⟩, ⟨areaIndex (0,1,4),true,(343133/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(133111/1000000)⟩, ⟨areaIndex (2,4,7),true,(1588/15625)⟩, ⟨areaIndex (0,4,9),true,(210703/500000)⟩,
   ⟨areaIndex (1,3,7),true,(30433/200000)⟩, ⟨areaIndex (3,7,8),true,(31041/250000)⟩, ⟨areaIndex (0,4,8),true,(27471/200000)⟩,
   ⟨areaIndex (3,8,9),true,(4141/31250)⟩, ⟨areaIndex (0,3,9),true,(194893/1000000)⟩, ⟨areaIndex (2,3,8),true,(14287/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 17,[11, 86, 82],⟨areaIndex (2,3,4),true,(32887/100000)⟩⟩, .regular ⟨.polynomial 37,[5, 86, 37],⟨areaIndex (2,4,5),true,(7897/25000)⟩⟩,
   .regular ⟨.polynomial 18,[84, 11, 78],⟨areaIndex (3,4,9),true,(19907/62500)⟩⟩, .support 38 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [4, 43] ⟨areaIndex (0,2,5),true,(23551/250000)⟩,
   .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [29, 77] ⟨areaIndex (0,2,7),true,(93929/1000000)⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(67113/100000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,4),false,(17103/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[42, 30, 113, 32, 117, 26, 84],⟨areaIndex (4,5,7),true,(5171/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[76, 90, 16, 8, 80, 79],⟨areaIndex (0,1,8),false,(548957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[77, 91, 17, 9, 126, 8],⟨areaIndex (2,3,8),true,(14701/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[78, 92, 18, 10, 20, 7],⟨areaIndex (3,8,9),true,(68863/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[78, 14, 118, 123, 129, 109, 29],⟨areaIndex (1,7,9),true,(114729/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(114729/1000000)⟩, ⟨areaIndex (3,8,9),true,(68863/500000)⟩, ⟨areaIndex (2,3,8),true,(14701/100000)⟩,
   ⟨areaIndex (0,1,8),false,(548957/1000000)⟩, ⟨areaIndex (4,5,7),true,(5171/40000)⟩, ⟨areaIndex (2,3,4),false,(17103/25000)⟩,
   ⟨areaIndex (2,4,5),false,(67113/100000)⟩, ⟨areaIndex (0,2,7),true,(93929/1000000)⟩, ⟨areaIndex (0,2,5),true,(23551/250000)⟩,
   ⟨areaIndex (3,4,9),true,(19907/62500)⟩, ⟨areaIndex (2,4,5),true,(7897/25000)⟩, ⟨areaIndex (2,3,4),true,(32887/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[38, 19, 118, 124, 33, 20],⟨areaIndex (0,4,7),true,(129663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[78, 87, 118, 120, 34, 96, 10],⟨areaIndex (3,4,7),true,(327319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[79, 88, 119, 121, 22, 91, 90],⟨areaIndex (4,7,8),true,(48843/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[79, 7, 109, 111, 116, 27, 30],⟨areaIndex (2,7,9),true,(34367/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[9, 98, 102, 6, 133, 84],⟨areaIndex (0,3,8),false,(292391/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[11, 9, 102, 21, 139, 19, 138],⟨areaIndex (0,1,7),true,(127661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[79, 94, 7, 100, 39, 23],⟨areaIndex (0,4,8),true,(74923/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[80, 95, 8, 101, 25, 115, 7],⟨areaIndex (1,7,8),true,(649/6250)⟩⟩,
   .support 21 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [41, 91] ⟨areaIndex (1,3,4),true,(190923/500000)⟩, .support 40 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [36, 15] ⟨areaIndex (2,4,9),true,(196797/1000000)⟩,
   .regular ⟨.polynomial 22,[128, 7],⟨areaIndex (0,3,4),true,(10899/15625)⟩⟩, .regular ⟨.polynomial 0,[5, 10, 119],⟨areaIndex (0,1,4),true,(87581/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(87581/250000)⟩, ⟨areaIndex (0,3,4),true,(10899/15625)⟩, ⟨areaIndex (2,4,9),true,(196797/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(190923/500000)⟩, ⟨areaIndex (1,7,8),true,(649/6250)⟩, ⟨areaIndex (0,4,8),true,(74923/500000)⟩,
   ⟨areaIndex (0,1,7),true,(127661/1000000)⟩, ⟨areaIndex (0,3,8),false,(292391/500000)⟩, ⟨areaIndex (2,7,9),true,(34367/250000)⟩,
   ⟨areaIndex (4,7,8),true,(48843/500000)⟩, ⟨areaIndex (3,4,7),true,(327319/1000000)⟩, ⟨areaIndex (0,4,7),true,(129663/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[120, 118, 16],⟨areaIndex (1,4,5),true,(12611/40000)⟩⟩, .regular ⟨.polynomial 25,[119, 13, 99],⟨areaIndex (1,5,9),true,(300729/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 112, 108],⟨areaIndex (2,3,4),true,(33301/100000)⟩⟩, .regular ⟨.polynomial 27,[31, 112, 19],⟨areaIndex (2,4,5),true,(323907/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[113, 12, 102],⟨areaIndex (2,5,9),true,(80867/250000)⟩⟩, .regular ⟨.polynomial 29,[111, 18, 105],⟨areaIndex (3,4,9),true,(161863/500000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 136, 142, 11, 13],⟨areaIndex (0,4,7),true,(67381/500000)⟩⟩, .regular ⟨.polynomial 41,[153, 10, 7, 135, 103],⟨areaIndex (1,2,4),true,(106461/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[149, 114, 32, 5, 100],⟨areaIndex (2,3,8),true,(74261/500000)⟩⟩, .regular ⟨.polynomial 4,[150, 3, 10, 122, 26],⟨areaIndex (0,3,9),true,(527/2500)⟩⟩,
   .regular ⟨.polynomial 31,[34, 4, 0, 116, 102],⟨areaIndex (3,8,9),true,(70687/500000)⟩⟩, .regular ⟨.polynomial 42,[139, 5, 14, 124, 28],⟨areaIndex (1,3,9),true,(23979/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(23979/250000)⟩, ⟨areaIndex (3,8,9),true,(70687/500000)⟩, ⟨areaIndex (0,3,9),true,(527/2500)⟩,
   ⟨areaIndex (2,3,8),true,(74261/500000)⟩, ⟨areaIndex (1,2,4),true,(106461/1000000)⟩, ⟨areaIndex (0,4,7),true,(67381/500000)⟩,
   ⟨areaIndex (3,4,9),true,(161863/500000)⟩, ⟨areaIndex (2,5,9),true,(80867/250000)⟩, ⟨areaIndex (2,4,5),true,(323907/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(33301/100000)⟩, ⟨areaIndex (1,5,9),true,(300729/1000000)⟩, ⟨areaIndex (1,4,5),true,(12611/40000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 5,[126, 6, 125, 119, 29],⟨areaIndex (3,5,9),true,(3668/15625)⟩⟩, .regular ⟨.polynomial 6,[14, 113, 42, 119, 98],⟨areaIndex (0,4,8),true,(18743/125000)⟩⟩,
   .regular ⟨.polynomial 10,[150, 133, 144, 17, 38, 134, 109],⟨areaIndex (3,7,8),true,(125159/1000000)⟩⟩, .regular ⟨.polynomial 32,[16, 27, 9, 21, 5, 135, 105],⟨areaIndex (1,3,7),true,(80073/500000)⟩⟩,
   .regular ⟨.polynomial 33,[17, 11, 10, 36, 6, 12, 80],⟨areaIndex (0,4,9),true,(449939/1000000)⟩⟩, .regular ⟨.polynomial 34,[163, 27, 145, 10, 158, 137, 113],⟨areaIndex (2,4,7),true,(51413/500000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 0, 13, 28, 131, 34, 82],⟨areaIndex (4,7,9),true,(197001/1000000)⟩⟩, .regular ⟨.polynomial 44,[133, 119, 14, 125, 132, 120, 103],⟨areaIndex (2,4,8),true,(23481/250000)⟩⟩,
   .regular ⟨.polynomial 12,[21, 118, 14, 151, 10, 36, 110],⟨areaIndex (3,5,7),true,(69433/500000)⟩⟩, .regular ⟨.polynomial 35,[27, 14, 141],⟨areaIndex (0,1,4),true,(355423/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[41, 15, 4],⟨areaIndex (0,2,4),true,(331517/1000000)⟩⟩, .regular ⟨.polynomial 36,[159, 154, 2],⟨areaIndex (0,3,5),true,(162433/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(162433/500000)⟩, ⟨areaIndex (0,2,4),true,(331517/1000000)⟩, ⟨areaIndex (0,1,4),true,(355423/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(69433/500000)⟩, ⟨areaIndex (2,4,8),true,(23481/250000)⟩, ⟨areaIndex (4,7,9),true,(197001/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(51413/500000)⟩, ⟨areaIndex (0,4,9),true,(449939/1000000)⟩, ⟨areaIndex (1,3,7),true,(80073/500000)⟩,
   ⟨areaIndex (3,7,8),true,(125159/1000000)⟩, ⟨areaIndex (0,4,8),true,(18743/125000)⟩, ⟨areaIndex (3,5,9),true,(3668/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 15,[160, 154, 9],⟨areaIndex (0,3,8),true,(311159/1000000)⟩⟩, .regular ⟨.polynomial 17,[16, 5, 131],⟨areaIndex (2,3,4),true,(167723/500000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 135, 42],⟨areaIndex (2,4,5),true,(325101/1000000)⟩⟩, .regular ⟨.polynomial 18,[133, 16, 127],⟨areaIndex (3,4,9),true,(163687/500000)⟩⟩,
   .support 38 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [4, 92] ⟨areaIndex (0,2,5),true,(95903/1000000)⟩, .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [35, 126] ⟨areaIndex (0,2,7),true,(49639/500000)⟩,
   .support 46 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [40, 47] ⟨areaIndex (2,4,7),true,(27107/250000)⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(332277/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,3,4),false,(674899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[48, 37, 163, 39, 167, 32, 134],⟨areaIndex (4,5,7),true,(4083/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[126, 44, 27, 170, 180, 162, 26],⟨areaIndex (1,2,7),true,(47237/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[127, 141, 21, 10, 131, 130],⟨areaIndex (0,1,8),false,(548891/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(548891/1000000)⟩, ⟨areaIndex (1,2,7),true,(47237/500000)⟩, ⟨areaIndex (4,5,7),true,(4083/31250)⟩,
   ⟨areaIndex (2,3,4),false,(674899/1000000)⟩, ⟨areaIndex (2,4,5),false,(332277/500000)⟩, ⟨areaIndex (2,4,7),true,(27107/250000)⟩,
   ⟨areaIndex (0,2,7),true,(49639/500000)⟩, ⟨areaIndex (0,2,5),true,(95903/1000000)⟩, ⟨areaIndex (3,4,9),true,(163687/500000)⟩,
   ⟨areaIndex (2,4,5),true,(325101/1000000)⟩, ⟨areaIndex (2,3,4),true,(167723/500000)⟩, ⟨areaIndex (0,3,8),true,(311159/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[128, 142, 22, 11, 177, 10],⟨areaIndex (2,3,8),true,(74903/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[129, 143, 23, 12, 14, 4],⟨areaIndex (2,4,8),false,(317263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[130, 144, 24, 13, 28, 10],⟨areaIndex (3,8,9),true,(14309/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[130, 18, 170, 175, 181, 27, 37],⟨areaIndex (1,7,9),true,(14407/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[47, 25, 170, 176, 41, 26],⟨areaIndex (0,4,7),true,(134777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[130, 139, 170, 172, 42, 148, 13],⟨areaIndex (3,4,7),true,(328333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[131, 140, 171, 173, 28, 143, 142],⟨areaIndex (4,7,8),true,(12377/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[131, 9, 161, 163, 171, 17, 157],⟨areaIndex (2,3,7),true,(176629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[132, 10, 162, 164, 169, 46, 39],⟨areaIndex (2,7,9),true,(142443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[12, 151, 25, 8, 186, 137],⟨areaIndex (0,3,8),false,(580011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[110, 25, 155, 2, 20, 14],⟨areaIndex (2,4,7),false,(407573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[15, 13, 156, 16, 193, 25, 192],⟨areaIndex (0,1,7),true,(32431/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(32431/250000)⟩, ⟨areaIndex (2,4,7),false,(407573/1000000)⟩, ⟨areaIndex (0,3,8),false,(580011/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(142443/1000000)⟩, ⟨areaIndex (2,3,7),true,(176629/1000000)⟩, ⟨areaIndex (4,7,8),true,(12377/125000)⟩,
   ⟨areaIndex (3,4,7),true,(328333/1000000)⟩, ⟨areaIndex (0,4,7),true,(134777/1000000)⟩, ⟨areaIndex (1,7,9),true,(14407/125000)⟩,
   ⟨areaIndex (3,8,9),true,(14309/100000)⟩, ⟨areaIndex (2,4,8),false,(317263/1000000)⟩, ⟨areaIndex (2,3,8),true,(74903/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[133, 148, 9, 154, 49, 31],⟨areaIndex (0,4,8),true,(19221/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[134, 149, 10, 155, 33, 169, 9],⟨areaIndex (1,7,8),true,(5249/50000)⟩⟩,
   .support 21 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [51, 145] ⟨areaIndex (1,3,4),true,(382249/1000000)⟩, .support 40 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [46, 19] ⟨areaIndex (2,4,9),true,(207247/1000000)⟩,
   .regular ⟨.polynomial 22,[182, 9],⟨areaIndex (0,3,4),true,(349433/500000)⟩⟩, .regular ⟨.polynomial 0,[5, 12, 173],⟨areaIndex (0,1,4),true,(357501/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[174, 172, 20],⟨areaIndex (1,4,5),true,(19791/62500)⟩⟩, .regular ⟨.polynomial 26,[18, 35, 161],⟨areaIndex (2,3,4),true,(33673/100000)⟩⟩,
   .regular ⟨.polynomial 27,[25, 165, 22],⟨areaIndex (2,4,5),true,(83021/250000)⟩⟩, .regular ⟨.polynomial 28,[166, 12, 155],⟨areaIndex (2,5,9),true,(328443/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[164, 19, 158],⟨areaIndex (3,4,9),true,(32909/100000)⟩⟩, .regular ⟨.polynomial 2,[6, 189, 195, 10, 13],⟨areaIndex (0,4,7),true,(17089/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(17089/125000)⟩, ⟨areaIndex (3,4,9),true,(32909/100000)⟩, ⟨areaIndex (2,5,9),true,(328443/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(83021/250000)⟩, ⟨areaIndex (2,3,4),true,(33673/100000)⟩, ⟨areaIndex (1,4,5),true,(19791/62500)⟩,
   ⟨areaIndex (0,1,4),true,(357501/1000000)⟩, ⟨areaIndex (0,3,4),true,(349433/500000)⟩, ⟨areaIndex (2,4,9),true,(207247/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(382249/1000000)⟩, ⟨areaIndex (1,7,8),true,(5249/50000)⟩, ⟨areaIndex (0,4,8),true,(19221/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 41,[206, 9, 6, 188, 156],⟨areaIndex (1,2,4),true,(107563/1000000)⟩⟩, .regular ⟨.polynomial 3,[202, 167, 36, 5, 153],⟨areaIndex (2,3,8),true,(37569/250000)⟩⟩,
   .regular ⟨.polynomial 4,[203, 3, 9, 175, 29],⟨areaIndex (0,3,9),true,(215811/1000000)⟩⟩, .regular ⟨.polynomial 31,[38, 4, 0, 169, 155],⟨areaIndex (3,8,9),true,(36067/250000)⟩⟩,
   .regular ⟨.polynomial 42,[192, 5, 13, 177, 31],⟨areaIndex (1,3,9),true,(98021/1000000)⟩⟩, .regular ⟨.polynomial 5,[179, 6, 178, 172, 32],⟨areaIndex (3,5,9),true,(48253/200000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 166, 49, 172, 151],⟨areaIndex (0,4,8),true,(76973/500000)⟩⟩, .regular ⟨.polynomial 47,[8, 37, 15, 203, 180, 7, 34],⟨areaIndex (0,7,9),true,(47903/500000)⟩⟩,
   .regular ⟨.polynomial 10,[204, 187, 198, 17, 43, 188, 163],⟨areaIndex (3,7,8),true,(62691/500000)⟩⟩, .regular ⟨.polynomial 32,[16, 29, 10, 21, 6, 189, 159],⟨areaIndex (1,3,7),true,(162817/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[4, 35, 12, 0, 183, 188, 134],⟨areaIndex (1,7,9),true,(58889/500000)⟩⟩, .regular ⟨.polynomial 33,[18, 13, 12, 42, 8, 14, 135],⟨areaIndex (0,4,9),true,(461533/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(461533/1000000)⟩, ⟨areaIndex (1,7,9),true,(58889/500000)⟩, ⟨areaIndex (1,3,7),true,(162817/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(62691/500000)⟩, ⟨areaIndex (0,7,9),true,(47903/500000)⟩, ⟨areaIndex (0,4,8),true,(76973/500000)⟩,
   ⟨areaIndex (3,5,9),true,(48253/200000)⟩, ⟨areaIndex (1,3,9),true,(98021/1000000)⟩, ⟨areaIndex (3,8,9),true,(36067/250000)⟩,
   ⟨areaIndex (0,3,9),true,(215811/1000000)⟩, ⟨areaIndex (2,3,8),true,(37569/250000)⟩, ⟨areaIndex (1,2,4),true,(107563/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 49,[218, 53, 197, 12, 210, 192, 25],⟨areaIndex (0,1,9),true,(97367/1000000)⟩⟩, .regular ⟨.polynomial 43,[7, 42, 15, 31, 186, 39, 137],⟨areaIndex (4,7,9),true,(202703/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[188, 174, 16, 180, 187, 175, 36],⟨areaIndex (3,5,9),true,(30683/125000)⟩⟩, .regular ⟨.polynomial 44,[189, 175, 17, 181, 188, 176, 159],⟨areaIndex (2,4,8),true,(18897/200000)⟩⟩,
   .regular ⟨.polynomial 12,[23, 174, 17, 207, 13, 42, 166],⟨areaIndex (3,5,7),true,(17581/125000)⟩⟩, .regular ⟨.polynomial 35,[29, 17, 197],⟨areaIndex (0,1,4),true,(89859/250000)⟩⟩,
   .regular ⟨.polynomial 45,[48, 18, 47],⟨areaIndex (0,2,4),true,(172209/500000)⟩⟩, .regular ⟨.polynomial 36,[215, 210, 2],⟨areaIndex (0,3,5),true,(40831/125000)⟩⟩,
   .regular ⟨.polynomial 15,[216, 210, 11],⟨areaIndex (0,3,8),true,(155691/500000)⟩⟩, .regular ⟨.polynomial 50,[199, 10, 179],⟨areaIndex (1,5,9),true,(151889/500000)⟩⟩,
   .regular ⟨.polynomial 17,[20, 6, 188],⟨areaIndex (2,3,4),true,(337761/1000000)⟩⟩, .regular ⟨.polynomial 18,[189, 19, 183],⟨areaIndex (3,4,9),true,(82567/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(82567/250000)⟩, ⟨areaIndex (2,3,4),true,(337761/1000000)⟩, ⟨areaIndex (1,5,9),true,(151889/500000)⟩,
   ⟨areaIndex (0,3,8),true,(155691/500000)⟩, ⟨areaIndex (0,3,5),true,(40831/125000)⟩, ⟨areaIndex (0,2,4),true,(172209/500000)⟩,
   ⟨areaIndex (0,1,4),true,(89859/250000)⟩, ⟨areaIndex (3,5,7),true,(17581/125000)⟩, ⟨areaIndex (2,4,8),true,(18897/200000)⟩,
   ⟨areaIndex (3,5,9),true,(30683/125000)⟩, ⟨areaIndex (4,7,9),true,(202703/1000000)⟩, ⟨areaIndex (0,1,9),true,(97367/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.support 38 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [4, 148] ⟨areaIndex (0,2,5),true,(96429/1000000)⟩, .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [37, 182] ⟨areaIndex (0,2,7),true,(100883/1000000)⟩,
   .support 46 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [44, 53] ⟨areaIndex (2,4,7),true,(111723/1000000)⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(662239/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[31],⟨areaIndex (2,3,4),false,(166979/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[53, 39, 219, 41, 223, 34, 190],⟨areaIndex (4,5,7),true,(65447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[182, 48, 30, 226, 236, 218, 29],⟨areaIndex (1,2,7),true,(18919/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[183, 197, 24, 10, 187, 186],⟨areaIndex (0,1,8),false,(137219/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[184, 198, 25, 11, 233, 9],⟨areaIndex (2,3,8),true,(150743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[185, 199, 26, 12, 14, 4],⟨areaIndex (2,4,8),false,(19501/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[186, 200, 27, 13, 31, 10],⟨areaIndex (3,8,9),true,(144787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[186, 18, 226, 231, 22, 30, 13],⟨areaIndex (1,7,9),true,(23849/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(23849/200000)⟩, ⟨areaIndex (3,8,9),true,(144787/1000000)⟩, ⟨areaIndex (2,4,8),false,(19501/62500)⟩,
   ⟨areaIndex (2,3,8),true,(150743/1000000)⟩, ⟨areaIndex (0,1,8),false,(137219/250000)⟩, ⟨areaIndex (1,2,7),true,(18919/200000)⟩,
   ⟨areaIndex (4,5,7),true,(65447/500000)⟩, ⟨areaIndex (2,3,4),false,(166979/250000)⟩, ⟨areaIndex (2,4,5),false,(662239/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(111723/1000000)⟩, ⟨areaIndex (0,2,7),true,(100883/1000000)⟩, ⟨areaIndex (0,2,5),true,(96429/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[50, 27, 226, 232, 43, 29],⟨areaIndex (0,4,7),true,(136741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[186, 195, 29, 228, 44, 204, 13],⟨areaIndex (3,4,7),true,(328779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[187, 196, 30, 229, 31, 199, 198],⟨areaIndex (4,7,8),true,(99439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[187, 9, 217, 219, 227, 16, 213],⟨areaIndex (2,3,7),true,(44243/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[188, 10, 218, 220, 225, 48, 42],⟨areaIndex (2,7,9),true,(36181/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[12, 207, 25, 8, 242, 193],⟨areaIndex (0,3,8),false,(576487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[166, 25, 211, 2, 19, 14],⟨areaIndex (2,4,7),false,(404067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[15, 13, 212, 16, 249, 25, 248],⟨areaIndex (0,1,7),true,(8151/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[189, 204, 9, 210, 51, 32],⟨areaIndex (0,4,8),true,(311/2000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[190, 205, 10, 211, 35, 225, 9],⟨areaIndex (1,7,8),true,(6617/62500)⟩⟩,
   .support 21 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [53, 201] ⟨areaIndex (1,3,4),true,(191489/500000)⟩, .support 40 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [49, 19] ⟨areaIndex (2,4,9),true,(42169/200000)⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(42169/200000)⟩, ⟨areaIndex (1,3,4),true,(191489/500000)⟩, ⟨areaIndex (1,7,8),true,(6617/62500)⟩,
   ⟨areaIndex (0,4,8),true,(311/2000)⟩, ⟨areaIndex (0,1,7),true,(8151/62500)⟩, ⟨areaIndex (2,4,7),false,(404067/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(576487/1000000)⟩, ⟨areaIndex (2,7,9),true,(36181/250000)⟩, ⟨areaIndex (2,3,7),true,(44243/250000)⟩,
   ⟨areaIndex (4,7,8),true,(99439/1000000)⟩, ⟨areaIndex (3,4,7),true,(328779/1000000)⟩, ⟨areaIndex (0,4,7),true,(136741/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 22,[238, 9],⟨areaIndex (0,3,4),true,(699289/1000000)⟩⟩, .regular ⟨.polynomial 0,[5, 12, 229],⟨areaIndex (0,1,4),true,(360157/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[230, 228, 20],⟨areaIndex (1,4,5),true,(158447/500000)⟩⟩, .regular ⟨.polynomial 26,[18, 35, 217],⟨areaIndex (2,3,4),true,(84557/250000)⟩⟩,
   .regular ⟨.polynomial 27,[25, 221, 22],⟨areaIndex (2,4,5),true,(335617/1000000)⟩⟩, .regular ⟨.polynomial 28,[222, 12, 211],⟨areaIndex (2,5,9),true,(82681/250000)⟩⟩,
   .regular ⟨.polynomial 29,[220, 19, 214],⟨areaIndex (3,4,9),true,(330787/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 245, 251, 10, 13],⟨areaIndex (0,4,7),true,(17237/125000)⟩⟩,
   .regular ⟨.polynomial 41,[262, 9, 6, 244, 212],⟨areaIndex (1,2,4),true,(21611/200000)⟩⟩, .regular ⟨.polynomial 3,[258, 223, 36, 5, 209],⟨areaIndex (2,3,8),true,(75457/500000)⟩⟩,
   .regular ⟨.polynomial 4,[259, 3, 9, 231, 29],⟨areaIndex (0,3,9),true,(218749/1000000)⟩⟩, .regular ⟨.polynomial 31,[38, 4, 0, 225, 211],⟨areaIndex (3,8,9),true,(145299/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(145299/1000000)⟩, ⟨areaIndex (0,3,9),true,(218749/1000000)⟩, ⟨areaIndex (2,3,8),true,(75457/500000)⟩,
   ⟨areaIndex (1,2,4),true,(21611/200000)⟩, ⟨areaIndex (0,4,7),true,(17237/125000)⟩, ⟨areaIndex (3,4,9),true,(330787/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(82681/250000)⟩, ⟨areaIndex (2,4,5),true,(335617/1000000)⟩, ⟨areaIndex (2,3,4),true,(84557/250000)⟩,
   ⟨areaIndex (1,4,5),true,(158447/500000)⟩, ⟨areaIndex (0,1,4),true,(360157/1000000)⟩, ⟨areaIndex (0,3,4),true,(699289/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 42,[248, 5, 13, 233, 31],⟨areaIndex (1,3,9),true,(99383/1000000)⟩⟩, .regular ⟨.polynomial 6,[12, 221, 49, 227, 206],⟨areaIndex (0,4,8),true,(38889/250000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 36, 14, 258, 235, 6, 33],⟨areaIndex (0,7,9),true,(2463/25000)⟩⟩, .regular ⟨.polynomial 10,[259, 242, 253, 16, 42, 243, 218],⟨areaIndex (3,7,8),true,(62767/500000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 28, 9, 20, 5, 244, 214],⟨areaIndex (1,3,7),true,(83431/500000)⟩⟩, .regular ⟨.polynomial 48,[50, 34, 11, 0, 238, 243, 189],⟨areaIndex (1,7,9),true,(6037/50000)⟩⟩,
   .regular ⟨.polynomial 33,[17, 12, 11, 41, 7, 13, 190],⟨areaIndex (0,4,9),true,(46683/100000)⟩⟩, .regular ⟨.polynomial 49,[273, 53, 252, 11, 265, 247, 24],⟨areaIndex (0,1,9),true,(99797/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[53, 41, 14, 30, 241, 38, 192],⟨areaIndex (4,7,9),true,(205731/1000000)⟩⟩, .regular ⟨.polynomial 44,[243, 229, 15, 235, 242, 230, 35],⟨areaIndex (3,5,9),true,(7821/31250)⟩⟩,
   .regular ⟨.polynomial 44,[244, 230, 16, 236, 243, 231, 214],⟨areaIndex (2,4,8),true,(94743/1000000)⟩⟩, .regular ⟨.polynomial 12,[22, 229, 16, 262, 12, 41, 221],⟨areaIndex (3,5,7),true,(141367/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(141367/1000000)⟩, ⟨areaIndex (2,4,8),true,(94743/1000000)⟩, ⟨areaIndex (3,5,9),true,(7821/31250)⟩,
   ⟨areaIndex (4,7,9),true,(205731/1000000)⟩, ⟨areaIndex (0,1,9),true,(99797/1000000)⟩, ⟨areaIndex (0,4,9),true,(46683/100000)⟩,
   ⟨areaIndex (1,7,9),true,(6037/50000)⟩, ⟨areaIndex (1,3,7),true,(83431/500000)⟩, ⟨areaIndex (3,7,8),true,(62767/500000)⟩,
   ⟨areaIndex (0,7,9),true,(2463/25000)⟩, ⟨areaIndex (0,4,8),true,(38889/250000)⟩, ⟨areaIndex (1,3,9),true,(99383/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[28, 16, 252],⟨areaIndex (0,1,4),true,(11291/31250)⟩⟩, .regular ⟨.polynomial 45,[47, 17, 46],⟨areaIndex (0,2,4),true,(175251/500000)⟩⟩,
   .regular ⟨.polynomial 36,[270, 265, 2],⟨areaIndex (0,3,5),true,(327367/1000000)⟩⟩, .regular ⟨.polynomial 15,[271, 265, 11],⟨areaIndex (0,3,8),true,(155767/500000)⟩⟩,
   .regular ⟨.polynomial 50,[254, 10, 234],⟨areaIndex (1,5,9),true,(15337/50000)⟩⟩, .regular ⟨.polynomial 17,[19, 6, 243],⟨areaIndex (2,3,4),true,(338657/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[244, 18, 238],⟨areaIndex (3,4,9),true,(331299/1000000)⟩⟩, .support 38 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [4, 203] ⟨areaIndex (0,2,5),true,(48321/500000)⟩,
   .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [36, 237] ⟨areaIndex (0,2,7),true,(101421/1000000)⟩, .support 46 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [43, 52] ⟨areaIndex (2,4,7),true,(114119/1000000)⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(661343/1000000)⟩⟩, .regular ⟨.polynomial 20,[30],⟨areaIndex (2,3,4),false,(664383/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(664383/1000000)⟩, ⟨areaIndex (2,4,5),false,(661343/1000000)⟩, ⟨areaIndex (2,4,7),true,(114119/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(101421/1000000)⟩, ⟨areaIndex (0,2,5),true,(48321/500000)⟩, ⟨areaIndex (3,4,9),true,(331299/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(338657/1000000)⟩, ⟨areaIndex (1,5,9),true,(15337/50000)⟩, ⟨areaIndex (0,3,8),true,(155767/500000)⟩,
   ⟨areaIndex (0,3,5),true,(327367/1000000)⟩, ⟨areaIndex (0,2,4),true,(175251/500000)⟩, ⟨areaIndex (0,1,4),true,(11291/31250)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[52, 38, 274, 40, 278, 33, 245],⟨areaIndex (4,5,7),true,(26187/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[237, 251, 23, 9, 241, 240],⟨areaIndex (0,1,8),false,(274433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[238, 252, 24, 10, 287, 8],⟨areaIndex (2,3,8),true,(37783/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[239, 253, 25, 11, 13, 3],⟨areaIndex (2,4,8),false,(15469/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[240, 254, 26, 12, 29, 9],⟨areaIndex (3,8,9),true,(72773/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[240, 17, 280, 285, 21, 28, 12],⟨areaIndex (1,7,9),true,(60679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[48, 26, 280, 286, 41, 28],⟨areaIndex (0,4,7),true,(27581/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[241, 22, 28, 0, 297, 34, 276],⟨areaIndex (1,2,7),true,(18937/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[241, 250, 29, 283, 43, 259, 13],⟨areaIndex (3,4,7),true,(328933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[242, 251, 30, 284, 31, 254, 253],⟨areaIndex (4,7,8),true,(99609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[242, 9, 272, 274, 279, 46, 40],⟨areaIndex (2,7,9),true,(72797/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[11, 261, 24, 8, 296, 247],⟨areaIndex (0,3,8),false,(574709/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(574709/1000000)⟩, ⟨areaIndex (2,7,9),true,(72797/500000)⟩, ⟨areaIndex (4,7,8),true,(99609/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(328933/1000000)⟩, ⟨areaIndex (1,2,7),true,(18937/200000)⟩, ⟨areaIndex (0,4,7),true,(27581/200000)⟩,
   ⟨areaIndex (1,7,9),true,(60679/500000)⟩, ⟨areaIndex (3,8,9),true,(72773/500000)⟩, ⟨areaIndex (2,4,8),false,(15469/50000)⟩,
   ⟨areaIndex (2,3,8),true,(37783/250000)⟩, ⟨areaIndex (0,1,8),false,(274433/500000)⟩, ⟨areaIndex (4,5,7),true,(26187/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 11, 265, 14, 302, 23, 301],⟨areaIndex (0,1,7),true,(13073/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[242, 257, 8, 263, 48, 30],⟨areaIndex (0,4,8),true,(78133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[243, 258, 9, 264, 33, 278, 8],⟨areaIndex (1,7,8),true,(53349/500000)⟩⟩, .support 21 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [50, 254] ⟨areaIndex (1,3,4),true,(38321/100000)⟩,
   .support 40 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [46, 17] ⟨areaIndex (2,4,9),true,(21247/100000)⟩, .regular ⟨.polynomial 22,[291, 7],⟨areaIndex (0,3,4),true,(699459/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 11, 282],⟨areaIndex (0,1,4),true,(72327/200000)⟩⟩, .regular ⟨.polynomial 24,[283, 281, 18],⟨areaIndex (1,4,5),true,(63387/200000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 33, 270],⟨areaIndex (2,3,4),true,(2711/8000)⟩⟩, .regular ⟨.polynomial 27,[23, 274, 20],⟨areaIndex (2,4,5),true,(169027/500000)⟩⟩,
   .regular ⟨.polynomial 28,[275, 11, 264],⟨areaIndex (2,5,9),true,(165797/500000)⟩⟩, .regular ⟨.polynomial 29,[273, 18, 267],⟨areaIndex (3,4,9),true,(165773/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(165773/500000)⟩, ⟨areaIndex (2,5,9),true,(165797/500000)⟩, ⟨areaIndex (2,4,5),true,(169027/500000)⟩,
   ⟨areaIndex (2,3,4),true,(2711/8000)⟩, ⟨areaIndex (1,4,5),true,(63387/200000)⟩, ⟨areaIndex (0,1,4),true,(72327/200000)⟩,
   ⟨areaIndex (0,3,4),true,(699459/1000000)⟩, ⟨areaIndex (2,4,9),true,(21247/100000)⟩, ⟨areaIndex (1,3,4),true,(38321/100000)⟩,
   ⟨areaIndex (1,7,8),true,(53349/500000)⟩, ⟨areaIndex (0,4,8),true,(78133/500000)⟩, ⟨areaIndex (0,1,7),true,(13073/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 2,[6, 298, 304, 10, 12],⟨areaIndex (0,4,7),true,(69237/500000)⟩⟩, .regular ⟨.polynomial 41,[315, 9, 6, 297, 265],⟨areaIndex (1,2,4),true,(6769/62500)⟩⟩,
   .regular ⟨.polynomial 3,[311, 276, 34, 5, 262],⟨areaIndex (2,3,8),true,(37803/250000)⟩⟩, .regular ⟨.polynomial 4,[312, 3, 9, 284, 27],⟨areaIndex (0,3,9),true,(27527/125000)⟩⟩,
   .regular ⟨.polynomial 31,[36, 4, 0, 278, 264],⟨areaIndex (3,8,9),true,(72899/500000)⟩⟩, .regular ⟨.polynomial 6,[11, 273, 46, 279, 258],⟨areaIndex (0,4,8),true,(156289/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 33, 13, 310, 287, 5, 30],⟨areaIndex (0,7,9),true,(12467/125000)⟩⟩, .regular ⟨.polynomial 10,[311, 294, 305, 15, 39, 295, 270],⟨areaIndex (3,7,8),true,(25119/200000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 26, 8, 19, 4, 296, 266],⟨areaIndex (1,3,7),true,(3379/20000)⟩⟩, .regular ⟨.polynomial 48,[47, 25, 10, 0, 290, 295, 241],⟨areaIndex (1,7,9),true,(30641/250000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 11, 10, 38, 6, 12, 242],⟨areaIndex (0,4,9),true,(469379/1000000)⟩⟩, .regular ⟨.polynomial 51,[17, 24, 11, 38, 7, 37, 269],⟨areaIndex (2,3,7),true,(182453/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(182453/1000000)⟩, ⟨areaIndex (0,4,9),true,(469379/1000000)⟩, ⟨areaIndex (1,7,9),true,(30641/250000)⟩,
   ⟨areaIndex (1,3,7),true,(3379/20000)⟩, ⟨areaIndex (3,7,8),true,(25119/200000)⟩, ⟨areaIndex (0,7,9),true,(12467/125000)⟩,
   ⟨areaIndex (0,4,8),true,(156289/1000000)⟩, ⟨areaIndex (3,8,9),true,(72899/500000)⟩, ⟨areaIndex (0,3,9),true,(27527/125000)⟩,
   ⟨areaIndex (2,3,8),true,(37803/250000)⟩, ⟨areaIndex (1,2,4),true,(6769/62500)⟩, ⟨areaIndex (0,4,7),true,(69237/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 43,[50, 38, 13, 27, 293, 35, 244],⟨areaIndex (4,7,9),true,(10389/50000)⟩⟩, .regular ⟨.polynomial 44,[295, 281, 14, 287, 294, 282, 33],⟨areaIndex (3,5,9),true,(126333/500000)⟩⟩,
   .regular ⟨.polynomial 44,[296, 282, 15, 288, 295, 283, 266],⟨areaIndex (2,4,8),true,(94841/1000000)⟩⟩, .regular ⟨.polynomial 12,[21, 281, 15, 314, 11, 38, 273],⟨areaIndex (3,5,7),true,(141693/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[27, 15, 304],⟨areaIndex (0,1,4),true,(90551/250000)⟩⟩, .regular ⟨.polynomial 45,[44, 16, 43],⟨areaIndex (0,2,4),true,(177007/500000)⟩⟩,
   .regular ⟨.polynomial 36,[322, 317, 2],⟨areaIndex (0,3,5),true,(327693/1000000)⟩⟩, .regular ⟨.polynomial 15,[323, 317, 11],⟨areaIndex (0,3,8),true,(62319/200000)⟩⟩,
   .regular ⟨.polynomial 50,[306, 10, 286],⟨areaIndex (1,5,9),true,(77141/250000)⟩⟩, .regular ⟨.polynomial 17,[18, 6, 295],⟨areaIndex (2,3,4),true,(339053/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 299, 6],⟨areaIndex (2,3,5),true,(208573/500000)⟩⟩, .regular ⟨.polynomial 18,[297, 18, 291],⟨areaIndex (3,4,9),true,(165899/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(165899/500000)⟩, ⟨areaIndex (2,3,5),true,(208573/500000)⟩, ⟨areaIndex (2,3,4),true,(339053/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(77141/250000)⟩, ⟨areaIndex (0,3,8),true,(62319/200000)⟩, ⟨areaIndex (0,3,5),true,(327693/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(177007/500000)⟩, ⟨areaIndex (0,1,4),true,(90551/250000)⟩, ⟨areaIndex (3,5,7),true,(141693/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(94841/1000000)⟩, ⟨areaIndex (3,5,9),true,(126333/500000)⟩, ⟨areaIndex (4,7,9),true,(10389/50000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.support 38 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [5, 256] ⟨areaIndex (0,2,5),true,(48369/500000)⟩, .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [36, 290] ⟨areaIndex (0,2,7),true,(20333/200000)⟩,
   .support 46 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [41, 50] ⟨areaIndex (2,4,7),true,(28827/250000)⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(660947/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[30],⟨areaIndex (2,3,4),false,(330973/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[51, 38, 327, 40, 331, 33, 298],⟨areaIndex (4,5,7),true,(130943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[290, 304, 24, 10, 294, 293],⟨areaIndex (0,1,8),false,(274431/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[291, 305, 25, 11, 340, 9],⟨areaIndex (2,3,8),true,(75651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[292, 306, 26, 12, 14, 3],⟨areaIndex (2,4,8),false,(38459/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[293, 307, 27, 13, 29, 9],⟨areaIndex (3,8,9),true,(72957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[46, 26, 332, 338, 40, 28],⟨areaIndex (0,4,7),true,(69239/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[293, 22, 28, 0, 349, 33, 328],⟨areaIndex (1,2,7),true,(47367/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(47367/500000)⟩, ⟨areaIndex (0,4,7),true,(69239/500000)⟩, ⟨areaIndex (3,8,9),true,(72957/500000)⟩,
   ⟨areaIndex (2,4,8),false,(38459/125000)⟩, ⟨areaIndex (2,3,8),true,(75651/500000)⟩, ⟨areaIndex (0,1,8),false,(274431/500000)⟩,
   ⟨areaIndex (4,5,7),true,(130943/1000000)⟩, ⟨areaIndex (2,3,4),false,(330973/500000)⟩, ⟨areaIndex (2,4,5),false,(660947/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(28827/250000)⟩, ⟨areaIndex (0,2,7),true,(20333/200000)⟩, ⟨areaIndex (0,2,5),true,(48369/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[293, 302, 29, 335, 42, 311, 12],⟨areaIndex (3,4,7),true,(329003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[294, 303, 30, 336, 31, 306, 305],⟨areaIndex (4,7,8),true,(99687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[294, 8, 324, 326, 331, 45, 39],⟨areaIndex (2,7,9),true,(145963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 313, 24, 7, 348, 299],⟨areaIndex (0,3,8),false,(573573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 10, 317, 13, 354, 23, 353],⟨areaIndex (0,1,7),true,(65439/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[294, 309, 7, 315, 47, 30],⟨areaIndex (0,4,8),true,(156631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[295, 310, 8, 316, 33, 330, 32],⟨areaIndex (1,7,8),true,(107139/1000000)⟩⟩, .support 21 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [49, 306] ⟨areaIndex (1,3,4),true,(383303/1000000)⟩,
   .support 40 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [45, 16] ⟨areaIndex (2,4,9),true,(2131/10000)⟩, .regular ⟨.polynomial 22,[343, 7],⟨areaIndex (0,3,4),true,(699537/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 11, 334],⟨areaIndex (0,1,4),true,(90589/250000)⟩⟩, .regular ⟨.polynomial 24,[335, 333, 17],⟨areaIndex (1,4,5),true,(316943/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(316943/1000000)⟩, ⟨areaIndex (0,1,4),true,(90589/250000)⟩, ⟨areaIndex (0,3,4),true,(699537/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(2131/10000)⟩, ⟨areaIndex (1,3,4),true,(383303/1000000)⟩, ⟨areaIndex (1,7,8),true,(107139/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(156631/1000000)⟩, ⟨areaIndex (0,1,7),true,(65439/500000)⟩, ⟨areaIndex (0,3,8),false,(573573/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(145963/1000000)⟩, ⟨areaIndex (4,7,8),true,(99687/1000000)⟩, ⟨areaIndex (3,4,7),true,(329003/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 26,[16, 33, 322],⟨areaIndex (2,3,4),true,(339143/1000000)⟩⟩, .regular ⟨.polynomial 27,[22, 326, 19],⟨areaIndex (2,4,5),true,(339251/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[327, 11, 316],⟨areaIndex (2,5,9),true,(331963/1000000)⟩⟩, .regular ⟨.polynomial 29,[325, 17, 319],⟨areaIndex (3,4,9),true,(165957/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 350, 356, 10, 12],⟨areaIndex (0,4,7),true,(6941/50000)⟩⟩, .regular ⟨.polynomial 41,[367, 9, 6, 349, 317],⟨areaIndex (1,2,4),true,(54211/500000)⟩⟩,
   .regular ⟨.polynomial 3,[363, 328, 34, 5, 314],⟨areaIndex (2,3,8),true,(30267/200000)⟩⟩, .regular ⟨.polynomial 4,[364, 3, 9, 336, 26],⟨areaIndex (0,3,9),true,(110587/500000)⟩⟩,
   .regular ⟨.polynomial 31,[36, 4, 0, 330, 316],⟨areaIndex (3,8,9),true,(146061/1000000)⟩⟩, .regular ⟨.polynomial 42,[353, 5, 13, 338, 28],⟨areaIndex (1,3,9),true,(25121/250000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 326, 47, 332, 311],⟨areaIndex (0,4,8),true,(156641/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 33, 14, 363, 340, 6, 30],⟨areaIndex (0,7,9),true,(100419/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(100419/1000000)⟩, ⟨areaIndex (0,4,8),true,(156641/1000000)⟩, ⟨areaIndex (1,3,9),true,(25121/250000)⟩,
   ⟨areaIndex (3,8,9),true,(146061/1000000)⟩, ⟨areaIndex (0,3,9),true,(110587/500000)⟩, ⟨areaIndex (2,3,8),true,(30267/200000)⟩,
   ⟨areaIndex (1,2,4),true,(54211/500000)⟩, ⟨areaIndex (0,4,7),true,(6941/50000)⟩, ⟨areaIndex (3,4,9),true,(165957/500000)⟩,
   ⟨areaIndex (2,5,9),true,(331963/1000000)⟩, ⟨areaIndex (2,4,5),true,(339251/1000000)⟩, ⟨areaIndex (2,3,4),true,(339143/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 10,[364, 347, 358, 16, 40, 348, 323],⟨areaIndex (3,7,8),true,(125619/1000000)⟩⟩, .regular ⟨.polynomial 32,[15, 51, 9, 20, 5, 349, 319],⟨areaIndex (1,3,7),true,(170131/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[48, 26, 11, 0, 343, 348, 294],⟨areaIndex (1,7,9),true,(61763/500000)⟩⟩, .regular ⟨.polynomial 33,[17, 12, 11, 38, 7, 13, 295],⟨areaIndex (0,4,9),true,(470683/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[18, 25, 12, 38, 8, 37, 322],⟨areaIndex (2,3,7),true,(183317/1000000)⟩⟩, .regular ⟨.polynomial 43,[51, 38, 14, 28, 346, 35, 297],⟨areaIndex (4,7,9),true,(208777/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[357, 334, 45, 340, 8, 335, 318],⟨areaIndex (1,4,8),true,(93087/1000000)⟩⟩, .regular ⟨.polynomial 44,[44, 335, 16, 341, 348, 336, 34],⟨areaIndex (3,5,9),true,(15909/62500)⟩⟩,
   .regular ⟨.polynomial 44,[45, 336, 17, 342, 349, 337, 320],⟨areaIndex (2,4,8),true,(47509/500000)⟩⟩, .regular ⟨.polynomial 12,[23, 335, 17, 368, 13, 39, 327],⟨areaIndex (3,5,7),true,(28377/200000)⟩⟩,
   .regular ⟨.polynomial 35,[29, 17, 358],⟨areaIndex (0,1,4),true,(181349/500000)⟩⟩, .regular ⟨.polynomial 36,[375, 370, 1],⟨areaIndex (0,3,5),true,(65577/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(65577/200000)⟩, ⟨areaIndex (0,1,4),true,(181349/500000)⟩, ⟨areaIndex (3,5,7),true,(28377/200000)⟩,
   ⟨areaIndex (2,4,8),true,(47509/500000)⟩, ⟨areaIndex (3,5,9),true,(15909/62500)⟩, ⟨areaIndex (1,4,8),true,(93087/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(208777/1000000)⟩, ⟨areaIndex (2,3,7),true,(183317/1000000)⟩, ⟨areaIndex (0,4,9),true,(470683/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(61763/500000)⟩, ⟨areaIndex (1,3,7),true,(170131/1000000)⟩, ⟨areaIndex (3,7,8),true,(125619/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 15,[376, 370, 11],⟨areaIndex (0,3,8),true,(311619/1000000)⟩⟩, .regular ⟨.polynomial 50,[359, 10, 339],⟨areaIndex (1,5,9),true,(154763/500000)⟩⟩,
   .regular ⟨.polynomial 17,[19, 5, 348],⟨areaIndex (2,3,4),true,(339353/1000000)⟩⟩, .regular ⟨.polynomial 52,[10, 352, 5],⟨areaIndex (2,3,5),true,(209101/500000)⟩⟩,
   .regular ⟨.polynomial 18,[350, 19, 344],⟨areaIndex (3,4,9),true,(332061/1000000)⟩⟩, .support 38 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [5, 309] ⟨areaIndex (0,2,5),true,(48397/500000)⟩,
   .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [37, 343] ⟨areaIndex (0,2,7),true,(5089/50000)⟩, .support 46 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [42, 50] ⟨areaIndex (2,4,7),true,(116117/1000000)⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(660647/1000000)⟩⟩, .regular ⟨.polynomial 20,[31],⟨areaIndex (2,3,4),false,(660749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[51, 39, 380, 41, 384, 34, 351],⟨areaIndex (4,5,7),true,(26189/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[343, 357, 24, 10, 392, 8],⟨areaIndex (2,3,8),true,(75711/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(75711/500000)⟩, ⟨areaIndex (4,5,7),true,(26189/200000)⟩, ⟨areaIndex (2,3,4),false,(660749/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(660647/1000000)⟩, ⟨areaIndex (2,4,7),true,(116117/1000000)⟩, ⟨areaIndex (0,2,7),true,(5089/50000)⟩,
   ⟨areaIndex (0,2,5),true,(48397/500000)⟩, ⟨areaIndex (3,4,9),true,(332061/1000000)⟩, ⟨areaIndex (2,3,5),true,(209101/500000)⟩,
   ⟨areaIndex (2,3,4),true,(339353/1000000)⟩, ⟨areaIndex (1,5,9),true,(154763/500000)⟩, ⟨areaIndex (0,3,8),true,(311619/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[344, 358, 25, 11, 28, 7],⟨areaIndex (3,8,9),true,(1169/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[45, 24, 383, 389, 39, 26],⟨areaIndex (0,4,7),true,(69411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[344, 20, 26, 0, 400, 32, 379],⟨areaIndex (1,2,7),true,(94759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[344, 353, 27, 386, 41, 362, 10],⟨areaIndex (3,4,7),true,(329039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[345, 354, 28, 387, 29, 357, 356],⟨areaIndex (4,7,8),true,(24931/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[345, 6, 375, 377, 382, 44, 38],⟨areaIndex (2,7,9),true,(146111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[8, 364, 21, 6, 399, 350],⟨areaIndex (0,3,8),false,(572847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[10, 8, 368, 11, 405, 20, 404],⟨areaIndex (0,1,7),true,(26193/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[345, 360, 7, 366, 46, 28],⟨areaIndex (0,4,8),true,(9801/62500)⟩⟩, .support 21 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [47, 356] ⟨areaIndex (1,3,4),true,(191673/500000)⟩,
   .support 40 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [43, 13] ⟨areaIndex (2,4,9),true,(213391/1000000)⟩, .regular ⟨.polynomial 22,[393, 6],⟨areaIndex (0,3,4),true,(349787/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(349787/500000)⟩, ⟨areaIndex (2,4,9),true,(213391/1000000)⟩, ⟨areaIndex (1,3,4),true,(191673/500000)⟩,
   ⟨areaIndex (0,4,8),true,(9801/62500)⟩, ⟨areaIndex (0,1,7),true,(26193/200000)⟩, ⟨areaIndex (0,3,8),false,(572847/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(146111/1000000)⟩, ⟨areaIndex (4,7,8),true,(24931/250000)⟩, ⟨areaIndex (3,4,7),true,(329039/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(94759/1000000)⟩, ⟨areaIndex (0,4,7),true,(69411/500000)⟩, ⟨areaIndex (3,8,9),true,(1169/8000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 26,[12, 27, 370],⟨areaIndex (2,3,4),true,(4243/12500)⟩⟩, .regular ⟨.polynomial 27,[17, 374, 14],⟨areaIndex (2,4,5),true,(170031/500000)⟩⟩,
   .regular ⟨.polynomial 28,[375, 8, 364],⟨areaIndex (2,5,9),true,(332111/1000000)⟩⟩, .regular ⟨.polynomial 29,[373, 14, 367],⟨areaIndex (3,4,9),true,(2657/8000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 398, 404, 7, 9],⟨areaIndex (0,4,7),true,(17379/125000)⟩⟩, .regular ⟨.polynomial 3,[410, 375, 28, 4, 361],⟨areaIndex (2,3,8),true,(75727/500000)⟩⟩,
   .regular ⟨.polynomial 4,[411, 2, 6, 383, 20],⟨areaIndex (0,3,9),true,(221659/1000000)⟩⟩, .regular ⟨.polynomial 31,[30, 3, 0, 377, 363],⟨areaIndex (3,8,9),true,(146201/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[400, 4, 10, 385, 22],⟨areaIndex (1,3,9),true,(50351/500000)⟩⟩, .regular ⟨.polynomial 6,[9, 373, 41, 379, 358],⟨areaIndex (0,4,8),true,(156821/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 27, 11, 410, 387, 5, 24],⟨areaIndex (0,7,9),true,(50381/500000)⟩⟩, .regular ⟨.polynomial 10,[411, 40, 405, 13, 34, 395, 370],⟨areaIndex (3,7,8),true,(31411/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(31411/250000)⟩, ⟨areaIndex (0,7,9),true,(50381/500000)⟩, ⟨areaIndex (0,4,8),true,(156821/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(50351/500000)⟩, ⟨areaIndex (3,8,9),true,(146201/1000000)⟩, ⟨areaIndex (0,3,9),true,(221659/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(75727/500000)⟩, ⟨areaIndex (0,4,7),true,(17379/125000)⟩, ⟨areaIndex (3,4,9),true,(2657/8000)⟩,
   ⟨areaIndex (2,5,9),true,(332111/1000000)⟩, ⟨areaIndex (2,4,5),true,(170031/500000)⟩, ⟨areaIndex (2,3,4),true,(4243/12500)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 32,[12, 45, 8, 16, 5, 396, 366],⟨areaIndex (1,3,7),true,(21377/125000)⟩⟩, .regular ⟨.polynomial 48,[41, 22, 10, 0, 390, 395, 341],⟨areaIndex (1,7,9),true,(1941/15625)⟩⟩,
   .regular ⟨.polynomial 33,[14, 11, 10, 32, 7, 12, 342],⟨areaIndex (0,4,9),true,(3771/8000)⟩⟩, .regular ⟨.polynomial 51,[15, 21, 11, 32, 8, 31, 369],⟨areaIndex (2,3,7),true,(7351/40000)⟩⟩,
   .regular ⟨.polynomial 53,[403, 380, 38, 386, 7, 381, 364],⟨areaIndex (1,4,8),true,(4661/50000)⟩⟩, .regular ⟨.polynomial 44,[37, 381, 14, 387, 394, 382, 365],⟨areaIndex (2,4,8),true,(47577/500000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 380, 14, 413, 11, 31, 372],⟨areaIndex (3,5,7),true,(4437/31250)⟩⟩, .regular ⟨.polynomial 35,[23, 14, 403],⟨areaIndex (0,1,4),true,(362997/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[420, 415, 1],⟨areaIndex (0,3,5),true,(20499/62500)⟩⟩, .regular ⟨.polynomial 15,[421, 415, 9],⟨areaIndex (0,3,8),true,(77911/250000)⟩⟩,
   .regular ⟨.polynomial 50,[404, 8, 384],⟨areaIndex (1,5,9),true,(19389/62500)⟩⟩, .regular ⟨.polynomial 17,[17, 5, 393],⟨areaIndex (2,3,4),true,(42451/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(42451/125000)⟩, ⟨areaIndex (1,5,9),true,(19389/62500)⟩, ⟨areaIndex (0,3,8),true,(77911/250000)⟩,
   ⟨areaIndex (0,3,5),true,(20499/62500)⟩, ⟨areaIndex (0,1,4),true,(362997/1000000)⟩, ⟨areaIndex (3,5,7),true,(4437/31250)⟩,
   ⟨areaIndex (2,4,8),true,(47577/500000)⟩, ⟨areaIndex (1,4,8),true,(4661/50000)⟩, ⟨areaIndex (2,3,7),true,(7351/40000)⟩,
   ⟨areaIndex (0,4,9),true,(3771/8000)⟩, ⟨areaIndex (1,7,9),true,(1941/15625)⟩, ⟨areaIndex (1,3,7),true,(21377/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 52,[8, 397, 5],⟨areaIndex (2,3,5),true,(418759/1000000)⟩⟩, .regular ⟨.polynomial 18,[395, 17, 389],⟨areaIndex (3,4,9),true,(332201/1000000)⟩⟩,
   .support 38 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [5, 354] ⟨areaIndex (0,2,5),true,(12103/125000)⟩, .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [31, 388] ⟨areaIndex (0,2,7),true,(12731/125000)⟩,
   .support 46 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [36, 42] ⟨areaIndex (2,4,7),true,(58257/500000)⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(82549/125000)⟩⟩,
   .regular ⟨.polynomial 20,[28],⟨areaIndex (2,3,4),false,(329969/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[387, 401, 21, 9, 436, 7],⟨areaIndex (2,3,8),true,(6061/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[388, 402, 22, 10, 25, 6],⟨areaIndex (3,8,9),true,(146239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[386, 395, 22, 428, 33, 404, 7],⟨areaIndex (3,4,7),true,(164529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[387, 396, 23, 429, 24, 399, 398],⟨areaIndex (4,7,8),true,(99743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[387, 48, 417, 419, 424, 36, 32],⟨areaIndex (2,7,9),true,(5847/40000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(5847/40000)⟩, ⟨areaIndex (4,7,8),true,(99743/1000000)⟩, ⟨areaIndex (3,4,7),true,(164529/500000)⟩,
   ⟨areaIndex (3,8,9),true,(146239/1000000)⟩, ⟨areaIndex (2,3,8),true,(6061/40000)⟩, ⟨areaIndex (2,3,4),false,(329969/500000)⟩,
   ⟨areaIndex (2,4,5),false,(82549/125000)⟩, ⟨areaIndex (2,4,7),true,(58257/500000)⟩, ⟨areaIndex (0,2,7),true,(12731/125000)⟩,
   ⟨areaIndex (0,2,5),true,(12103/125000)⟩, ⟨areaIndex (3,4,9),true,(332201/1000000)⟩, ⟨areaIndex (2,3,5),true,(418759/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[5, 406, 18, 4, 441, 392],⟨areaIndex (0,3,8),false,(572333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[7, 50, 410, 8, 447, 17, 446],⟨areaIndex (0,1,7),true,(65511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[387, 402, 5, 408, 38, 23],⟨areaIndex (0,4,8),true,(156913/1000000)⟩⟩, .support 21 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [39, 398] ⟨areaIndex (1,3,4),true,(191683/500000)⟩,
   .support 40 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [37, 10] ⟨areaIndex (2,4,9),true,(53383/250000)⟩, .regular ⟨.polynomial 22,[435, 6],⟨areaIndex (0,3,4),true,(699593/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 24, 412],⟨areaIndex (2,3,4),true,(339679/1000000)⟩⟩, .regular ⟨.polynomial 27,[14, 416, 56],⟨areaIndex (2,4,5),true,(340459/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[417, 8, 406],⟨areaIndex (2,5,9),true,(13287/40000)⟩⟩, .regular ⟨.polynomial 29,[415, 12, 409],⟨areaIndex (3,4,9),true,(332239/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 440, 446, 7, 9],⟨areaIndex (0,4,7),true,(17397/125000)⟩⟩, .regular ⟨.polynomial 3,[452, 417, 25, 4, 403],⟨areaIndex (2,3,8),true,(151551/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(151551/1000000)⟩, ⟨areaIndex (0,4,7),true,(17397/125000)⟩, ⟨areaIndex (3,4,9),true,(332239/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(13287/40000)⟩, ⟨areaIndex (2,4,5),true,(340459/1000000)⟩, ⟨areaIndex (2,3,4),true,(339679/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(699593/1000000)⟩, ⟨areaIndex (2,4,9),true,(53383/250000)⟩, ⟨areaIndex (1,3,4),true,(191683/500000)⟩,
   ⟨areaIndex (0,4,8),true,(156913/1000000)⟩, ⟨areaIndex (0,1,7),true,(65511/500000)⟩, ⟨areaIndex (0,3,8),false,(572333/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 4,[453, 2, 6, 425, 17],⟨areaIndex (0,3,9),true,(27747/125000)⟩⟩, .regular ⟨.polynomial 31,[27, 3, 0, 419, 405],⟨areaIndex (3,8,9),true,(9143/62500)⟩⟩,
   .regular ⟨.polynomial 42,[442, 4, 10, 427, 19],⟨areaIndex (1,3,9),true,(25211/250000)⟩⟩, .regular ⟨.polynomial 6,[9, 415, 36, 421, 400],⟨areaIndex (0,4,8),true,(39229/250000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 24, 11, 452, 429, 5, 21],⟨areaIndex (0,7,9),true,(50489/500000)⟩⟩, .regular ⟨.polynomial 10,[453, 36, 447, 13, 31, 437, 412],⟨areaIndex (3,7,8),true,(15709/125000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 9, 8, 27, 5, 10, 382],⟨areaIndex (0,4,9),true,(471747/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 19, 9, 27, 6, 26, 409],⟨areaIndex (2,3,7),true,(18401/100000)⟩⟩,
   .regular ⟨.polynomial 53,[443, 420, 33, 426, 5, 421, 404],⟨areaIndex (1,4,8),true,(46657/500000)⟩⟩, .regular ⟨.polynomial 44,[32, 421, 12, 427, 434, 422, 405],⟨areaIndex (2,4,8),true,(11903/125000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 420, 12, 453, 9, 71, 412],⟨areaIndex (3,5,7),true,(28409/200000)⟩⟩, .regular ⟨.polynomial 35,[21, 12, 443],⟨areaIndex (0,1,4),true,(181599/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(181599/500000)⟩, ⟨areaIndex (3,5,7),true,(28409/200000)⟩, ⟨areaIndex (2,4,8),true,(11903/125000)⟩,
   ⟨areaIndex (1,4,8),true,(46657/500000)⟩, ⟨areaIndex (2,3,7),true,(18401/100000)⟩, ⟨areaIndex (0,4,9),true,(471747/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(15709/125000)⟩, ⟨areaIndex (0,7,9),true,(50489/500000)⟩, ⟨areaIndex (0,4,8),true,(39229/250000)⟩,
   ⟨areaIndex (1,3,9),true,(25211/250000)⟩, ⟨areaIndex (3,8,9),true,(9143/62500)⟩, ⟨areaIndex (0,3,9),true,(27747/125000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 15,[460, 454, 6],⟨areaIndex (0,3,8),true,(38959/125000)⟩⟩, .regular ⟨.polynomial 17,[13, 3, 431],⟨areaIndex (2,3,4),true,(13591/40000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 435, 3],⟨areaIndex (2,3,5),true,(83811/200000)⟩⟩, .regular ⟨.polynomial 18,[433, 13, 427],⟨areaIndex (3,4,9),true,(5192/15625)⟩⟩,
   .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [26, 425] ⟨areaIndex (0,2,7),true,(25473/250000)⟩, .support 46 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [31, 34] ⟨areaIndex (2,4,7),true,(58391/500000)⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(26409/40000)⟩⟩, .regular ⟨.polynomial 20,[23],⟨areaIndex (2,3,4),false,(659541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[424, 438, 16, 7, 473, 6],⟨areaIndex (2,3,8),true,(75799/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[425, 439, 17, 8, 20, 5],⟨areaIndex (3,8,9),true,(146317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[423, 432, 17, 465, 28, 441, 6],⟨areaIndex (3,4,7),true,(329069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[424, 433, 18, 466, 19, 436, 435],⟨areaIndex (4,7,8),true,(99753/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(99753/1000000)⟩, ⟨areaIndex (3,4,7),true,(329069/1000000)⟩, ⟨areaIndex (3,8,9),true,(146317/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(75799/500000)⟩, ⟨areaIndex (2,3,4),false,(659541/1000000)⟩, ⟨areaIndex (2,4,5),false,(26409/40000)⟩,
   ⟨areaIndex (2,4,7),true,(58391/500000)⟩, ⟨areaIndex (0,2,7),true,(25473/250000)⟩, ⟨areaIndex (3,4,9),true,(5192/15625)⟩,
   ⟨areaIndex (2,3,5),true,(83811/200000)⟩, ⟨areaIndex (2,3,4),true,(13591/40000)⟩, ⟨areaIndex (0,3,8),true,(38959/125000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[424, 85, 454, 456, 461, 31, 27],⟨areaIndex (2,7,9),true,(73103/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[5, 443, 15, 4, 478, 429],⟨areaIndex (0,3,8),false,(572077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[7, 87, 447, 8, 484, 14, 483],⟨areaIndex (0,1,7),true,(6553/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[424, 439, 5, 445, 33, 20],⟨areaIndex (0,4,8),true,(78483/500000)⟩⟩,
   .support 21 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [34, 435] ⟨areaIndex (1,3,4),true,(383377/1000000)⟩, .support 40 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [32, 10] ⟨areaIndex (2,4,9),true,(213603/1000000)⟩,
   .regular ⟨.polynomial 22,[472, 6],⟨areaIndex (0,3,4),true,(699603/1000000)⟩⟩, .regular ⟨.polynomial 26,[10, 21, 449],⟨areaIndex (2,3,4),true,(169911/500000)⟩⟩,
   .regular ⟨.polynomial 28,[453, 7, 442],⟨areaIndex (2,5,9),true,(166103/500000)⟩⟩, .regular ⟨.polynomial 29,[451, 11, 445],⟨areaIndex (3,4,9),true,(332317/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 476, 482, 6, 8],⟨areaIndex (0,4,7),true,(8703/62500)⟩⟩, .regular ⟨.polynomial 3,[488, 453, 22, 3, 439],⟨areaIndex (2,3,8),true,(30323/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(30323/200000)⟩, ⟨areaIndex (0,4,7),true,(8703/62500)⟩, ⟨areaIndex (3,4,9),true,(332317/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(166103/500000)⟩, ⟨areaIndex (2,3,4),true,(169911/500000)⟩, ⟨areaIndex (0,3,4),true,(699603/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(213603/1000000)⟩, ⟨areaIndex (1,3,4),true,(383377/1000000)⟩, ⟨areaIndex (0,4,8),true,(78483/500000)⟩,
   ⟨areaIndex (0,1,7),true,(6553/50000)⟩, ⟨areaIndex (0,3,8),false,(572077/1000000)⟩, ⟨areaIndex (2,7,9),true,(73103/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 4,[489, 2, 5, 461, 16],⟨areaIndex (0,3,9),true,(11107/50000)⟩⟩, .regular ⟨.polynomial 31,[24, 3, 0, 455, 441],⟨areaIndex (3,8,9),true,(29269/200000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 450, 31, 456, 435],⟨areaIndex (0,4,8),true,(156967/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 22, 9, 487, 464, 4, 19],⟨areaIndex (0,7,9),true,(101093/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[488, 31, 482, 11, 27, 472, 447],⟨areaIndex (3,7,8),true,(125693/1000000)⟩⟩, .regular ⟨.polynomial 51,[10, 16, 7, 24, 4, 23, 443],⟨areaIndex (2,3,7),true,(23019/125000)⟩⟩,
   .regular ⟨.polynomial 44,[27, 454, 9, 460, 467, 455, 438],⟨areaIndex (2,4,8),true,(95261/1000000)⟩⟩, .regular ⟨.polynomial 12,[12, 453, 9, 486, 6, 104, 445],⟨areaIndex (3,5,7),true,(142079/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 9, 476],⟨areaIndex (0,1,4),true,(90827/250000)⟩⟩, .regular ⟨.polynomial 36,[493, 488, 1],⟨areaIndex (0,3,5),true,(328079/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[494, 488, 5],⟨areaIndex (0,3,8),true,(311693/1000000)⟩⟩, .regular ⟨.polynomial 17,[11, 4, 465],⟨areaIndex (2,3,4),true,(84969/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(84969/250000)⟩, ⟨areaIndex (0,3,8),true,(311693/1000000)⟩, ⟨areaIndex (0,3,5),true,(328079/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(90827/250000)⟩, ⟨areaIndex (3,5,7),true,(142079/1000000)⟩, ⟨areaIndex (2,4,8),true,(95261/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(23019/125000)⟩, ⟨areaIndex (3,7,8),true,(125693/1000000)⟩, ⟨areaIndex (0,7,9),true,(101093/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(156967/1000000)⟩, ⟨areaIndex (3,8,9),true,(29269/200000)⟩, ⟨areaIndex (0,3,9),true,(11107/50000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 52,[6, 469, 4],⟨areaIndex (2,3,5),true,(419231/1000000)⟩⟩, .regular ⟨.polynomial 18,[467, 11, 461],⟨areaIndex (3,4,9),true,(66469/200000)⟩⟩,
   .support 46 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [27, 30] ⟨areaIndex (2,4,7),true,(58457/500000)⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (3,4,5),false,(580769/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(165031/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[457, 471, 14, 6, 16, 3],⟨areaIndex (3,8,9),true,(36591/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[455, 464, 14, 497, 23, 473, 4],⟨areaIndex (3,4,7),true,(82269/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[456, 465, 15, 498, 16, 468, 467],⟨areaIndex (4,7,8),true,(49879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[4, 469, 472, 474, 481, 26, 23],⟨areaIndex (2,8,9),true,(150617/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(150617/1000000)⟩, ⟨areaIndex (4,7,8),true,(49879/500000)⟩, ⟨areaIndex (3,4,7),true,(82269/250000)⟩,
   ⟨areaIndex (3,8,9),true,(36591/250000)⟩, ⟨areaIndex (2,4,5),false,(165031/250000)⟩, ⟨areaIndex (3,4,5),false,(580769/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(58457/500000)⟩, ⟨areaIndex (3,4,9),true,(66469/200000)⟩, ⟨areaIndex (2,3,5),true,(419231/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(90827/250000)⟩, ⟨areaIndex (0,3,4),true,(699603/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(328079/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(311693/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(11107/50000)⟩, ⟨areaIndex (0,4,7),true,(8703/62500)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(165031/250000)⟩, ⟨areaIndex (2,4,7),true,(58457/500000)⟩, ⟨areaIndex (2,4,8),true,(95261/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(166103/500000)⟩, ⟨areaIndex (2,8,9),true,(150617/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(82269/250000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(66469/200000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(125693/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(36591/250000)⟩, ⟨areaIndex (4,7,8),true,(49879/500000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmpmpStage0
