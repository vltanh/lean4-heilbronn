module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmpmmStage0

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
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,7,9) false, Bracket.fact (0,3,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(77024488781/100000000000)⟩, ⟨areaIndex (3,5,9),false,(824219507/1000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (2,3,4),false,(864823451/1000000000)⟩, ⟨areaIndex (1,4,5),false,(628737/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,2,4),false,(85153924157/100000000000)⟩, ⟨areaIndex (0,2,3),false,(208616938899/250000000000)⟩,
   ⟨areaIndex (0,1,8),false,(76542768289/125000000000)⟩, ⟨areaIndex (0,1,4),false,(145825957539/250000000000)⟩, ⟨areaIndex (0,1,3),false,(79949032789/125000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(415943/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(415943/1000000)⟩, ⟨areaIndex (1,3,4),true,(377239459/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(82513010571/250000000000)⟩, ⟨areaIndex (0,2,3),true,(15318139679/62500000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (77024488781/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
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
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (584057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (208616938899/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (82513010571/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 3 1 2 4 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 7 3 4 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 0 3 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 4 3 5 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 7 0 2 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 9 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,4,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,4,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,4,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (3,5,7,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((-1),[(0,8,9),(0,1,8)]), ((1023/1000),[(0,8,9)]), ((-1023/1000),[(1,8,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((1),[(3,4,7),(3,4,9)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(4,7,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[(0,3,4),(0,1,4)]), ((-20164/15625),[(0,3,4)]), ((20164/15625),[(1,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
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
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((1),[(0,3,4),(3,4,9)]), ((-20164/15625),[(0,3,4)]), ((-20164/15625),[(0,4,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 0)
        (c := 1) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation27 : Relation := .fan (0,2,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,8,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,4,5) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,3,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (3,4,9) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (3,5,9) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 8 1 4 7 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 4 7 0 1 2 3

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,1,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,2,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,4,5,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 0 8 1 2 4 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 7 9 0 2 5 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,7,8,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def terms45 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation46 : Relation := .fan (2,4,5) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 64, 36],⟨areaIndex (0,4,7),false,(49663/125000)⟩⟩, .regular ⟨.polynomial 1,[7, 52, 23],⟨areaIndex (0,3,8),false,(6629/10000)⟩⟩,
   .regular ⟨.polynomial 2,[69, 58, 68, 63, 9],⟨areaIndex (0,1,3),true,(2439/15625)⟩⟩, .regular ⟨.polynomial 3,[59, 51, 57, 54, 1],⟨areaIndex (0,4,7),true,(11041/100000)⟩⟩,
   .regular ⟨.polynomial 4,[71, 44, 70, 49, 15],⟨areaIndex (1,2,4),true,(4771/50000)⟩⟩, .regular ⟨.polynomial 5,[66, 27, 58, 37, 11],⟨areaIndex (2,3,8),true,(59273/500000)⟩⟩,
   .regular ⟨.polynomial 6,[67, 27, 62, 36, 10],⟨areaIndex (0,3,9),true,(76849/500000)⟩⟩, .regular ⟨.polynomial 7,[63, 21, 57, 29, 9],⟨areaIndex (0,4,8),true,(130387/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 1, 34, 5, 49, 64, 16],⟨areaIndex (1,4,9),true,(28079/250000)⟩⟩, .regular ⟨.polynomial 9,[31, 56, 23, 63, 30, 57, 8],⟨areaIndex (3,8,9),true,(54423/500000)⟩⟩,
   .regular ⟨.polynomial 10,[64, 45, 58, 50, 63, 46, 20],⟨areaIndex (3,7,8),true,(3733/31250)⟩⟩, .regular ⟨.polynomial 11,[31, 2, 23, 51, 29, 47, 16],⟨areaIndex (3,7,9),true,(113681/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(113681/1000000)⟩, ⟨areaIndex (3,7,8),true,(3733/31250)⟩, ⟨areaIndex (3,8,9),true,(54423/500000)⟩,
   ⟨areaIndex (1,4,9),true,(28079/250000)⟩, ⟨areaIndex (0,4,8),true,(130387/1000000)⟩, ⟨areaIndex (0,3,9),true,(76849/500000)⟩,
   ⟨areaIndex (2,3,8),true,(59273/500000)⟩, ⟨areaIndex (1,2,4),true,(4771/50000)⟩, ⟨areaIndex (0,4,7),true,(11041/100000)⟩,
   ⟨areaIndex (0,1,3),true,(2439/15625)⟩, ⟨areaIndex (0,3,8),false,(6629/10000)⟩, ⟨areaIndex (0,4,7),false,(49663/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[73, 48, 44, 76, 68, 55, 19],⟨areaIndex (1,3,7),true,(16629/125000)⟩⟩, .regular ⟨.polynomial 13,[45, 75, 69, 54, 73, 51, 21],⟨areaIndex (1,4,9),true,(72611/500000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 6, 36],⟨areaIndex (0,3,8),false,(625513/1000000)⟩⟩, .regular ⟨.polynomial 15,[69, 63, 4],⟨areaIndex (0,3,8),true,(19091/62500)⟩⟩,
   .regular ⟨.polynomial 16,[12, 63, 31],⟨areaIndex (0,4,9),true,(29641/100000)⟩⟩, .regular ⟨.polynomial 17,[11, 44, 39],⟨areaIndex (2,3,4),true,(152273/500000)⟩⟩,
   .regular ⟨.polynomial 18,[40, 7, 34],⟨areaIndex (3,4,7),true,(19091/62500)⟩⟩, .regular ⟨.polynomial 19,[41, 9, 33],⟨areaIndex (3,4,9),true,(147423/500000)⟩⟩,
   .regular ⟨.polynomial 20,[40, 8, 32],⟨areaIndex (3,5,9),true,(299681/1000000)⟩⟩, .support 21 ⟨areaIndex (0,8,9), areaIndex (0,1,8), areaIndex (1,8,9), (1023/1000)⟩ [67, 30] ⟨areaIndex (1,8,9),true,(111997/1000000)⟩,
   .support 22 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [3, 24] ⟨areaIndex (4,7,9),true,(19647/200000)⟩, .regular ⟨.polynomial 23,[46],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (4,7,9),true,(19647/200000)⟩, ⟨areaIndex (1,8,9),true,(111997/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(299681/1000000)⟩, ⟨areaIndex (3,4,9),true,(147423/500000)⟩, ⟨areaIndex (3,4,7),true,(19091/62500)⟩,
   ⟨areaIndex (2,3,4),true,(152273/500000)⟩, ⟨areaIndex (0,4,9),true,(29641/100000)⟩, ⟨areaIndex (0,3,8),true,(19091/62500)⟩,
   ⟨areaIndex (0,3,8),false,(625513/1000000)⟩, ⟨areaIndex (1,4,9),true,(72611/500000)⟩, ⟨areaIndex (1,3,7),true,(16629/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[6],⟨areaIndex (2,4,5),false,(347727/500000)⟩⟩, .regular ⟨.polynomial 24,[54],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[36, 62, 22, 90, 84, 68, 53],⟨areaIndex (2,7,8),true,(24531/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[37, 63, 23, 91, 73, 5, 41],⟨areaIndex (7,8,9),true,(126251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[37, 61, 76, 92, 80, 65, 45],⟨areaIndex (4,5,7),true,(3789/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[35, 10, 25, 83, 91, 67, 15],⟨areaIndex (1,7,9),true,(98721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[36, 52, 22, 14, 41, 40],⟨areaIndex (0,1,8),false,(549269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[37, 53, 23, 15, 98, 76, 26],⟨areaIndex (1,2,8),true,(9387/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[38, 54, 24, 16, 93, 14],⟨areaIndex (2,3,8),true,(136433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[39, 55, 25, 17, 92, 9, 8],⟨areaIndex (2,5,8),false,(77829/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[40, 56, 26, 18, 27, 14],⟨areaIndex (3,8,9),true,(122931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[20, 24, 83, 89, 91, 27],⟨areaIndex (0,4,7),true,(15321/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(15321/125000)⟩, ⟨areaIndex (3,8,9),true,(122931/1000000)⟩, ⟨areaIndex (2,5,8),false,(77829/125000)⟩,
   ⟨areaIndex (2,3,8),true,(136433/1000000)⟩, ⟨areaIndex (1,2,8),true,(9387/100000)⟩, ⟨areaIndex (0,1,8),false,(549269/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(98721/1000000)⟩, ⟨areaIndex (4,5,7),true,(3789/31250)⟩, ⟨areaIndex (7,8,9),true,(126251/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(24531/200000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(347727/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[41, 7, 70, 72, 74, 16, 15],⟨areaIndex (3,7,9),true,(153427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[11, 59, 64, 4, 98, 43],⟨areaIndex (0,3,8),false,(149573/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 51, 11, 63, 105, 103, 101],⟨areaIndex (0,1,7),true,(60391/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, true⟩,[42, 56, 58, 61, 40, 39],⟨areaIndex (5,8,9),false,(21387/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[42, 54, 5, 62, 96, 23],⟨areaIndex (0,4,8),true,(1659/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[43, 55, 6, 63, 28, 77, 11],⟨areaIndex (1,7,8),true,(99131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[42, 54, 19, 13, 102, 101, 99],⟨areaIndex (0,2,7),true,(121621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[43, 55, 20, 14, 38, 87, 84],⟨areaIndex (1,2,7),true,(23323/250000)⟩⟩,
   .support 25 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [100, 54] ⟨areaIndex (1,3,4),true,(47539/125000)⟩, .support 26 ⟨areaIndex (0,3,4), areaIndex (3,4,9), areaIndex (0,4,9), (20164/15625)⟩ [101, 47] ⟨areaIndex (0,4,9),true,(160391/500000)⟩,
   .regular ⟨.polynomial 0,[7, 10, 82],⟨areaIndex (0,1,4),true,(6727/20000)⟩⟩, .regular ⟨.polynomial 27,[4, 11, 75],⟨areaIndex (0,2,4),true,(337189/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(337189/1000000)⟩, ⟨areaIndex (0,1,4),true,(6727/20000)⟩, ⟨areaIndex (0,4,9),true,(160391/500000)⟩,
   ⟨areaIndex (1,3,4),true,(47539/125000)⟩, ⟨areaIndex (1,2,7),true,(23323/250000)⟩, ⟨areaIndex (0,2,7),true,(121621/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(99131/1000000)⟩, ⟨areaIndex (0,4,8),true,(1659/12500)⟩, ⟨areaIndex (5,8,9),false,(21387/31250)⟩,
   ⟨areaIndex (0,1,7),true,(60391/500000)⟩, ⟨areaIndex (0,3,8),false,(149573/250000)⟩, ⟨areaIndex (3,7,9),true,(153427/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[5, 96, 21],⟨areaIndex (0,2,8),true,(84319/250000)⟩⟩, .regular ⟨.polynomial 29,[97, 96, 21],⟨areaIndex (0,8,9),true,(312251/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[86, 84, 21],⟨areaIndex (1,4,5),true,(19203/62500)⟩⟩, .regular ⟨.polynomial 31,[18, 78, 73],⟨areaIndex (2,3,4),true,(322433/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[74, 17, 66],⟨areaIndex (3,4,9),true,(308931/1000000)⟩⟩, .regular ⟨.polynomial 33,[73, 16, 65],⟨areaIndex (3,5,9),true,(339427/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[110, 102, 108, 13, 16],⟨areaIndex (0,4,7),true,(128507/1000000)⟩⟩, .regular ⟨.polynomial 4,[122, 10, 8, 100, 66],⟨areaIndex (1,2,4),true,(52103/500000)⟩⟩,
   .regular ⟨.polynomial 5,[117, 78, 40, 4, 62],⟨areaIndex (2,3,8),true,(14287/100000)⟩⟩, .regular ⟨.polynomial 6,[118, 4, 113, 87, 31],⟨areaIndex (0,3,9),true,(48633/250000)⟩⟩,
   .regular ⟨.polynomial 34,[42, 5, 0, 80, 64],⟨areaIndex (3,8,9),true,(16559/125000)⟩⟩, .regular ⟨.polynomial 35,[104, 5, 98, 89, 35],⟨areaIndex (1,3,9),true,(97433/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(97433/1000000)⟩, ⟨areaIndex (3,8,9),true,(16559/125000)⟩, ⟨areaIndex (0,3,9),true,(48633/250000)⟩,
   ⟨areaIndex (2,3,8),true,(14287/100000)⟩, ⟨areaIndex (1,2,4),true,(52103/500000)⟩, ⟨areaIndex (0,4,7),true,(128507/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(339427/1000000)⟩, ⟨areaIndex (3,4,9),true,(308931/1000000)⟩, ⟨areaIndex (2,3,4),true,(322433/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(19203/62500)⟩, ⟨areaIndex (0,8,9),true,(312251/1000000)⟩, ⟨areaIndex (0,2,8),true,(84319/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 7,[116, 74, 14, 82, 62],⟨areaIndex (0,4,8),true,(67993/500000)⟩⟩, .regular ⟨.polynomial 36,[97, 11, 31, 0, 47, 109, 30],⟨areaIndex (4,7,9),true,(50949/500000)⟩⟩,
   .regular ⟨.polynomial 10,[116, 97, 110, 17, 46, 98, 72],⟨areaIndex (3,7,8),true,(31041/250000)⟩⟩, .regular ⟨.polynomial 12,[124, 99, 11, 24, 119, 19, 70],⟨areaIndex (1,3,7),true,(148533/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 126, 120, 105, 16, 4, 72],⟨areaIndex (1,4,9),true,(3053/20000)⟩⟩, .regular ⟨.polynomial 37,[132, 46, 110, 10, 126, 101, 76],⟨areaIndex (2,4,7),true,(98737/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[27, 11, 102],⟨areaIndex (0,1,4),true,(342289/1000000)⟩⟩, .regular ⟨.polynomial 39,[24, 12, 1],⟨areaIndex (0,2,4),true,(69773/200000)⟩⟩,
   .regular ⟨.polynomial 15,[122, 116, 5],⟨areaIndex (0,3,8),true,(77541/250000)⟩⟩, .regular ⟨.polynomial 17,[12, 96, 91],⟨areaIndex (2,3,4),true,(32887/100000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 95, 41],⟨areaIndex (2,4,5),true,(62597/200000)⟩⟩, .regular ⟨.polynomial 19,[93, 12, 85],⟨areaIndex (3,4,9),true,(39809/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(39809/125000)⟩, ⟨areaIndex (2,4,5),true,(62597/200000)⟩, ⟨areaIndex (2,3,4),true,(32887/100000)⟩,
   ⟨areaIndex (0,3,8),true,(77541/250000)⟩, ⟨areaIndex (0,2,4),true,(69773/200000)⟩, ⟨areaIndex (0,1,4),true,(342289/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(98737/1000000)⟩, ⟨areaIndex (1,4,9),true,(3053/20000)⟩, ⟨areaIndex (1,3,7),true,(148533/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(31041/250000)⟩, ⟨areaIndex (4,7,9),true,(50949/500000)⟩, ⟨areaIndex (0,4,8),true,(67993/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 21 ⟨areaIndex (0,8,9), areaIndex (0,1,8), areaIndex (1,8,9), (1023/1000)⟩ [22, 41] ⟨areaIndex (1,8,9),true,(144597/1000000)⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(67113/100000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(137403/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[85, 111, 20, 36, 26, 43, 102],⟨areaIndex (2,7,8),true,(66069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[86, 112, 21, 37, 26, 3, 90],⟨areaIndex (7,8,9),true,(139323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[46, 35, 125, 38, 129, 26, 94],⟨areaIndex (4,5,7),true,(5171/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[84, 100, 17, 9, 89, 88],⟨areaIndex (0,1,8),false,(548957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[85, 101, 18, 10, 146, 124, 23],⟨areaIndex (1,2,8),true,(48547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[86, 102, 19, 11, 141, 10],⟨areaIndex (2,3,8),true,(14701/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[87, 103, 20, 12, 23, 9],⟨areaIndex (3,8,9),true,(17209/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[44, 19, 130, 136, 138, 21],⟨areaIndex (0,4,7),true,(25803/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[45, 20, 131, 137, 145, 23, 10],⟨areaIndex (1,7,9),true,(101709/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(101709/1000000)⟩, ⟨areaIndex (0,4,7),true,(25803/200000)⟩, ⟨areaIndex (3,8,9),true,(17209/125000)⟩,
   ⟨areaIndex (2,3,8),true,(14701/100000)⟩, ⟨areaIndex (1,2,8),true,(48547/500000)⟩, ⟨areaIndex (0,1,8),false,(548957/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(5171/40000)⟩, ⟨areaIndex (7,8,9),true,(139323/1000000)⟩, ⟨areaIndex (2,7,8),true,(66069/500000)⟩,
   ⟨areaIndex (2,3,4),false,(137403/200000)⟩, ⟨areaIndex (2,4,5),false,(67113/100000)⟩, ⟨areaIndex (1,8,9),true,(144597/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[89, 6, 118, 120, 129, 14, 115],⟨areaIndex (2,3,7),true,(175657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[90, 7, 119, 121, 25, 13, 31],⟨areaIndex (3,7,9),true,(82961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[11, 108, 113, 5, 147, 92],⟨areaIndex (0,3,8),false,(117179/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[12, 109, 114, 6, 19, 143],⟨areaIndex (0,4,8),true,(14117/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[64, 108, 113, 3, 13, 91],⟨areaIndex (3,4,7),false,(143329/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[15, 11, 114, 23, 156, 22, 154],⟨areaIndex (0,1,7),true,(15943/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[93, 107, 109, 112, 66, 16],⟨areaIndex (2,5,8),false,(299127/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 107, 28, 113, 146, 143, 140],⟨areaIndex (0,5,8),true,(123171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[94, 106, 10, 114, 28, 128, 8],⟨areaIndex (1,7,8),true,(12701/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[93, 105, 31, 15, 37, 137, 134],⟨areaIndex (1,2,7),true,(94353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[54, 17, 106, 107, 153, 45, 151],⟨areaIndex (0,2,7),true,(63097/500000)⟩⟩, .regular ⟨.polynomial 0,[5, 12, 131],⟨areaIndex (0,1,4),true,(349559/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(349559/1000000)⟩, ⟨areaIndex (0,2,7),true,(63097/500000)⟩, ⟨areaIndex (1,2,7),true,(94353/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(12701/125000)⟩, ⟨areaIndex (0,5,8),true,(123171/1000000)⟩, ⟨areaIndex (2,5,8),false,(299127/500000)⟩,
   ⟨areaIndex (0,1,7),true,(15943/125000)⟩, ⟨areaIndex (3,4,7),false,(143329/250000)⟩, ⟨areaIndex (0,4,8),true,(14117/100000)⟩,
   ⟨areaIndex (0,3,8),false,(117179/200000)⟩, ⟨areaIndex (3,7,9),true,(82961/500000)⟩, ⟨areaIndex (2,3,7),true,(175657/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[1, 13, 30],⟨areaIndex (0,2,4),true,(176973/500000)⟩⟩, .regular ⟨.polynomial 28,[2, 145, 21],⟨areaIndex (0,2,8),true,(87833/250000)⟩⟩,
   .regular ⟨.polynomial 29,[146, 145, 21],⟨areaIndex (0,8,9),true,(325323/1000000)⟩⟩, .regular ⟨.polynomial 30,[135, 133, 21],⟨areaIndex (1,4,5),true,(12611/40000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 127, 122],⟨areaIndex (2,3,4),true,(33301/100000)⟩⟩, .regular ⟨.polynomial 32,[123, 19, 115],⟨areaIndex (3,4,9),true,(40459/125000)⟩⟩,
   .regular ⟨.polynomial 33,[122, 16, 114],⟨areaIndex (3,5,9),true,(175961/500000)⟩⟩, .regular ⟨.polynomial 3,[159, 151, 157, 15, 16],⟨areaIndex (0,4,7),true,(132567/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[171, 59, 8, 149, 115],⟨areaIndex (1,2,4),true,(53063/500000)⟩⟩, .regular ⟨.polynomial 5,[166, 127, 36, 4, 111],⟨areaIndex (2,3,8),true,(74261/500000)⟩⟩,
   .regular ⟨.polynomial 6,[167, 4, 162, 136, 31],⟨areaIndex (0,3,9),true,(104707/500000)⟩⟩, .regular ⟨.polynomial 34,[38, 5, 0, 129, 113],⟨areaIndex (3,8,9),true,(70601/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(70601/500000)⟩, ⟨areaIndex (0,3,9),true,(104707/500000)⟩, ⟨areaIndex (2,3,8),true,(74261/500000)⟩,
   ⟨areaIndex (1,2,4),true,(53063/500000)⟩, ⟨areaIndex (0,4,7),true,(132567/1000000)⟩, ⟨areaIndex (3,5,9),true,(175961/500000)⟩,
   ⟨areaIndex (3,4,9),true,(40459/125000)⟩, ⟨areaIndex (2,3,4),true,(33301/100000)⟩, ⟨areaIndex (1,4,5),true,(12611/40000)⟩,
   ⟨areaIndex (0,8,9),true,(325323/1000000)⟩, ⟨areaIndex (0,2,8),true,(87833/250000)⟩, ⟨areaIndex (0,2,4),true,(176973/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[153, 5, 147, 138, 84],⟨areaIndex (1,3,9),true,(19809/200000)⟩⟩, .regular ⟨.polynomial 41,[12, 131, 165, 136, 34],⟨areaIndex (0,4,8),true,(70929/500000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 158, 146, 12, 16, 0, 31],⟨areaIndex (2,4,7),true,(101881/1000000)⟩⟩, .regular ⟨.polynomial 36,[147, 12, 27, 1, 46, 159, 32],⟨areaIndex (4,7,9),true,(107257/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[166, 147, 160, 67, 43, 148, 122],⟨areaIndex (3,7,8),true,(62457/500000)⟩⟩, .regular ⟨.polynomial 12,[174, 149, 12, 23, 169, 19, 120],⟨areaIndex (1,3,7),true,(76771/500000)⟩⟩,
   .regular ⟨.polynomial 13,[13, 176, 170, 155, 17, 5, 122],⟨areaIndex (1,4,9),true,(156469/1000000)⟩⟩, .regular ⟨.polynomial 43,[174, 38, 23, 139, 17, 127, 24],⟨areaIndex (0,7,9),true,(4771/50000)⟩⟩,
   .regular ⟨.polynomial 38,[26, 12, 152],⟨areaIndex (0,1,4),true,(353111/1000000)⟩⟩, .regular ⟨.polynomial 39,[22, 13, 6],⟨areaIndex (0,2,4),true,(180321/500000)⟩⟩,
   .regular ⟨.polynomial 15,[172, 166, 5],⟨areaIndex (0,3,8),true,(155457/500000)⟩⟩, .regular ⟨.polynomial 44,[167, 3, 42],⟨areaIndex (0,8,9),true,(327743/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(327743/1000000)⟩, ⟨areaIndex (0,3,8),true,(155457/500000)⟩, ⟨areaIndex (0,2,4),true,(180321/500000)⟩,
   ⟨areaIndex (0,1,4),true,(353111/1000000)⟩, ⟨areaIndex (0,7,9),true,(4771/50000)⟩, ⟨areaIndex (1,4,9),true,(156469/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(76771/500000)⟩, ⟨areaIndex (3,7,8),true,(62457/500000)⟩, ⟨areaIndex (4,7,9),true,(107257/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(101881/1000000)⟩, ⟨areaIndex (0,4,8),true,(70929/500000)⟩, ⟨areaIndex (1,3,9),true,(19809/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 17,[14, 147, 142],⟨areaIndex (2,3,4),true,(167261/500000)⟩⟩, .regular ⟨.polynomial 40,[10, 146, 43],⟨areaIndex (2,4,5),true,(81039/250000)⟩⟩,
   .regular ⟨.polynomial 18,[144, 9, 138],⟨areaIndex (3,4,7),true,(155457/500000)⟩⟩, .regular ⟨.polynomial 19,[145, 15, 137],⟨areaIndex (3,4,9),true,(163601/500000)⟩⟩,
   .support 21 ⟨areaIndex (0,8,9), areaIndex (0,1,8), areaIndex (1,8,9), (1023/1000)⟩ [4, 45] ⟨areaIndex (1,8,9),true,(151871/1000000)⟩, .support 45 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [2, 50] ⟨areaIndex (2,4,7),true,(102113/1000000)⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (2,4,5),false,(332739/500000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (2,3,4),false,(168961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[138, 164, 24, 38, 30, 48, 155],⟨areaIndex (2,7,8),true,(67559/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[139, 165, 25, 39, 9, 4, 143],⟨areaIndex (7,8,9),true,(71903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[51, 37, 178, 40, 182, 30, 147],⟨areaIndex (4,5,7),true,(4083/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[137, 153, 21, 12, 142, 141],⟨areaIndex (0,1,8),false,(548907/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(548907/1000000)⟩, ⟨areaIndex (4,5,7),true,(4083/31250)⟩, ⟨areaIndex (7,8,9),true,(71903/500000)⟩,
   ⟨areaIndex (2,7,8),true,(67559/500000)⟩, ⟨areaIndex (2,3,4),false,(168961/250000)⟩, ⟨areaIndex (2,4,5),false,(332739/500000)⟩,
   ⟨areaIndex (2,4,7),true,(102113/1000000)⟩, ⟨areaIndex (1,8,9),true,(151871/1000000)⟩, ⟨areaIndex (3,4,9),true,(163601/500000)⟩,
   ⟨areaIndex (3,4,7),true,(155457/500000)⟩, ⟨areaIndex (2,4,5),true,(81039/250000)⟩, ⟨areaIndex (2,3,4),true,(167261/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[138, 154, 22, 13, 199, 177, 27],⟨areaIndex (1,2,8),true,(97807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[139, 155, 23, 14, 194, 12],⟨areaIndex (2,3,8),true,(14937/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[140, 156, 24, 15, 27, 10],⟨areaIndex (3,8,9),true,(142781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[48, 22, 183, 189, 191, 25],⟨areaIndex (0,4,7),true,(132677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[49, 23, 184, 190, 198, 27, 11],⟨areaIndex (1,7,9),true,(12913/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[142, 6, 171, 173, 182, 16, 168],⟨areaIndex (2,3,7),true,(176493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[143, 7, 172, 174, 29, 14, 35],⟨areaIndex (3,7,9),true,(170197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[11, 161, 166, 5, 200, 145],⟨areaIndex (0,3,8),false,(145387/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[12, 162, 167, 6, 22, 196],⟨areaIndex (0,4,8),true,(36281/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[117, 161, 166, 3, 13, 144],⟨areaIndex (3,4,7),false,(566201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[15, 11, 167, 16, 209, 25, 207],⟨areaIndex (0,1,7),true,(2587/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[146, 160, 162, 165, 119, 16],⟨areaIndex (2,5,8),false,(298677/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(298677/500000)⟩, ⟨areaIndex (0,1,7),true,(2587/20000)⟩, ⟨areaIndex (3,4,7),false,(566201/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(36281/250000)⟩, ⟨areaIndex (0,3,8),false,(145387/250000)⟩, ⟨areaIndex (3,7,9),true,(170197/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(176493/1000000)⟩, ⟨areaIndex (1,7,9),true,(12913/125000)⟩, ⟨areaIndex (0,4,7),true,(132677/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(142781/1000000)⟩, ⟨areaIndex (2,3,8),true,(14937/100000)⟩, ⟨areaIndex (1,2,8),true,(97807/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 160, 31, 166, 199, 196, 193],⟨areaIndex (0,5,8),true,(2471/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[147, 159, 10, 167, 31, 181, 8],⟨areaIndex (1,7,8),true,(102493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[146, 158, 34, 15, 41, 190, 187],⟨areaIndex (1,2,7),true,(11823/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[107, 17, 159, 160, 206, 49, 204],⟨areaIndex (0,2,7),true,(16013/125000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 12, 184],⟨areaIndex (0,1,4),true,(355027/1000000)⟩⟩, .regular ⟨.polynomial 27,[1, 13, 23],⟨areaIndex (0,2,4),true,(181447/500000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 198, 21],⟨areaIndex (0,2,8),true,(178111/500000)⟩⟩, .regular ⟨.polynomial 29,[199, 35, 21],⟨areaIndex (0,8,9),true,(166113/500000)⟩⟩,
   .regular ⟨.polynomial 30,[188, 186, 21],⟨areaIndex (1,4,5),true,(19791/62500)⟩⟩, .regular ⟨.polynomial 31,[19, 180, 175],⟨areaIndex (2,3,4),true,(33537/100000)⟩⟩,
   .regular ⟨.polynomial 32,[176, 19, 168],⟨areaIndex (3,4,9),true,(328781/1000000)⟩⟩, .regular ⟨.polynomial 33,[175, 16, 167],⟨areaIndex (3,5,9),true,(356197/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(356197/1000000)⟩, ⟨areaIndex (3,4,9),true,(328781/1000000)⟩, ⟨areaIndex (2,3,4),true,(33537/100000)⟩,
   ⟨areaIndex (1,4,5),true,(19791/62500)⟩, ⟨areaIndex (0,8,9),true,(166113/500000)⟩, ⟨areaIndex (0,2,8),true,(178111/500000)⟩,
   ⟨areaIndex (0,2,4),true,(181447/500000)⟩, ⟨areaIndex (0,1,4),true,(355027/1000000)⟩, ⟨areaIndex (0,2,7),true,(16013/125000)⟩,
   ⟨areaIndex (1,2,7),true,(11823/125000)⟩, ⟨areaIndex (1,7,8),true,(102493/1000000)⟩, ⟨areaIndex (0,5,8),true,(2471/20000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 3,[212, 204, 210, 15, 16],⟨areaIndex (0,4,7),true,(134191/1000000)⟩⟩, .regular ⟨.polynomial 4,[224, 112, 8, 202, 168],⟨areaIndex (1,2,4),true,(53461/500000)⟩⟩,
   .regular ⟨.polynomial 5,[219, 180, 39, 4, 164],⟨areaIndex (2,3,8),true,(149681/1000000)⟩⟩, .regular ⟨.polynomial 6,[220, 4, 215, 189, 31],⟨areaIndex (0,3,9),true,(26841/125000)⟩⟩,
   .regular ⟨.polynomial 34,[41, 5, 0, 182, 166],⟨areaIndex (3,8,9),true,(143941/1000000)⟩⟩, .regular ⟨.polynomial 35,[206, 5, 200, 191, 137],⟨areaIndex (1,3,9),true,(24899/250000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 184, 218, 189, 34],⟨areaIndex (0,4,8),true,(72717/500000)⟩⟩, .regular ⟨.polynomial 42,[5, 211, 199, 12, 16, 0, 31],⟨areaIndex (2,4,7),true,(103529/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[200, 12, 27, 1, 49, 212, 32],⟨areaIndex (4,7,9),true,(110169/1000000)⟩⟩, .regular ⟨.polynomial 10,[219, 200, 213, 120, 46, 201, 175],⟨areaIndex (3,7,8),true,(62517/500000)⟩⟩,
   .regular ⟨.polynomial 12,[227, 202, 12, 23, 222, 19, 173],⟨areaIndex (1,3,7),true,(30959/200000)⟩⟩, .regular ⟨.polynomial 13,[13, 229, 223, 208, 17, 5, 175],⟨areaIndex (1,4,9),true,(158033/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(158033/1000000)⟩, ⟨areaIndex (1,3,7),true,(30959/200000)⟩, ⟨areaIndex (3,7,8),true,(62517/500000)⟩,
   ⟨areaIndex (4,7,9),true,(110169/1000000)⟩, ⟨areaIndex (2,4,7),true,(103529/1000000)⟩, ⟨areaIndex (0,4,8),true,(72717/500000)⟩,
   ⟨areaIndex (1,3,9),true,(24899/250000)⟩, ⟨areaIndex (3,8,9),true,(143941/1000000)⟩, ⟨areaIndex (0,3,9),true,(26841/125000)⟩,
   ⟨areaIndex (2,3,8),true,(149681/1000000)⟩, ⟨areaIndex (1,2,4),true,(53461/500000)⟩, ⟨areaIndex (0,4,7),true,(134191/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 43,[227, 38, 23, 192, 17, 180, 24],⟨areaIndex (0,7,9),true,(48541/500000)⟩⟩, .regular ⟨.polynomial 38,[26, 12, 205],⟨areaIndex (0,1,4),true,(356541/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[22, 13, 6],⟨areaIndex (0,2,4),true,(5716/15625)⟩⟩, .regular ⟨.polynomial 15,[225, 219, 5],⟨areaIndex (0,3,8),true,(155517/500000)⟩⟩,
   .regular ⟨.polynomial 44,[220, 3, 42],⟨areaIndex (0,8,9),true,(5217/15625)⟩⟩, .regular ⟨.polynomial 17,[14, 200, 195],⟨areaIndex (2,3,4),true,(335681/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 199, 43],⟨areaIndex (2,4,5),true,(65437/200000)⟩⟩, .regular ⟨.polynomial 18,[197, 9, 191],⟨areaIndex (3,4,7),true,(155517/500000)⟩⟩,
   .regular ⟨.polynomial 19,[198, 15, 190],⟨areaIndex (3,4,9),true,(329941/1000000)⟩⟩, .support 21 ⟨areaIndex (0,8,9), areaIndex (0,1,8), areaIndex (1,8,9), (1023/1000)⟩ [4, 45] ⟨areaIndex (1,8,9),true,(30947/200000)⟩,
   .support 45 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [2, 50] ⟨areaIndex (2,4,7),true,(105549/1000000)⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (2,4,5),false,(664319/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(664319/1000000)⟩, ⟨areaIndex (2,4,7),true,(105549/1000000)⟩, ⟨areaIndex (1,8,9),true,(30947/200000)⟩,
   ⟨areaIndex (3,4,9),true,(329941/1000000)⟩, ⟨areaIndex (3,4,7),true,(155517/500000)⟩, ⟨areaIndex (2,4,5),true,(65437/200000)⟩,
   ⟨areaIndex (2,3,4),true,(335681/1000000)⟩, ⟨areaIndex (0,8,9),true,(5217/15625)⟩, ⟨areaIndex (0,3,8),true,(155517/500000)⟩,
   ⟨areaIndex (0,2,4),true,(5716/15625)⟩, ⟨areaIndex (0,1,4),true,(356541/1000000)⟩, ⟨areaIndex (0,7,9),true,(48541/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 24,[5],⟨areaIndex (2,3,4),false,(134563/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[191, 217, 24, 38, 30, 48, 208],⟨areaIndex (2,7,8),true,(136073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[192, 218, 25, 39, 9, 4, 196],⟨areaIndex (7,8,9),true,(18201/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[51, 37, 231, 40, 235, 30, 200],⟨areaIndex (4,5,7),true,(130893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[190, 206, 21, 12, 195, 194],⟨areaIndex (0,1,8),false,(548899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[191, 207, 22, 13, 252, 230, 27],⟨areaIndex (1,2,8),true,(981/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[192, 208, 23, 14, 247, 12],⟨areaIndex (2,3,8),true,(74921/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[193, 209, 24, 15, 27, 10],⟨areaIndex (3,8,9),true,(144413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[48, 22, 236, 242, 244, 25],⟨areaIndex (0,4,7),true,(839/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[49, 23, 237, 243, 251, 27, 11],⟨areaIndex (1,7,9),true,(103927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[195, 6, 224, 226, 235, 16, 221],⟨areaIndex (2,3,7),true,(22083/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[196, 7, 225, 227, 29, 14, 35],⟨areaIndex (3,7,9),true,(85811/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(85811/500000)⟩, ⟨areaIndex (2,3,7),true,(22083/125000)⟩, ⟨areaIndex (1,7,9),true,(103927/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(839/6250)⟩, ⟨areaIndex (3,8,9),true,(144413/1000000)⟩, ⟨areaIndex (2,3,8),true,(74921/500000)⟩,
   ⟨areaIndex (1,2,8),true,(981/10000)⟩, ⟨areaIndex (0,1,8),false,(548899/1000000)⟩, ⟨areaIndex (4,5,7),true,(130893/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(18201/125000)⟩, ⟨areaIndex (2,7,8),true,(136073/1000000)⟩, ⟨areaIndex (2,3,4),false,(134563/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[11, 214, 219, 5, 253, 198],⟨areaIndex (0,3,8),false,(72543/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[12, 215, 220, 6, 22, 249],⟨areaIndex (0,4,8),true,(73247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[170, 214, 219, 3, 13, 197],⟨areaIndex (3,4,7),false,(564283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[15, 11, 220, 16, 262, 25, 260],⟨areaIndex (0,1,7),true,(129893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[199, 213, 215, 218, 172, 16],⟨areaIndex (2,5,8),false,(59717/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 213, 31, 219, 252, 249, 246],⟨areaIndex (0,5,8),true,(61827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[200, 212, 10, 220, 31, 234, 8],⟨areaIndex (1,7,8),true,(20549/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[199, 211, 34, 15, 41, 243, 240],⟨areaIndex (1,2,7),true,(2367/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[160, 17, 212, 213, 259, 49, 257],⟨areaIndex (0,2,7),true,(2012/15625)⟩⟩, .regular ⟨.polynomial 0,[5, 12, 237],⟨areaIndex (0,1,4),true,(357133/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 13, 23],⟨areaIndex (0,2,4),true,(368557/1000000)⟩⟩, .regular ⟨.polynomial 28,[2, 251, 21],⟨areaIndex (0,2,8),true,(357841/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(357841/1000000)⟩, ⟨areaIndex (0,2,4),true,(368557/1000000)⟩, ⟨areaIndex (0,1,4),true,(357133/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(2012/15625)⟩, ⟨areaIndex (1,2,7),true,(2367/25000)⟩, ⟨areaIndex (1,7,8),true,(20549/200000)⟩,
   ⟨areaIndex (0,5,8),true,(61827/500000)⟩, ⟨areaIndex (2,5,8),false,(59717/100000)⟩, ⟨areaIndex (0,1,7),true,(129893/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(564283/1000000)⟩, ⟨areaIndex (0,4,8),true,(73247/500000)⟩, ⟨areaIndex (0,3,8),false,(72543/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 29,[252, 35, 21],⟨areaIndex (0,8,9),true,(33569/100000)⟩⟩, .regular ⟨.polynomial 30,[241, 239, 21],⟨areaIndex (1,4,5),true,(316893/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 233, 228],⟨areaIndex (2,3,4),true,(167921/500000)⟩⟩, .regular ⟨.polynomial 46,[28, 232, 23],⟨areaIndex (2,4,5),true,(164721/500000)⟩⟩,
   .regular ⟨.polynomial 32,[230, 20, 222],⟨areaIndex (3,4,9),true,(330413/1000000)⟩⟩, .regular ⟨.polynomial 33,[229, 17, 221],⟨areaIndex (3,5,9),true,(178811/500000)⟩⟩,
   .regular ⟨.polynomial 3,[266, 258, 264, 16, 17],⟨areaIndex (0,4,7),true,(4209/31250)⟩⟩, .regular ⟨.polynomial 4,[278, 166, 9, 256, 222],⟨areaIndex (1,2,4),true,(26807/250000)⟩⟩,
   .regular ⟨.polynomial 5,[273, 234, 40, 5, 218],⟨areaIndex (2,3,8),true,(149901/1000000)⟩⟩, .regular ⟨.polynomial 6,[274, 4, 269, 243, 32],⟨areaIndex (0,3,9),true,(216289/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[42, 5, 0, 236, 220],⟨areaIndex (3,8,9),true,(144757/1000000)⟩⟩, .regular ⟨.polynomial 35,[260, 5, 254, 245, 191],⟨areaIndex (1,3,9),true,(4989/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(4989/50000)⟩, ⟨areaIndex (3,8,9),true,(144757/1000000)⟩, ⟨areaIndex (0,3,9),true,(216289/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(149901/1000000)⟩, ⟨areaIndex (1,2,4),true,(26807/250000)⟩, ⟨areaIndex (0,4,7),true,(4209/31250)⟩,
   ⟨areaIndex (3,5,9),true,(178811/500000)⟩, ⟨areaIndex (3,4,9),true,(330413/1000000)⟩, ⟨areaIndex (2,4,5),true,(164721/500000)⟩,
   ⟨areaIndex (2,3,4),true,(167921/500000)⟩, ⟨areaIndex (1,4,5),true,(316893/1000000)⟩, ⟨areaIndex (0,8,9),true,(33569/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 41,[13, 238, 272, 243, 35],⟨areaIndex (0,4,8),true,(18359/125000)⟩⟩, .regular ⟨.polynomial 36,[253, 12, 27, 0, 49, 265, 32],⟨areaIndex (4,7,9),true,(111459/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[272, 253, 266, 173, 46, 254, 228],⟨areaIndex (3,7,8),true,(125053/1000000)⟩⟩, .regular ⟨.polynomial 12,[280, 255, 12, 23, 275, 19, 226],⟨areaIndex (1,3,7),true,(3879/25000)⟩⟩,
   .regular ⟨.polynomial 43,[279, 37, 22, 244, 16, 232, 23],⟨areaIndex (0,7,9),true,(97661/1000000)⟩⟩, .regular ⟨.polynomial 38,[25, 10, 257],⟨areaIndex (0,1,4),true,(357581/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 11, 43],⟨areaIndex (0,2,4),true,(73801/200000)⟩⟩, .regular ⟨.polynomial 15,[277, 271, 4],⟨areaIndex (0,3,8),true,(311053/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[272, 3, 41],⟨areaIndex (0,8,9),true,(336269/1000000)⟩⟩, .regular ⟨.polynomial 17,[12, 252, 247],⟨areaIndex (2,3,4),true,(335901/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[248, 7, 242],⟨areaIndex (3,4,7),true,(311053/1000000)⟩⟩, .regular ⟨.polynomial 19,[249, 12, 241],⟨areaIndex (3,4,9),true,(330757/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(330757/1000000)⟩, ⟨areaIndex (3,4,7),true,(311053/1000000)⟩, ⟨areaIndex (2,3,4),true,(335901/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(336269/1000000)⟩, ⟨areaIndex (0,3,8),true,(311053/1000000)⟩, ⟨areaIndex (0,2,4),true,(73801/200000)⟩,
   ⟨areaIndex (0,1,4),true,(357581/1000000)⟩, ⟨areaIndex (0,7,9),true,(97661/1000000)⟩, ⟨areaIndex (1,3,7),true,(3879/25000)⟩,
   ⟨areaIndex (3,7,8),true,(125053/1000000)⟩, ⟨areaIndex (4,7,9),true,(111459/1000000)⟩, ⟨areaIndex (0,4,8),true,(18359/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.support 21 ⟨areaIndex (0,8,9), areaIndex (0,1,8), areaIndex (1,8,9), (1023/1000)⟩ [3, 43] ⟨areaIndex (1,8,9),true,(155841/1000000)⟩, .support 45 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [2, 48] ⟨areaIndex (2,4,7),true,(106477/1000000)⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(664099/1000000)⟩⟩, .regular ⟨.polynomial 24,[23],⟨areaIndex (2,3,4),false,(335279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[242, 268, 21, 36, 28, 46, 259],⟨areaIndex (2,7,8),true,(68201/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[243, 269, 22, 37, 8, 4, 247],⟨areaIndex (7,8,9),true,(18287/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[49, 35, 282, 38, 286, 28, 251],⟨areaIndex (4,5,7),true,(65467/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[241, 257, 18, 11, 246, 245],⟨areaIndex (0,1,8),false,(274449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[242, 258, 19, 12, 303, 281, 24],⟨areaIndex (1,2,8),true,(98213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[243, 259, 20, 13, 298, 11],⟨areaIndex (2,3,8),true,(14993/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[244, 260, 21, 14, 24, 10],⟨areaIndex (3,8,9),true,(14489/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[46, 20, 287, 293, 295, 22],⟨areaIndex (0,4,7),true,(134749/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(134749/1000000)⟩, ⟨areaIndex (3,8,9),true,(14489/100000)⟩, ⟨areaIndex (2,3,8),true,(14993/100000)⟩,
   ⟨areaIndex (1,2,8),true,(98213/1000000)⟩, ⟨areaIndex (0,1,8),false,(274449/500000)⟩, ⟨areaIndex (4,5,7),true,(65467/500000)⟩,
   ⟨areaIndex (7,8,9),true,(18287/125000)⟩, ⟨areaIndex (2,7,8),true,(68201/500000)⟩, ⟨areaIndex (2,3,4),false,(335279/500000)⟩,
   ⟨areaIndex (2,4,5),false,(664099/1000000)⟩, ⟨areaIndex (2,4,7),true,(106477/1000000)⟩, ⟨areaIndex (1,8,9),true,(155841/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[47, 21, 288, 294, 302, 24, 11],⟨areaIndex (1,7,9),true,(26039/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[246, 6, 275, 277, 25, 13, 31],⟨areaIndex (3,7,9),true,(172083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 264, 269, 4, 303, 248],⟨areaIndex (0,3,8),false,(7243/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[11, 265, 270, 5, 20, 299],⟨areaIndex (0,4,8),true,(36857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 9, 269, 14, 311, 22, 309],⟨areaIndex (0,1,7),true,(130051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 10, 270, 15, 13, 248],⟨areaIndex (3,4,7),false,(112557/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[249, 263, 265, 268, 222, 15],⟨areaIndex (2,5,8),false,(119427/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 263, 28, 269, 302, 299, 296],⟨areaIndex (0,5,8),true,(15467/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[250, 262, 9, 270, 28, 284, 7],⟨areaIndex (1,7,8),true,(12853/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[249, 261, 31, 14, 37, 293, 290],⟨areaIndex (1,2,7),true,(94717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[210, 16, 262, 263, 309, 46, 307],⟨areaIndex (0,2,7),true,(32247/250000)⟩⟩, .regular ⟨.polynomial 0,[6, 11, 287],⟨areaIndex (0,1,4),true,(1789/5000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(1789/5000)⟩, ⟨areaIndex (0,2,7),true,(32247/250000)⟩, ⟨areaIndex (1,2,7),true,(94717/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(12853/125000)⟩, ⟨areaIndex (0,5,8),true,(15467/125000)⟩, ⟨areaIndex (2,5,8),false,(119427/200000)⟩,
   ⟨areaIndex (3,4,7),false,(112557/200000)⟩, ⟨areaIndex (0,1,7),true,(130051/1000000)⟩, ⟨areaIndex (0,4,8),true,(36857/250000)⟩,
   ⟨areaIndex (0,3,8),false,(7243/12500)⟩, ⟨areaIndex (3,7,9),true,(172083/1000000)⟩, ⟨areaIndex (1,7,9),true,(26039/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 27,[1, 12, 22],⟨areaIndex (0,2,4),true,(185107/500000)⟩⟩, .regular ⟨.polynomial 28,[2, 301, 20],⟨areaIndex (0,2,8),true,(35839/100000)⟩⟩,
   .regular ⟨.polynomial 30,[290, 288, 19],⟨areaIndex (1,4,5),true,(158467/500000)⟩⟩, .regular ⟨.polynomial 31,[17, 282, 277],⟨areaIndex (2,3,4),true,(33593/100000)⟩⟩,
   .regular ⟨.polynomial 46,[26, 281, 21],⟨areaIndex (2,4,5),true,(330411/1000000)⟩⟩, .regular ⟨.polynomial 32,[279, 18, 271],⟨areaIndex (3,4,9),true,(33089/100000)⟩⟩,
   .regular ⟨.polynomial 33,[278, 16, 270],⟨areaIndex (3,5,9),true,(358083/1000000)⟩⟩, .regular ⟨.polynomial 3,[315, 307, 313, 15, 16],⟨areaIndex (0,4,7),true,(135049/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[327, 215, 8, 305, 271],⟨areaIndex (1,2,4),true,(4293/40000)⟩⟩, .regular ⟨.polynomial 5,[322, 283, 37, 5, 267],⟨areaIndex (2,3,8),true,(149941/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[323, 4, 318, 292, 30],⟨areaIndex (0,3,9),true,(27149/125000)⟩⟩, .regular ⟨.polynomial 34,[39, 5, 0, 285, 269],⟨areaIndex (3,8,9),true,(72519/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(72519/500000)⟩, ⟨areaIndex (0,3,9),true,(27149/125000)⟩, ⟨areaIndex (2,3,8),true,(149941/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(4293/40000)⟩, ⟨areaIndex (0,4,7),true,(135049/1000000)⟩, ⟨areaIndex (3,5,9),true,(358083/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(33089/100000)⟩, ⟨areaIndex (2,4,5),true,(330411/1000000)⟩, ⟨areaIndex (2,3,4),true,(33593/100000)⟩,
   ⟨areaIndex (1,4,5),true,(158467/500000)⟩, ⟨areaIndex (0,2,8),true,(35839/100000)⟩, ⟨areaIndex (0,2,4),true,(185107/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 35,[309, 5, 303, 294, 240],⟨areaIndex (1,3,9),true,(99839/1000000)⟩⟩, .regular ⟨.polynomial 41,[12, 287, 321, 292, 33],⟨areaIndex (0,4,8),true,(36899/250000)⟩⟩,
   .regular ⟨.polynomial 10,[320, 301, 314, 221, 42, 302, 276],⟨areaIndex (3,7,8),true,(1954/15625)⟩⟩, .regular ⟨.polynomial 12,[328, 303, 11, 22, 323, 17, 274],⟨areaIndex (1,3,7),true,(31053/200000)⟩⟩,
   .regular ⟨.polynomial 43,[327, 34, 20, 292, 14, 280, 21],⟨areaIndex (0,7,9),true,(6117/62500)⟩⟩, .regular ⟨.polynomial 38,[24, 9, 305],⟨areaIndex (0,1,4),true,(3581/10000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 10, 40],⟨areaIndex (0,2,4),true,(185257/500000)⟩⟩, .regular ⟨.polynomial 15,[325, 319, 4],⟨areaIndex (0,3,8),true,(19441/62500)⟩⟩,
   .regular ⟨.polynomial 44,[320, 3, 38],⟨areaIndex (0,8,9),true,(21073/62500)⟩⟩, .regular ⟨.polynomial 17,[11, 300, 295],⟨areaIndex (2,3,4),true,(335941/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[296, 7, 290],⟨areaIndex (3,4,7),true,(19441/62500)⟩⟩, .regular ⟨.polynomial 19,[297, 11, 289],⟨areaIndex (3,4,9),true,(165519/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(165519/500000)⟩, ⟨areaIndex (3,4,7),true,(19441/62500)⟩, ⟨areaIndex (2,3,4),true,(335941/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(21073/62500)⟩, ⟨areaIndex (0,3,8),true,(19441/62500)⟩, ⟨areaIndex (0,2,4),true,(185257/500000)⟩,
   ⟨areaIndex (0,1,4),true,(3581/10000)⟩, ⟨areaIndex (0,7,9),true,(6117/62500)⟩, ⟨areaIndex (1,3,7),true,(31053/200000)⟩,
   ⟨areaIndex (3,7,8),true,(1954/15625)⟩, ⟨areaIndex (0,4,8),true,(36899/250000)⟩, ⟨areaIndex (1,3,9),true,(99839/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.support 21 ⟨areaIndex (0,8,9), areaIndex (0,1,8), areaIndex (1,8,9), (1023/1000)⟩ [3, 40] ⟨areaIndex (1,8,9),true,(78129/500000)⟩, .support 45 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [2, 45] ⟨areaIndex (2,4,7),true,(26791/250000)⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(664059/1000000)⟩⟩, .regular ⟨.polynomial 24,[22],⟨areaIndex (2,3,4),false,(669589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[290, 316, 20, 35, 26, 43, 307],⟨areaIndex (2,7,8),true,(136519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[291, 317, 21, 36, 8, 4, 295],⟨areaIndex (7,8,9),true,(5863/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[46, 33, 330, 37, 334, 27, 299],⟨areaIndex (4,5,7),true,(130941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[289, 305, 17, 11, 350, 328, 22],⟨areaIndex (1,2,8),true,(98249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[290, 306, 18, 12, 345, 10],⟨areaIndex (2,3,8),true,(74973/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[291, 307, 19, 13, 22, 9],⟨areaIndex (3,8,9),true,(145093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[43, 19, 334, 340, 342, 20],⟨areaIndex (0,4,7),true,(5403/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[44, 20, 335, 341, 349, 22, 10],⟨areaIndex (1,7,9),true,(417/4000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(417/4000)⟩, ⟨areaIndex (0,4,7),true,(5403/40000)⟩, ⟨areaIndex (3,8,9),true,(145093/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(74973/500000)⟩, ⟨areaIndex (1,2,8),true,(98249/1000000)⟩, ⟨areaIndex (4,5,7),true,(130941/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(5863/40000)⟩, ⟨areaIndex (2,7,8),true,(136519/1000000)⟩, ⟨areaIndex (2,3,4),false,(669589/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(664059/1000000)⟩, ⟨areaIndex (2,4,7),true,(26791/250000)⟩, ⟨areaIndex (1,8,9),true,(78129/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[8, 310, 315, 3, 349, 294],⟨areaIndex (0,3,8),false,(11581/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[9, 311, 316, 4, 18, 345],⟨areaIndex (0,4,8),true,(147851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[11, 7, 315, 12, 357, 20, 355],⟨areaIndex (0,1,7),true,(65063/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 8, 316, 13, 11, 294],⟨areaIndex (3,4,7),false,(140503/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[295, 309, 311, 314, 268, 13],⟨areaIndex (2,5,8),false,(74641/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 309, 26, 315, 348, 345, 342],⟨areaIndex (0,5,8),true,(61889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[296, 308, 8, 316, 26, 330, 6],⟨areaIndex (1,7,8),true,(102851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[255, 13, 307, 308, 354, 41, 352],⟨areaIndex (0,2,7),true,(129063/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 9, 332],⟨areaIndex (0,1,4),true,(358201/1000000)⟩⟩, .regular ⟨.polynomial 27,[1, 10, 19],⟨areaIndex (0,2,4),true,(185651/500000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 346, 17],⟨areaIndex (0,2,8),true,(179291/500000)⟩⟩, .regular ⟨.polynomial 30,[335, 333, 16],⟨areaIndex (1,4,5),true,(316941/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(316941/1000000)⟩, ⟨areaIndex (0,2,8),true,(179291/500000)⟩, ⟨areaIndex (0,2,4),true,(185651/500000)⟩,
   ⟨areaIndex (0,1,4),true,(358201/1000000)⟩, ⟨areaIndex (0,2,7),true,(129063/1000000)⟩, ⟨areaIndex (1,7,8),true,(102851/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(61889/500000)⟩, ⟨areaIndex (2,5,8),false,(74641/125000)⟩, ⟨areaIndex (3,4,7),false,(140503/250000)⟩,
   ⟨areaIndex (0,1,7),true,(65063/500000)⟩, ⟨areaIndex (0,4,8),true,(147851/1000000)⟩, ⟨areaIndex (0,3,8),false,(11581/20000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 31,[15, 327, 322],⟨areaIndex (2,3,4),true,(167973/500000)⟩⟩, .regular ⟨.polynomial 46,[23, 326, 18],⟨areaIndex (2,4,5),true,(66221/200000)⟩⟩,
   .regular ⟨.polynomial 32,[324, 16, 316],⟨areaIndex (3,4,9),true,(331093/1000000)⟩⟩, .regular ⟨.polynomial 3,[359, 351, 357, 13, 14],⟨areaIndex (0,4,7),true,(135207/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[371, 259, 7, 349, 315],⟨areaIndex (1,2,4),true,(107383/1000000)⟩⟩, .regular ⟨.polynomial 5,[366, 327, 33, 4, 311],⟨areaIndex (2,3,8),true,(37487/250000)⟩⟩,
   .regular ⟨.polynomial 6,[367, 3, 362, 336, 26],⟨areaIndex (0,3,9),true,(10879/50000)⟩⟩, .regular ⟨.polynomial 34,[35, 4, 0, 329, 313],⟨areaIndex (3,8,9),true,(36289/250000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 330, 364, 335, 28],⟨areaIndex (0,4,8),true,(147961/1000000)⟩⟩, .regular ⟨.polynomial 43,[368, 27, 15, 333, 10, 321, 16],⟨areaIndex (0,7,9),true,(97953/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[19, 6, 346],⟨areaIndex (0,1,4),true,(358333/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 7, 33],⟨areaIndex (0,2,4),true,(185717/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(185717/500000)⟩, ⟨areaIndex (0,1,4),true,(358333/1000000)⟩, ⟨areaIndex (0,7,9),true,(97953/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(147961/1000000)⟩, ⟨areaIndex (3,8,9),true,(36289/250000)⟩, ⟨areaIndex (0,3,9),true,(10879/50000)⟩,
   ⟨areaIndex (2,3,8),true,(37487/250000)⟩, ⟨areaIndex (1,2,4),true,(107383/1000000)⟩, ⟨areaIndex (0,4,7),true,(135207/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(331093/1000000)⟩, ⟨areaIndex (2,4,5),true,(66221/200000)⟩, ⟨areaIndex (2,3,4),true,(167973/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 44,[360, 2, 30],⟨areaIndex (0,8,9),true,(42191/125000)⟩⟩, .regular ⟨.polynomial 17,[7, 340, 335],⟨areaIndex (2,3,4),true,(83987/250000)⟩⟩,
   .regular ⟨.polynomial 19,[336, 6, 328],⟨areaIndex (3,4,9),true,(82789/250000)⟩⟩, .support 21 ⟨areaIndex (0,8,9), areaIndex (0,1,8), areaIndex (1,8,9), (1023/1000)⟩ [2, 79] ⟨areaIndex (1,8,9),true,(19553/125000)⟩,
   .support 45 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [41, 36] ⟨areaIndex (2,4,7),true,(107459/1000000)⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(166013/250000)⟩⟩,
   .regular ⟨.polynomial 24,[16],⟨areaIndex (2,3,4),false,(133779/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[329, 355, 15, 28, 20, 35, 346],⟨areaIndex (2,7,8),true,(1707/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[330, 356, 16, 29, 7, 4, 334],⟨areaIndex (7,8,9),true,(2292/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[85, 26, 369, 30, 373, 21, 338],⟨areaIndex (4,5,7),true,(65471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[328, 344, 13, 50, 389, 367, 17],⟨areaIndex (1,2,8),true,(9827/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[329, 345, 14, 51, 384, 9],⟨areaIndex (2,3,8),true,(149949/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(149949/1000000)⟩, ⟨areaIndex (1,2,8),true,(9827/100000)⟩, ⟨areaIndex (4,5,7),true,(65471/500000)⟩,
   ⟨areaIndex (7,8,9),true,(2292/15625)⟩, ⟨areaIndex (2,7,8),true,(1707/12500)⟩, ⟨areaIndex (2,3,4),false,(133779/200000)⟩,
   ⟨areaIndex (2,4,5),false,(166013/250000)⟩, ⟨areaIndex (2,4,7),true,(107459/1000000)⟩, ⟨areaIndex (1,8,9),true,(19553/125000)⟩,
   ⟨areaIndex (3,4,9),true,(82789/250000)⟩, ⟨areaIndex (2,3,4),true,(83987/250000)⟩, ⟨areaIndex (0,8,9),true,(42191/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[330, 346, 15, 52, 17, 9],⟨areaIndex (3,8,9),true,(145179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[36, 58, 373, 379, 381, 16],⟨areaIndex (0,4,7),true,(5409/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[7, 348, 353, 2, 387, 332],⟨areaIndex (0,3,8),false,(57877/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[8, 349, 354, 3, 15, 383],⟨areaIndex (0,4,8),true,(37033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[10, 6, 353, 11, 395, 17, 393],⟨areaIndex (0,1,7),true,(130159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 7, 354, 12, 10, 332],⟨areaIndex (3,4,7),false,(35093/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[333, 347, 349, 352, 306, 12],⟨areaIndex (2,5,8),false,(597127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 347, 64, 353, 386, 383, 380],⟨areaIndex (0,5,8),true,(123807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[292, 11, 344, 345, 391, 33, 389],⟨areaIndex (0,2,7),true,(129089/1000000)⟩⟩, .regular ⟨.polynomial 27,[0, 7, 16],⟨areaIndex (0,2,4),true,(371773/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 382, 14],⟨areaIndex (0,2,8),true,(358649/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 362, 357],⟨areaIndex (2,3,4),true,(335949/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(335949/1000000)⟩, ⟨areaIndex (0,2,8),true,(358649/1000000)⟩, ⟨areaIndex (0,2,4),true,(371773/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(129089/1000000)⟩, ⟨areaIndex (0,5,8),true,(123807/1000000)⟩, ⟨areaIndex (2,5,8),false,(597127/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(35093/62500)⟩, ⟨areaIndex (0,1,7),true,(130159/1000000)⟩, ⟨areaIndex (0,4,8),true,(37033/250000)⟩,
   ⟨areaIndex (0,3,8),false,(57877/100000)⟩, ⟨areaIndex (0,4,7),true,(5409/40000)⟩, ⟨areaIndex (3,8,9),true,(145179/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 46,[19, 361, 14],⟨areaIndex (2,4,5),true,(331401/1000000)⟩⟩, .regular ⟨.polynomial 32,[359, 12, 351],⟨areaIndex (3,4,9),true,(331179/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[394, 386, 392, 10, 11],⟨areaIndex (0,4,7),true,(67659/500000)⟩⟩, .regular ⟨.polynomial 6,[400, 1, 395, 369, 20],⟨areaIndex (0,3,9),true,(217837/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[68, 2, 0, 362, 346],⟨areaIndex (3,8,9),true,(2269/15625)⟩⟩, .regular ⟨.polynomial 41,[7, 363, 397, 368, 22],⟨areaIndex (0,4,8),true,(7409/50000)⟩⟩,
   .regular ⟨.polynomial 43,[401, 21, 10, 366, 7, 354, 11],⟨areaIndex (0,7,9),true,(48993/500000)⟩⟩, .regular ⟨.polynomial 38,[14, 4, 379],⟨areaIndex (0,1,4),true,(358477/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 5, 27],⟨areaIndex (0,2,4),true,(185933/500000)⟩⟩, .regular ⟨.polynomial 44,[393, 2, 24],⟨areaIndex (0,8,9),true,(168837/500000)⟩⟩,
   .regular ⟨.polynomial 19,[368, 5, 360],⟨areaIndex (3,4,9),true,(20701/62500)⟩⟩, .support 21 ⟨areaIndex (0,8,9), areaIndex (0,1,8), areaIndex (1,8,9), (1023/1000)⟩ [1, 111] ⟨areaIndex (1,8,9),true,(39123/250000)⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(39123/250000)⟩, ⟨areaIndex (3,4,9),true,(20701/62500)⟩, ⟨areaIndex (0,8,9),true,(168837/500000)⟩,
   ⟨areaIndex (0,2,4),true,(185933/500000)⟩, ⟨areaIndex (0,1,4),true,(358477/1000000)⟩, ⟨areaIndex (0,7,9),true,(48993/500000)⟩,
   ⟨areaIndex (0,4,8),true,(7409/50000)⟩, ⟨areaIndex (3,8,9),true,(2269/15625)⟩, ⟨areaIndex (0,3,9),true,(217837/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(67659/500000)⟩, ⟨areaIndex (3,4,9),true,(331179/1000000)⟩, ⟨areaIndex (2,4,5),true,(331401/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.support 45 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [73, 29] ⟨areaIndex (2,4,7),true,(10767/100000)⟩, .regular ⟨.polynomial 24,[13],⟨areaIndex (2,4,5),false,(664051/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[13],⟨areaIndex (2,3,4),false,(668599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[361, 387, 12, 22, 16, 28, 378],⟨areaIndex (2,7,8),true,(2134/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[362, 388, 13, 23, 6, 4, 366],⟨areaIndex (7,8,9),true,(146739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[359, 375, 11, 81, 13, 6],⟨areaIndex (3,8,9),true,(145229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[27, 87, 402, 408, 410, 12],⟨areaIndex (0,4,7),true,(67663/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[4, 377, 382, 31, 416, 361],⟨areaIndex (0,3,8),false,(578651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[5, 378, 383, 32, 11, 412],⟨areaIndex (0,4,8),true,(74129/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[7, 35, 382, 8, 424, 13, 422],⟨areaIndex (0,1,7),true,(130179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 36, 383, 9, 7, 361],⟨areaIndex (3,4,7),false,(112251/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 375, 92, 381, 414, 411, 408],⟨areaIndex (0,5,8),true,(6191/50000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(6191/50000)⟩, ⟨areaIndex (3,4,7),false,(112251/200000)⟩, ⟨areaIndex (0,1,7),true,(130179/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(74129/500000)⟩, ⟨areaIndex (0,3,8),false,(578651/1000000)⟩, ⟨areaIndex (0,4,7),true,(67663/500000)⟩,
   ⟨areaIndex (3,8,9),true,(145229/1000000)⟩, ⟨areaIndex (7,8,9),true,(146739/1000000)⟩, ⟨areaIndex (2,7,8),true,(2134/15625)⟩,
   ⟨areaIndex (2,3,4),false,(668599/1000000)⟩, ⟨areaIndex (2,4,5),false,(664051/1000000)⟩, ⟨areaIndex (2,4,7),true,(10767/100000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[320, 7, 372, 373, 419, 25, 417],⟨areaIndex (0,2,7),true,(64549/500000)⟩⟩, .regular ⟨.polynomial 27,[0, 6, 12],⟨areaIndex (0,2,4),true,(186047/500000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 410, 10],⟨areaIndex (0,2,8),true,(179337/500000)⟩⟩, .regular ⟨.polynomial 46,[14, 388, 41],⟨areaIndex (2,4,5),true,(82903/250000)⟩⟩,
   .regular ⟨.polynomial 32,[386, 10, 378],⟨areaIndex (3,4,9),true,(331229/1000000)⟩⟩, .regular ⟨.polynomial 3,[421, 413, 419, 8, 9],⟨areaIndex (0,4,7),true,(67683/500000)⟩⟩,
   .regular ⟨.polynomial 6,[427, 1, 422, 396, 15],⟨areaIndex (0,3,9),true,(6811/31250)⟩⟩, .regular ⟨.polynomial 34,[95, 2, 0, 389, 373],⟨areaIndex (3,8,9),true,(145247/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 390, 424, 395, 17],⟨areaIndex (0,4,8),true,(14829/100000)⟩⟩, .regular ⟨.polynomial 43,[428, 16, 9, 393, 6, 381, 38],⟨areaIndex (0,7,9),true,(49/500)⟩⟩,
   .regular ⟨.polynomial 38,[12, 4, 406],⟨areaIndex (0,1,4),true,(71709/200000)⟩⟩, .regular ⟨.polynomial 39,[10, 5, 22],⟨areaIndex (0,2,4),true,(186067/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(186067/500000)⟩, ⟨areaIndex (0,1,4),true,(71709/200000)⟩, ⟨areaIndex (0,7,9),true,(49/500)⟩,
   ⟨areaIndex (0,4,8),true,(14829/100000)⟩, ⟨areaIndex (3,8,9),true,(145247/1000000)⟩, ⟨areaIndex (0,3,9),true,(6811/31250)⟩,
   ⟨areaIndex (0,4,7),true,(67683/500000)⟩, ⟨areaIndex (3,4,9),true,(331229/1000000)⟩, ⟨areaIndex (2,4,5),true,(82903/250000)⟩,
   ⟨areaIndex (0,2,8),true,(179337/500000)⟩, ⟨areaIndex (0,2,4),true,(186047/500000)⟩, ⟨areaIndex (0,2,7),true,(64549/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 44,[420, 2, 19],⟨areaIndex (0,8,9),true,(337739/1000000)⟩⟩, .regular ⟨.polynomial 19,[395, 5, 387],⟨areaIndex (3,4,9),true,(331247/1000000)⟩⟩,
   .support 21 ⟨areaIndex (0,8,9), areaIndex (0,1,8), areaIndex (1,8,9), (1023/1000)⟩ [1, 138] ⟨areaIndex (1,8,9),true,(78261/500000)⟩, .support 45 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [100, 24] ⟨areaIndex (2,4,7),true,(1347/12500)⟩,
   .regular ⟨.polynomial 24,[12],⟨areaIndex (2,3,4),false,(167097/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[387, 413, 11, 19, 4, 2, 391],⟨areaIndex (7,8,9),true,(146761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[384, 400, 9, 106, 11, 4],⟨areaIndex (3,8,9),true,(145253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[23, 112, 427, 433, 435, 10],⟨areaIndex (0,4,7),true,(135371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[3, 402, 407, 56, 441, 386],⟨areaIndex (0,3,8),false,(115713/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[4, 403, 408, 57, 9, 437],⟨areaIndex (0,4,8),true,(74171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[32, 60, 407, 6, 449, 11, 447],⟨areaIndex (0,1,7),true,(130189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[343, 5, 395, 396, 442, 20, 440],⟨areaIndex (0,2,7),true,(64551/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(64551/500000)⟩, ⟨areaIndex (0,1,7),true,(130189/1000000)⟩, ⟨areaIndex (0,4,8),true,(74171/500000)⟩,
   ⟨areaIndex (0,3,8),false,(115713/200000)⟩, ⟨areaIndex (0,4,7),true,(135371/1000000)⟩, ⟨areaIndex (3,8,9),true,(145253/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(146761/1000000)⟩, ⟨areaIndex (2,3,4),false,(167097/250000)⟩, ⟨areaIndex (2,4,7),true,(1347/12500)⟩,
   ⟨areaIndex (1,8,9),true,(78261/500000)⟩, ⟨areaIndex (3,4,9),true,(331247/1000000)⟩, ⟨areaIndex (0,8,9),true,(337739/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 27,[0, 4, 8],⟨areaIndex (0,2,4),true,(372233/1000000)⟩⟩, .regular ⟨.polynomial 32,[407, 6, 399],⟨areaIndex (3,4,9),true,(331253/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[442, 434, 440, 4, 5],⟨areaIndex (0,4,7),true,(677/5000)⟩⟩, .regular ⟨.polynomial 6,[448, 1, 443, 417, 10],⟨areaIndex (0,3,9),true,(21803/100000)⟩⟩,
   .regular ⟨.polynomial 34,[116, 2, 0, 410, 394],⟨areaIndex (3,8,9),true,(9079/62500)⟩⟩, .regular ⟨.polynomial 41,[4, 411, 445, 416, 12],⟨areaIndex (0,4,8),true,(37089/250000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 3, 426],⟨areaIndex (0,1,4),true,(358589/1000000)⟩⟩, .regular ⟨.polynomial 19,[413, 2, 405],⟨areaIndex (3,4,9),true,(5176/15625)⟩⟩,
   .support 45 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [117, 15] ⟨areaIndex (2,4,7),true,(6739/62500)⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[399, 415, 3, 121, 5, 1],⟨areaIndex (3,8,9),true,(36317/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[13, 127, 442, 448, 450, 4],⟨areaIndex (0,4,7),true,(67701/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(67701/500000)⟩, ⟨areaIndex (3,8,9),true,(36317/250000)⟩, ⟨areaIndex (2,4,7),true,(6739/62500)⟩,
   ⟨areaIndex (3,4,9),true,(5176/15625)⟩, ⟨areaIndex (0,1,4),true,(358589/1000000)⟩, ⟨areaIndex (0,4,8),true,(37089/250000)⟩,
   ⟨areaIndex (3,8,9),true,(9079/62500)⟩, ⟨areaIndex (0,3,9),true,(21803/100000)⟩, ⟨areaIndex (0,4,7),true,(677/5000)⟩,
   ⟨areaIndex (3,4,9),true,(331253/1000000)⟩, ⟨areaIndex (0,2,4),true,(372233/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(358589/1000000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(19441/62500)⟩,
   ⟨areaIndex (0,3,9),true,(21803/100000)⟩, ⟨areaIndex (0,4,7),true,(67701/500000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(6739/62500)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(19441/62500)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(5176/15625)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(36317/250000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmpmmStage0
