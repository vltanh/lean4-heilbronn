module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmppmStage0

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
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (0,3,8) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(77024488781/100000000000)⟩, ⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(628737/1000000)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (0,2,4),false,(85153924157/100000000000)⟩, ⟨areaIndex (0,1,9),false,(54860300483/100000000000)⟩, ⟨areaIndex (0,1,8),false,(76542768289/125000000000)⟩,
   ⟨areaIndex (0,1,4),false,(145825957539/250000000000)⟩, ⟨areaIndex (0,1,3),false,(79949032789/125000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(415943/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(415943/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(377239459/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(15318139679/62500000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (584057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (54860300483/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (4,5,9) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (4,5,9) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,5,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,0,1,5,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨7,0,4,5,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 8 4 5 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 4 0 3 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 4 0 7 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 4 3 5 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 7 0 2 3 4

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 3 5 2 4 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 7 0 1 2 3

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 4 9 0 2 3 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 5 9 0 4 7 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 8 0 4 5 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,1,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,2,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,3,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,4,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,3,4,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,4,5,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,4,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,4,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,5,7,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (4,5,7,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (4,7,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (5,7,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((-1),[(2,4,9),(4,7,9)]), ((1023/1000),[(2,4,9)]), ((-1023/1000),[(2,7,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[(0,3,4),(0,1,4)]), ((-20164/15625),[(0,3,4)]), ((20164/15625),[(1,3,4)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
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
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms46 : SignedPoly := [((-1),[(0,4,9),(0,1,4)]), ((20164/15625),[(0,4,9)]), ((-20164/15625),[(1,4,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 9) (e := 4) (by decide +kernel)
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
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((1),[(2,4,9),(0,4,9)]), ((20164/15625),[(2,4,9)]), ((20164/15625),[(0,2,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 0)
        (c := 1) (d := 2) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation48 : Relation := .fan (0,1,4) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,1,8) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,2,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,8,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (2,3,4) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,4,9) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (3,5,9) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 0 8 1 2 4 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 0 8 2 5 7 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 4 7 0 1 2 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 5 7 0 1 4 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (3,4,7,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (4,5,8,9)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (0,2,4) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (1,4,5) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 1 4 0 5 7 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 2 4 0 5 7 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 2 4 3 5 7 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 4 9 0 1 3 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 8 9 1 2 4 5

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,1,4,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,2,4,7)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (1,3,4,8)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (1,4,8,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def terms79 : SignedPoly := [((1),[(0,3,5),(2,3,5)]), ((-1023/1000),[(0,3,5)]), ((1023/1000),[(0,2,5)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms80 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation81 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 1 4 0 5 7 8

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 2 7 0 3 4 9

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 3 8 0 1 4 9

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 3 8 0 2 4 9

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (1,4,5,7)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (1,4,7,9)

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .affine (2,3,5,7)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (2,4,5,9)

def clause92 : Clause := [(relation92.index facts true).getD []]

def terms93 : SignedPoly := [((1),[(2,3,4),(3,4,7)]), ((-1023/1000),[(2,3,4)]), ((1023/1000),[(2,3,7)])]

def clause93 : Clause := [(terms93.index facts).getD []]

theorem clause93_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause93).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms93 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 2) (c := 1) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms93,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation94 : Relation := .fan (2,3,5) 7

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .fan (2,4,5) 7

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .fan (2,5,8) 7

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 3 7 0 2 5 9

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .six 3 7 0 2 8 9

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .six 3 7 2 4 8 9

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .affine (0,2,3,4)

def clause107 : Clause := [(relation107.index facts false).getD []]

def terms108 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause108 : Clause := [(terms108.index facts).getD []]

theorem clause108_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause108).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms108 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms108,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation109 : Relation := .fan (4,7,9) 8

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .plucker ⟨4,0,2,3,7⟩

def clause113 : Clause := [(relation113.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   clause79_holds S hs,
   clause80_holds S hs,
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   clause93_holds S hs,
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   clause108_holds S hs,
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 15],⟨areaIndex (5,7,8),false,(34079/200000)⟩⟩, .regular ⟨.polynomial 1,[6, 51, 25],⟨areaIndex (0,3,8),false,(6629/10000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 52, 15],⟨areaIndex (0,8,9),false,(694189/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 39, 16],⟨areaIndex (1,8,9),false,(708341/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 22, 15],⟨areaIndex (4,7,9),false,(116849/200000)⟩⟩, .regular ⟨.polynomial 5,[5, 22, 18],⟨areaIndex (5,8,9),false,(116849/200000)⟩⟩,
   .regular ⟨.polynomial 6,[68, 55, 67, 62, 12],⟨areaIndex (0,1,9),true,(21253/200000)⟩⟩, .regular ⟨.polynomial 7,[67, 56, 0, 58, 16],⟨areaIndex (0,5,9),true,(127591/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 54, 61, 58, 6],⟨areaIndex (0,4,7),true,(11041/100000)⟩⟩, .regular ⟨.polynomial 9,[71, 48, 70, 53, 19],⟨areaIndex (1,2,4),true,(4771/50000)⟩⟩,
   .regular ⟨.polynomial 10,[61, 24, 1, 26, 14],⟨areaIndex (4,5,7),true,(116533/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 24, 60, 26, 6],⟨areaIndex (0,4,8),true,(25609/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(25609/200000)⟩, ⟨areaIndex (4,5,7),true,(116533/1000000)⟩, ⟨areaIndex (1,2,4),true,(4771/50000)⟩,
   ⟨areaIndex (0,4,7),true,(11041/100000)⟩, ⟨areaIndex (0,5,9),true,(127591/1000000)⟩, ⟨areaIndex (0,1,9),true,(21253/200000)⟩,
   ⟨areaIndex (5,8,9),false,(116849/200000)⟩, ⟨areaIndex (4,7,9),false,(116849/200000)⟩, ⟨areaIndex (1,8,9),false,(708341/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(694189/1000000)⟩, ⟨areaIndex (0,3,8),false,(6629/10000)⟩, ⟨areaIndex (5,7,8),false,(34079/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[1, 25, 28, 27, 7],⟨areaIndex (4,5,8),true,(6451/50000)⟩⟩, .regular ⟨.polynomial 13,[0, 24, 29, 25, 7],⟨areaIndex (4,5,7),true,(2047/15625)⟩⟩,
   .regular ⟨.polynomial 14,[62, 47, 60, 48, 13],⟨areaIndex (0,1,7),true,(101517/1000000)⟩⟩, .regular ⟨.polynomial 15,[63, 41, 61, 42, 14],⟨areaIndex (0,2,7),true,(101517/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[64, 31, 62, 2, 15],⟨areaIndex (0,4,7),true,(122261/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 45, 66, 57, 19],⟨areaIndex (0,2,9),true,(105317/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 29, 10, 32, 18],⟨areaIndex (0,7,9),true,(13001/100000)⟩⟩, .regular ⟨.polynomial 19,[30, 7, 33, 66, 35, 65, 16],⟨areaIndex (4,5,7),true,(73753/500000)⟩⟩,
   .regular ⟨.polynomial 20,[73, 56, 66, 59, 72, 57, 29],⟨areaIndex (3,7,8),true,(3733/31250)⟩⟩, .regular ⟨.polynomial 21,[67, 56, 66, 58, 2, 57, 30],⟨areaIndex (7,8,9),true,(109693/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[44, 57, 33, 61, 42, 59, 25],⟨areaIndex (3,7,9),true,(4323/31250)⟩⟩, .regular ⟨.polynomial 23,[82, 60, 55, 8, 78, 65, 29],⟨areaIndex (1,3,7),true,(135823/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(135823/1000000)⟩, ⟨areaIndex (3,7,9),true,(4323/31250)⟩, ⟨areaIndex (7,8,9),true,(109693/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(3733/31250)⟩, ⟨areaIndex (4,5,7),true,(73753/500000)⟩, ⟨areaIndex (0,7,9),true,(13001/100000)⟩,
   ⟨areaIndex (0,2,9),true,(105317/1000000)⟩, ⟨areaIndex (0,4,7),true,(122261/1000000)⟩, ⟨areaIndex (0,2,7),true,(101517/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(101517/1000000)⟩, ⟨areaIndex (4,5,7),true,(2047/15625)⟩, ⟨areaIndex (4,5,8),true,(6451/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[53, 44, 37, 55, 52, 45, 25],⟨areaIndex (2,8,9),true,(155081/1000000)⟩⟩, .regular ⟨.polynomial 25,[87, 50, 69, 8, 84, 62, 35],⟨areaIndex (2,4,7),true,(46991/500000)⟩⟩,
   .regular ⟨.polynomial 26,[85, 39, 78, 54, 83, 49, 30],⟨areaIndex (2,3,8),true,(143811/1000000)⟩⟩, .regular ⟨.polynomial 27,[42, 19, 73, 43, 15, 38, 21],⟨areaIndex (0,4,7),true,(75581/500000)⟩⟩,
   .regular ⟨.polynomial 28,[79, 6, 44, 74, 20, 43, 32],⟨areaIndex (5,7,8),true,(49199/500000)⟩⟩, .regular ⟨.polynomial 29,[14, 75, 62],⟨areaIndex (0,1,8),true,(287517/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 76, 56],⟨areaIndex (0,2,8),true,(287517/1000000)⟩⟩, .regular ⟨.polynomial 31,[84, 77, 10],⟨areaIndex (0,3,8),true,(19091/62500)⟩⟩,
   .regular ⟨.polynomial 32,[20, 36, 45],⟨areaIndex (0,8,9),false,(82393/125000)⟩⟩, .regular ⟨.polynomial 33,[79, 14, 11],⟨areaIndex (0,8,9),true,(332703/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 63, 58],⟨areaIndex (2,3,4),true,(329811/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 62, 15],⟨areaIndex (2,4,5),true,(41811/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(41811/125000)⟩, ⟨areaIndex (2,3,4),true,(329811/1000000)⟩, ⟨areaIndex (0,8,9),true,(332703/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(82393/125000)⟩, ⟨areaIndex (0,3,8),true,(19091/62500)⟩, ⟨areaIndex (0,2,8),true,(287517/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(287517/1000000)⟩, ⟨areaIndex (5,7,8),true,(49199/500000)⟩, ⟨areaIndex (0,4,7),true,(75581/500000)⟩,
   ⟨areaIndex (2,3,8),true,(143811/1000000)⟩, ⟨areaIndex (2,4,7),true,(46991/500000)⟩, ⟨areaIndex (2,8,9),true,(155081/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[65, 11, 49],⟨areaIndex (2,4,9),true,(341081/1000000)⟩⟩, .regular ⟨.polynomial 37,[61, 58, 24],⟨areaIndex (3,4,5),true,(15751/50000)⟩⟩,
   .regular ⟨.polynomial 38,[60, 15, 49],⟨areaIndex (3,5,9),true,(20271/62500)⟩⟩, .regular ⟨.polynomial 39,[19, 39, 50],⟨areaIndex (4,7,9),false,(529739/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[55, 53, 18],⟨areaIndex (4,7,9),true,(295693/1000000)⟩⟩, .regular ⟨.polynomial 41,[12, 52, 19],⟨areaIndex (5,8,9),true,(301091/1000000)⟩⟩,
   .support 42 ⟨areaIndex (2,4,9), areaIndex (4,7,9), areaIndex (2,7,9), (1023/1000)⟩ [5, 2] ⟨areaIndex (2,7,9),true,(164459/1000000)⟩, .regular ⟨.polynomial 43,[5],⟨areaIndex (2,3,5),false,(34249/50000)⟩⟩,
   .regular ⟨.polynomial 44,[9],⟨areaIndex (2,4,5),false,(670189/1000000)⟩⟩, .regular ⟨.polynomial 44,[9],⟨areaIndex (2,3,4),false,(83189/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[55, 83, 18, 31, 15, 87, 75],⟨areaIndex (2,7,8),true,(124013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,9, true⟩,[55, 80, 93, 32, 54, 43],⟨areaIndex (1,7,9),false,(576501/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,9),false,(576501/1000000)⟩, ⟨areaIndex (2,7,8),true,(124013/1000000)⟩, ⟨areaIndex (2,3,4),false,(83189/125000)⟩,
   ⟨areaIndex (2,4,5),false,(670189/1000000)⟩, ⟨areaIndex (2,3,5),false,(34249/50000)⟩, ⟨areaIndex (2,7,9),true,(164459/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(301091/1000000)⟩, ⟨areaIndex (4,7,9),true,(295693/1000000)⟩, ⟨areaIndex (4,7,9),false,(529739/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(20271/62500)⟩, ⟨areaIndex (3,4,5),true,(15751/50000)⟩, ⟨areaIndex (2,4,9),true,(341081/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[53, 72, 36, 16, 107, 13],⟨areaIndex (2,3,8),true,(36381/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[54, 73, 37, 17, 31, 79, 12],⟨areaIndex (2,8,9),true,(36723/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[54, 9, 31, 22, 112, 40, 90],⟨areaIndex (1,2,7),true,(93357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[55, 64, 17, 39, 60, 58],⟨areaIndex (0,1,8),false,(4133/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[19, 30, 33, 98, 103, 39, 68],⟨areaIndex (4,5,7),true,(1849/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[56, 0, 87, 90, 97, 18, 84],⟨areaIndex (2,3,7),true,(43949/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 78, 83, 5, 3, 30, 91],⟨areaIndex (1,7,8),true,(49517/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[9, 79, 84, 6, 11, 10],⟨areaIndex (2,5,8),false,(293013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[12, 78, 83, 2, 10, 57],⟨areaIndex (3,4,7),false,(554251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[1, 28, 10, 84, 87, 18, 76],⟨areaIndex (3,7,9),true,(70977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 73, 37, 82, 112, 109, 106],⟨areaIndex (0,5,8),true,(124209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[59, 70, 18, 6, 108, 51],⟨areaIndex (0,7,9),true,(5311/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(5311/40000)⟩, ⟨areaIndex (0,5,8),true,(124209/1000000)⟩, ⟨areaIndex (3,7,9),true,(70977/500000)⟩,
   ⟨areaIndex (3,4,7),false,(554251/1000000)⟩, ⟨areaIndex (2,5,8),false,(293013/500000)⟩, ⟨areaIndex (1,7,8),true,(49517/500000)⟩,
   ⟨areaIndex (2,3,7),true,(43949/250000)⟩, ⟨areaIndex (4,5,7),true,(1849/10000)⟩, ⟨areaIndex (0,1,8),false,(4133/8000)⟩,
   ⟨areaIndex (1,2,7),true,(93357/1000000)⟩, ⟨areaIndex (2,8,9),true,(36723/200000)⟩, ⟨areaIndex (2,3,8),true,(36381/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[60, 71, 19, 7, 15, 23],⟨areaIndex (2,4,7),false,(346511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[61, 72, 20, 8, 61],⟨areaIndex (4,7,9),false,(98469/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,5,9, true⟩,[62, 73, 21, 9, 62],⟨areaIndex (5,7,9),false,(72413/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[63, 21, 76, 50, 53, 106, 103],⟨areaIndex (1,2,8),true,(18789/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[2, 42, 77, 79, 36, 113],⟨areaIndex (0,4,8),true,(39911/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,9, true⟩,[3, 43, 78, 80, 67, 17],⟨areaIndex (1,8,9),false,(66537/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[4, 44, 79, 81, 13, 82],⟨areaIndex (4,5,8),true,(166017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,5,9, true⟩,[5, 45, 80, 82, 67, 4],⟨areaIndex (5,8,9),false,(133493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,1, false⟩,[0, 46, 79, 39, 128, 38, 61],⟨areaIndex (0,1,7),true,(64661/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[1, 47, 80, 40, 127, 38, 51],⟨areaIndex (0,2,7),true,(32287/250000)⟩⟩,
   .support 45 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [125, 79] ⟨areaIndex (1,3,4),true,(47539/125000)⟩, .support 46 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [120, 80] ⟨areaIndex (1,4,9),true,(47539/125000)⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(47539/125000)⟩, ⟨areaIndex (1,3,4),true,(47539/125000)⟩, ⟨areaIndex (0,2,7),true,(32287/250000)⟩,
   ⟨areaIndex (0,1,7),true,(64661/500000)⟩, ⟨areaIndex (5,8,9),false,(133493/250000)⟩, ⟨areaIndex (4,5,8),true,(166017/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(66537/100000)⟩, ⟨areaIndex (0,4,8),true,(39911/250000)⟩, ⟨areaIndex (1,2,8),true,(18789/200000)⟩,
   ⟨areaIndex (5,7,9),false,(72413/250000)⟩, ⟨areaIndex (4,7,9),false,(98469/200000)⟩, ⟨areaIndex (2,4,7),false,(346511/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 47 ⟨areaIndex (2,4,9), areaIndex (0,4,9), areaIndex (0,2,9), (20164/15625)⟩ [35, 76] ⟨areaIndex (0,2,9),true,(21689/200000)⟩, .regular ⟨.polynomial 0,[88, 44],⟨areaIndex (4,5,9),true,(87281/125000)⟩⟩,
   .regular ⟨.polynomial 48,[5, 46, 111],⟨areaIndex (0,1,4),true,(93371/250000)⟩⟩, .regular ⟨.polynomial 49,[6, 121, 20],⟨areaIndex (0,1,8),true,(80339/250000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 122, 29],⟨areaIndex (0,2,8),true,(346161/1000000)⟩⟩, .regular ⟨.polynomial 2,[81, 12, 90],⟨areaIndex (0,8,9),false,(125509/200000)⟩⟩,
   .regular ⟨.polynomial 51,[124, 18, 56],⟨areaIndex (0,8,9),true,(83867/250000)⟩⟩, .regular ⟨.polynomial 52,[30, 108, 103],⟨areaIndex (2,3,4),true,(82881/250000)⟩⟩,
   .regular ⟨.polynomial 53,[109, 30, 93],⟨areaIndex (2,4,9),true,(73923/200000)⟩⟩, .regular ⟨.polynomial 54,[103, 23, 92],⟨areaIndex (3,5,9),true,(163977/500000)⟩⟩,
   .regular ⟨.polynomial 5,[82, 15, 95],⟨areaIndex (5,8,9),false,(127807/250000)⟩⟩, .regular ⟨.polynomial 6,[145, 132, 8, 10, 89],⟨areaIndex (0,1,9),true,(61679/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(61679/500000)⟩, ⟨areaIndex (5,8,9),false,(127807/250000)⟩, ⟨areaIndex (3,5,9),true,(163977/500000)⟩,
   ⟨areaIndex (2,4,9),true,(73923/200000)⟩, ⟨areaIndex (2,3,4),true,(82881/250000)⟩, ⟨areaIndex (0,8,9),true,(83867/250000)⟩,
   ⟨areaIndex (0,8,9),false,(125509/200000)⟩, ⟨areaIndex (0,2,8),true,(346161/1000000)⟩, ⟨areaIndex (0,1,8),true,(80339/250000)⟩,
   ⟨areaIndex (0,1,4),true,(93371/250000)⟩, ⟨areaIndex (4,5,9),true,(87281/125000)⟩, ⟨areaIndex (0,2,9),true,(21689/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 7,[144, 133, 0, 135, 93],⟨areaIndex (0,5,9),true,(32579/250000)⟩⟩, .regular ⟨.polynomial 55,[147, 13, 10, 125, 92],⟨areaIndex (1,2,4),true,(15973/125000)⟩⟩,
   .regular ⟨.polynomial 56,[130, 4, 124, 116, 42],⟨areaIndex (1,3,9),true,(100999/1000000)⟩⟩, .regular ⟨.polynomial 57,[91, 42, 138, 6, 13],⟨areaIndex (0,2,4),false,(79559/100000)⟩⟩,
   .regular ⟨.polynomial 12,[35, 101, 14, 103, 26],⟨areaIndex (4,5,8),true,(166819/1000000)⟩⟩, .regular ⟨.polynomial 16,[137, 104, 135, 36, 88],⟨areaIndex (0,4,7),true,(6067/40000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 9, 139, 130, 92],⟨areaIndex (0,2,9),true,(30787/250000)⟩⟩, .regular ⟨.polynomial 58,[0, 17, 6, 10, 95],⟨areaIndex (2,5,9),true,(30483/200000)⟩⟩,
   .regular ⟨.polynomial 18,[141, 103, 7, 51, 92],⟨areaIndex (0,7,9),true,(133821/1000000)⟩⟩, .regular ⟨.polynomial 59,[7, 139, 130, 16, 42, 28, 41],⟨areaIndex (2,4,7),true,(22833/200000)⟩⟩,
   .regular ⟨.polynomial 60,[105, 17, 51, 35, 2, 140, 16],⟨areaIndex (2,5,7),true,(53219/500000)⟩⟩, .regular ⟨.polynomial 19,[106, 30, 54, 36, 21, 141, 17],⟨areaIndex (4,5,7),true,(92831/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(92831/500000)⟩, ⟨areaIndex (2,5,7),true,(53219/500000)⟩, ⟨areaIndex (2,4,7),true,(22833/200000)⟩,
   ⟨areaIndex (0,7,9),true,(133821/1000000)⟩, ⟨areaIndex (2,5,9),true,(30483/200000)⟩, ⟨areaIndex (0,2,9),true,(30787/250000)⟩,
   ⟨areaIndex (0,4,7),true,(6067/40000)⟩, ⟨areaIndex (4,5,8),true,(166819/1000000)⟩, ⟨areaIndex (0,2,4),false,(79559/100000)⟩,
   ⟨areaIndex (1,3,9),true,(100999/1000000)⟩, ⟨areaIndex (1,2,4),true,(15973/125000)⟩, ⟨areaIndex (0,5,9),true,(32579/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 20,[149, 132, 142, 25, 64, 133, 105],⟨areaIndex (3,7,8),true,(31041/250000)⟩⟩, .regular ⟨.polynomial 21,[143, 25, 18, 134, 4, 133, 106],⟨areaIndex (7,8,9),true,(135457/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[120, 26, 109, 27, 16, 135, 101],⟨areaIndex (3,7,9),true,(161017/1000000)⟩⟩, .regular ⟨.polynomial 23,[158, 136, 19, 30, 154, 48, 11],⟨areaIndex (1,3,7),true,(81987/500000)⟩⟩,
   .regular ⟨.polynomial 61,[162, 59, 140, 10, 9, 137, 39],⟨areaIndex (0,1,9),true,(957/6250)⟩⟩, .regular ⟨.polynomial 26,[160, 114, 69, 20, 24, 124, 105],⟨areaIndex (2,3,8),true,(9537/50000)⟩⟩,
   .regular ⟨.polynomial 62,[27, 113, 30, 150, 1, 6, 106],⟨areaIndex (1,5,7),true,(111943/1000000)⟩⟩, .regular ⟨.polynomial 27,[118, 18, 149, 29, 38, 114, 20],⟨areaIndex (0,4,7),true,(179769/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[155, 6, 30, 150, 19, 119, 108],⟨areaIndex (5,7,8),true,(101857/1000000)⟩⟩, .regular ⟨.polynomial 31,[158, 151, 8],⟨areaIndex (0,3,8),true,(77541/250000)⟩⟩,
   .regular ⟨.polynomial 33,[152, 13, 8],⟨areaIndex (0,8,9),true,(181139/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 136, 131],⟨areaIndex (2,3,4),true,(18837/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(18837/50000)⟩, ⟨areaIndex (0,8,9),true,(181139/500000)⟩, ⟨areaIndex (0,3,8),true,(77541/250000)⟩,
   ⟨areaIndex (5,7,8),true,(101857/1000000)⟩, ⟨areaIndex (0,4,7),true,(179769/1000000)⟩, ⟨areaIndex (1,5,7),true,(111943/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(9537/50000)⟩, ⟨areaIndex (0,1,9),true,(957/6250)⟩, ⟨areaIndex (1,3,7),true,(81987/500000)⟩,
   ⟨areaIndex (3,7,9),true,(161017/1000000)⟩, ⟨areaIndex (7,8,9),true,(135457/1000000)⟩, ⟨areaIndex (3,7,8),true,(31041/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[14, 13, 12],⟨areaIndex (2,4,5),true,(81253/200000)⟩⟩, .regular ⟨.polynomial 37,[133, 130, 20],⟨areaIndex (3,4,5),true,(352819/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[134, 13, 125],⟨areaIndex (3,4,7),true,(77541/250000)⟩⟩, .regular ⟨.polynomial 38,[133, 12, 122],⟨areaIndex (3,5,9),true,(347017/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 112, 123],⟨areaIndex (4,7,9),false,(491583/1000000)⟩⟩, .regular ⟨.polynomial 64,[24, 113, 126],⟨areaIndex (5,8,9),false,(255213/500000)⟩⟩,
   .regular ⟨.polynomial 40,[129, 127, 16],⟨areaIndex (4,7,9),true,(321457/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 126, 17],⟨areaIndex (5,8,9),true,(165157/500000)⟩⟩,
   .support 42 ⟨areaIndex (2,4,9), areaIndex (4,7,9), areaIndex (2,7,9), (1023/1000)⟩ [35, 3] ⟨areaIndex (2,7,9),true,(192003/1000000)⟩, .regular ⟨.polynomial 43,[7],⟨areaIndex (2,3,5),false,(647181/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[10],⟨areaIndex (2,4,5),false,(31163/50000)⟩⟩, .regular ⟨.polynomial 44,[10],⟨areaIndex (2,3,4),false,(118747/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(118747/200000)⟩, ⟨areaIndex (2,4,5),false,(31163/50000)⟩, ⟨areaIndex (2,3,5),false,(647181/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(192003/1000000)⟩, ⟨areaIndex (5,8,9),true,(165157/500000)⟩, ⟨areaIndex (4,7,9),true,(321457/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(255213/500000)⟩, ⟨areaIndex (4,7,9),false,(491583/1000000)⟩, ⟨areaIndex (3,5,9),true,(347017/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(77541/250000)⟩, ⟨areaIndex (3,4,5),true,(352819/1000000)⟩, ⟨areaIndex (2,4,5),true,(81253/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[129, 157, 16, 51, 43, 56, 149],⟨areaIndex (2,7,8),true,(66827/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,9, true⟩,[69, 66, 167, 52, 20, 43],⟨areaIndex (0,7,9),false,(183359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,9, true⟩,[70, 67, 168, 53, 129, 56],⟨areaIndex (1,7,9),false,(523211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[128, 147, 58, 17, 22, 36, 51],⟨areaIndex (1,8,9),true,(104381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[129, 148, 59, 18, 33, 154, 43],⟨areaIndex (2,8,9),true,(19737/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[129, 10, 32, 21, 187, 39, 165],⟨areaIndex (1,2,7),true,(6143/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[130, 139, 19, 61, 135, 133],⟨areaIndex (0,1,8),false,(515379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[49, 29, 34, 173, 178, 38, 53],⟨areaIndex (4,5,7),true,(198437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 152, 157, 26, 2, 28, 165],⟨areaIndex (1,7,8),true,(20989/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 1, 34, 35, 9, 130],⟨areaIndex (3,4,7),false,(490567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 145, 33, 154, 184, 181, 178],⟨areaIndex (0,5,8),true,(128261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[131, 142, 16, 3, 180, 46],⟨areaIndex (0,7,9),true,(6909/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(6909/50000)⟩, ⟨areaIndex (0,5,8),true,(128261/1000000)⟩, ⟨areaIndex (3,4,7),false,(490567/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(20989/200000)⟩, ⟨areaIndex (4,5,7),true,(198437/1000000)⟩, ⟨areaIndex (0,1,8),false,(515379/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(6143/62500)⟩, ⟨areaIndex (2,8,9),true,(19737/100000)⟩, ⟨areaIndex (1,8,9),true,(104381/500000)⟩,
   ⟨areaIndex (1,7,9),false,(523211/1000000)⟩, ⟨areaIndex (0,7,9),false,(183359/500000)⟩, ⟨areaIndex (2,7,8),true,(66827/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[132, 143, 17, 4, 13, 51],⟨areaIndex (2,4,7),false,(58443/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[133, 144, 18, 5, 133],⟨areaIndex (4,7,9),false,(59851/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[134, 18, 147, 45, 48, 177, 174],⟨areaIndex (1,2,8),true,(26979/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,9, true⟩,[1, 37, 148, 150, 139, 13],⟨areaIndex (0,8,9),false,(76187/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,9, true⟩,[2, 38, 149, 151, 138, 13],⟨areaIndex (1,8,9),false,(324273/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[3, 39, 150, 152, 9, 63],⟨areaIndex (4,5,8),true,(34833/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,1, false⟩,[24, 40, 149, 33, 198, 62, 37],⟨areaIndex (0,1,7),true,(146603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[25, 41, 150, 34, 197, 62, 48],⟨areaIndex (0,2,7),true,(72571/500000)⟩⟩,
   .regular ⟨.polynomial 0,[155, 35],⟨areaIndex (4,5,9),true,(701707/1000000)⟩⟩, .regular ⟨.polynomial 48,[2, 37, 178],⟨areaIndex (0,1,4),true,(104843/250000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 188, 13],⟨areaIndex (0,1,8),true,(86137/250000)⟩⟩, .regular ⟨.polynomial 65,[3, 39, 49],⟨areaIndex (0,2,4),true,(109769/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(109769/250000)⟩, ⟨areaIndex (0,1,8),true,(86137/250000)⟩, ⟨areaIndex (0,1,4),true,(104843/250000)⟩,
   ⟨areaIndex (4,5,9),true,(701707/1000000)⟩, ⟨areaIndex (0,2,7),true,(72571/500000)⟩, ⟨areaIndex (0,1,7),true,(146603/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(34833/200000)⟩, ⟨areaIndex (1,8,9),false,(324273/500000)⟩, ⟨areaIndex (0,8,9),false,(76187/125000)⟩,
   ⟨areaIndex (1,2,8),true,(26979/250000)⟩, ⟨areaIndex (4,7,9),false,(59851/125000)⟩, ⟨areaIndex (2,4,7),false,(58443/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 50,[4, 190, 23],⟨areaIndex (0,2,8),true,(92949/250000)⟩⟩, .regular ⟨.polynomial 51,[191, 13, 47],⟨areaIndex (0,8,9),true,(366637/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[183, 43, 18],⟨areaIndex (1,4,5),true,(20169/50000)⟩⟩, .regular ⟨.polynomial 3,[183, 23, 160],⟨areaIndex (1,4,9),true,(197381/500000)⟩⟩,
   .regular ⟨.polynomial 53,[177, 23, 161],⟨areaIndex (2,4,9),true,(38337/100000)⟩⟩, .regular ⟨.polynomial 5,[149, 11, 162],⟨areaIndex (5,8,9),false,(12577/25000)⟩⟩,
   .regular ⟨.polynomial 7,[210, 199, 49, 201, 159],⟨areaIndex (0,5,9),true,(135061/1000000)⟩⟩, .regular ⟨.polynomial 55,[213, 3, 9, 191, 158],⟨areaIndex (1,2,4),true,(138013/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[196, 40, 190, 182, 34],⟨areaIndex (1,3,9),true,(109637/1000000)⟩⟩, .regular ⟨.polynomial 67,[9, 177, 208, 182, 33],⟨areaIndex (0,4,8),true,(177479/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[2, 16, 7, 183, 35],⟨areaIndex (1,4,8),true,(98757/1000000)⟩⟩, .regular ⟨.polynomial 69,[3, 14, 8, 6, 36],⟨areaIndex (1,4,9),true,(25219/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(25219/62500)⟩, ⟨areaIndex (1,4,8),true,(98757/1000000)⟩, ⟨areaIndex (0,4,8),true,(177479/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(109637/1000000)⟩, ⟨areaIndex (1,2,4),true,(138013/1000000)⟩, ⟨areaIndex (0,5,9),true,(135061/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(12577/25000)⟩, ⟨areaIndex (2,4,9),true,(38337/100000)⟩, ⟨areaIndex (1,4,9),true,(197381/500000)⟩,
   ⟨areaIndex (1,4,5),true,(20169/50000)⟩, ⟨areaIndex (0,8,9),true,(366637/1000000)⟩, ⟨areaIndex (0,2,8),true,(92949/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 12,[28, 169, 15, 171, 22],⟨areaIndex (4,5,8),true,(174837/1000000)⟩⟩, .regular ⟨.polynomial 17,[56, 8, 206, 197, 159],⟨areaIndex (0,2,9),true,(137803/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 17, 7, 9, 162],⟨areaIndex (2,5,9),true,(84343/500000)⟩⟩, .regular ⟨.polynomial 59,[7, 205, 196, 14, 33, 5, 32],⟨areaIndex (2,4,7),true,(125841/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[171, 15, 43, 29, 1, 206, 24],⟨areaIndex (2,5,7),true,(61437/500000)⟩⟩, .regular ⟨.polynomial 19,[172, 7, 46, 30, 20, 207, 25],⟨areaIndex (4,5,7),true,(201797/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[215, 7, 208, 91, 56, 199, 171],⟨areaIndex (3,7,8),true,(15729/125000)⟩⟩, .regular ⟨.polynomial 70,[211, 7, 174, 21, 12, 200, 166],⟨areaIndex (0,7,9),true,(141693/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[210, 8, 18, 201, 0, 9, 173],⟨areaIndex (7,8,9),true,(73389/500000)⟩⟩, .regular ⟨.polynomial 71,[213, 16, 176, 21, 14, 5, 46],⟨areaIndex (0,7,9),true,(149991/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[188, 17, 177, 58, 54, 6, 47],⟨areaIndex (3,7,9),true,(36697/200000)⟩⟩, .regular ⟨.polynomial 25,[229, 56, 211, 63, 226, 204, 34],⟨areaIndex (0,1,3),true,(233927/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(233927/1000000)⟩, ⟨areaIndex (3,7,9),true,(36697/200000)⟩, ⟨areaIndex (0,7,9),true,(149991/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(73389/500000)⟩, ⟨areaIndex (0,7,9),true,(141693/1000000)⟩, ⟨areaIndex (3,7,8),true,(15729/125000)⟩,
   ⟨areaIndex (4,5,7),true,(201797/1000000)⟩, ⟨areaIndex (2,5,7),true,(61437/500000)⟩, ⟨areaIndex (2,4,7),true,(125841/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(84343/500000)⟩, ⟨areaIndex (0,2,9),true,(137803/1000000)⟩, ⟨areaIndex (4,5,8),true,(174837/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 61,[230, 53, 208, 64, 10, 205, 35],⟨areaIndex (0,1,9),true,(12711/62500)⟩⟩, .regular ⟨.polynomial 73,[1, 182, 63, 13, 26, 192, 173],⟨areaIndex (1,3,8),true,(203309/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[229, 183, 64, 21, 25, 193, 174],⟨areaIndex (2,3,8),true,(12517/62500)⟩⟩, .regular ⟨.polynomial 62,[29, 182, 15, 219, 2, 9, 175],⟨areaIndex (1,5,7),true,(133571/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[187, 21, 218, 31, 18, 183, 22],⟨areaIndex (0,4,7),true,(93747/500000)⟩⟩, .regular ⟨.polynomial 28,[224, 8, 32, 219, 22, 188, 177],⟨areaIndex (5,7,8),true,(1299/12500)⟩⟩,
   .regular ⟨.polynomial 74,[22, 58, 27, 49, 217, 187, 55],⟨areaIndex (1,8,9),true,(5369/25000)⟩⟩, .regular ⟨.polynomial 75,[36, 2, 212],⟨areaIndex (0,1,4),true,(427097/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[36, 3, 16],⟨areaIndex (0,2,4),true,(458477/1000000)⟩⟩, .regular ⟨.polynomial 31,[230, 223, 14],⟨areaIndex (0,3,8),true,(38979/125000)⟩⟩,
   .regular ⟨.polynomial 33,[224, 12, 13],⟨areaIndex (0,8,9),true,(389769/1000000)⟩⟩, .regular ⟨.polynomial 77,[9, 24, 203],⟨areaIndex (1,3,4),true,(197533/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(197533/500000)⟩, ⟨areaIndex (0,8,9),true,(389769/1000000)⟩, ⟨areaIndex (0,3,8),true,(38979/125000)⟩,
   ⟨areaIndex (0,2,4),true,(458477/1000000)⟩, ⟨areaIndex (0,1,4),true,(427097/1000000)⟩, ⟨areaIndex (1,8,9),true,(5369/25000)⟩,
   ⟨areaIndex (5,7,8),true,(1299/12500)⟩, ⟨areaIndex (0,4,7),true,(93747/500000)⟩, ⟨areaIndex (1,5,7),true,(133571/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(12517/62500)⟩, ⟨areaIndex (1,3,8),true,(203309/1000000)⟩, ⟨areaIndex (0,1,9),true,(12711/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 78,[25, 5, 193],⟨areaIndex (1,4,9),true,(406517/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 210, 205],⟨areaIndex (2,3,4),true,(12071/31250)⟩⟩,
   .regular ⟨.polynomial 35,[22, 21, 20],⟨areaIndex (2,4,5),true,(28157/62500)⟩⟩, .regular ⟨.polynomial 37,[207, 204, 26],⟨areaIndex (3,4,5),true,(360837/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[208, 21, 199],⟨areaIndex (3,4,7),true,(38979/125000)⟩⟩, .regular ⟨.polynomial 38,[207, 18, 196],⟨areaIndex (3,5,9),true,(73897/200000)⟩⟩,
   .regular ⟨.polynomial 39,[24, 186, 197],⟨areaIndex (4,7,9),false,(59431/125000)⟩⟩, .regular ⟨.polynomial 64,[30, 187, 200],⟨areaIndex (5,8,9),false,(62801/125000)⟩⟩,
   .regular ⟨.polynomial 40,[203, 201, 23],⟨areaIndex (4,7,9),true,(166389/500000)⟩⟩, .regular ⟨.polynomial 41,[15, 200, 24],⟨areaIndex (5,8,9),true,(171849/500000)⟩⟩,
   .support 79 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [244, 72] ⟨areaIndex (0,2,5),true,(3203/31250)⟩, .support 80 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [6, 71] ⟨areaIndex (2,4,7),true,(130849/1000000)⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(130849/1000000)⟩, ⟨areaIndex (0,2,5),true,(3203/31250)⟩, ⟨areaIndex (5,8,9),true,(171849/500000)⟩,
   ⟨areaIndex (4,7,9),true,(166389/500000)⟩, ⟨areaIndex (5,8,9),false,(62801/125000)⟩, ⟨areaIndex (4,7,9),false,(59431/125000)⟩,
   ⟨areaIndex (3,5,9),true,(73897/200000)⟩, ⟨areaIndex (3,4,7),true,(38979/125000)⟩, ⟨areaIndex (3,4,5),true,(360837/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(28157/62500)⟩, ⟨areaIndex (2,3,4),true,(12071/31250)⟩, ⟨areaIndex (1,4,9),true,(406517/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.support 42 ⟨areaIndex (2,4,9), areaIndex (4,7,9), areaIndex (2,7,9), (1023/1000)⟩ [43, 5] ⟨areaIndex (2,7,9),true,(41039/200000)⟩, .regular ⟨.polynomial 43,[9],⟨areaIndex (2,3,5),false,(639163/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[12],⟨areaIndex (2,4,5),false,(19179/31250)⟩⟩, .regular ⟨.polynomial 44,[12],⟨areaIndex (2,3,4),false,(34343/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[205, 233, 23, 57, 51, 61, 225],⟨areaIndex (2,7,8),true,(35561/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,9, true⟩,[70, 68, 243, 58, 204, 60],⟨areaIndex (1,7,9),false,(102233/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[203, 222, 44, 20, 29, 45, 17],⟨areaIndex (1,8,9),true,(228961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[204, 223, 45, 21, 41, 229, 50],⟨areaIndex (2,8,9),true,(204571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[204, 11, 34, 27, 262, 48, 240],⟨areaIndex (1,2,7),true,(10067/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[205, 214, 22, 47, 210, 208],⟨areaIndex (0,1,8),false,(128669/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[66, 37, 36, 248, 253, 45, 61],⟨areaIndex (4,5,7),true,(103009/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[7, 227, 232, 32, 26, 258],⟨areaIndex (0,4,8),true,(97527/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(97527/500000)⟩, ⟨areaIndex (4,5,7),true,(103009/500000)⟩, ⟨areaIndex (0,1,8),false,(128669/250000)⟩,
   ⟨areaIndex (1,2,7),true,(10067/100000)⟩, ⟨areaIndex (2,8,9),true,(204571/1000000)⟩, ⟨areaIndex (1,8,9),true,(228961/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(102233/200000)⟩, ⟨areaIndex (2,7,8),true,(35561/250000)⟩, ⟨areaIndex (2,3,4),false,(34343/62500)⟩,
   ⟨areaIndex (2,4,5),false,(19179/31250)⟩, ⟨areaIndex (2,3,5),false,(639163/1000000)⟩, ⟨areaIndex (2,7,9),true,(41039/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 1, 43, 12, 8, 205],⟨areaIndex (3,4,7),false,(2847/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 220, 42, 229, 259, 256, 253],⟨areaIndex (0,5,8),true,(65487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,1, false⟩,[206, 217, 17, 3, 30, 266, 37],⟨areaIndex (0,1,7),true,(162861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[207, 218, 18, 4, 12, 58],⟨areaIndex (2,4,7),false,(68233/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[208, 219, 19, 5, 208],⟨areaIndex (4,7,9),false,(471227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[209, 19, 222, 52, 57, 252, 249],⟨areaIndex (1,2,8),true,(22617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[1, 45, 223, 225, 7, 69],⟨areaIndex (4,5,8),true,(35829/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[23, 46, 222, 37, 20, 66, 53],⟨areaIndex (0,2,7),true,(4989/31250)⟩⟩,
   .regular ⟨.polynomial 0,[227, 38],⟨areaIndex (4,5,9),true,(70377/100000)⟩⟩, .regular ⟨.polynomial 48,[6, 40, 250],⟨areaIndex (0,1,4),true,(88671/200000)⟩⟩,
   .regular ⟨.polynomial 65,[2, 41, 22],⟨areaIndex (0,2,4),true,(477991/1000000)⟩⟩, .regular ⟨.polynomial 50,[3, 261, 18],⟨areaIndex (0,2,8),true,(98723/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(98723/250000)⟩, ⟨areaIndex (0,2,4),true,(477991/1000000)⟩, ⟨areaIndex (0,1,4),true,(88671/200000)⟩,
   ⟨areaIndex (4,5,9),true,(70377/100000)⟩, ⟨areaIndex (0,2,7),true,(4989/31250)⟩, ⟨areaIndex (4,5,8),true,(35829/200000)⟩,
   ⟨areaIndex (1,2,8),true,(22617/200000)⟩, ⟨areaIndex (4,7,9),false,(471227/1000000)⟩, ⟨areaIndex (2,4,7),false,(68233/250000)⟩,
   ⟨areaIndex (0,1,7),true,(162861/1000000)⟩, ⟨areaIndex (0,5,8),true,(65487/500000)⟩, ⟨areaIndex (3,4,7),false,(2847/6250)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 2,[220, 12, 229],⟨areaIndex (0,8,9),false,(118427/200000)⟩⟩, .regular ⟨.polynomial 66,[254, 45, 14],⟨areaIndex (1,4,5),true,(432589/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[63, 19, 231],⟨areaIndex (1,4,9),true,(210359/500000)⟩⟩, .regular ⟨.polynomial 53,[248, 19, 232],⟨areaIndex (2,4,9),true,(390571/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[220, 9, 233],⟨areaIndex (5,8,9),false,(4981/10000)⟩⟩, .regular ⟨.polynomial 55,[283, 2, 7, 261, 228],⟨areaIndex (1,2,4),true,(73239/500000)⟩⟩,
   .regular ⟨.polynomial 81,[281, 36, 276, 252, 28],⟨areaIndex (0,3,9),true,(45569/250000)⟩⟩, .regular ⟨.polynomial 67,[8, 247, 278, 252, 27],⟨areaIndex (0,4,8),true,(198357/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[228, 28, 9, 247, 279],⟨areaIndex (2,4,9),false,(316427/500000)⟩⟩, .regular ⟨.polynomial 83,[280, 238, 1, 248, 229],⟨areaIndex (3,4,8),true,(18857/200000)⟩⟩,
   .regular ⟨.polynomial 68,[4, 15, 8, 255, 31],⟨areaIndex (1,4,8),true,(108307/1000000)⟩⟩, .regular ⟨.polynomial 69,[5, 14, 9, 7, 32],⟨areaIndex (1,4,9),true,(6926/15625)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(6926/15625)⟩, ⟨areaIndex (1,4,8),true,(108307/1000000)⟩, ⟨areaIndex (3,4,8),true,(18857/200000)⟩,
   ⟨areaIndex (2,4,9),false,(316427/500000)⟩, ⟨areaIndex (0,4,8),true,(198357/1000000)⟩, ⟨areaIndex (0,3,9),true,(45569/250000)⟩,
   ⟨areaIndex (1,2,4),true,(73239/500000)⟩, ⟨areaIndex (5,8,9),false,(4981/10000)⟩, ⟨areaIndex (2,4,9),true,(390571/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(210359/500000)⟩, ⟨areaIndex (1,4,5),true,(432589/1000000)⟩, ⟨areaIndex (0,8,9),false,(118427/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 12,[25, 241, 15, 243, 19],⟨areaIndex (4,5,8),true,(179553/1000000)⟩⟩, .regular ⟨.polynomial 84,[38, 16, 280, 70, 34],⟨areaIndex (0,5,9),true,(71547/500000)⟩⟩,
   .regular ⟨.polynomial 17,[61, 10, 279, 270, 232],⟨areaIndex (0,2,9),true,(20123/125000)⟩⟩, .regular ⟨.polynomial 58,[0, 18, 1, 11, 235],⟨areaIndex (2,5,9),true,(192213/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 278, 269, 16, 31, 8, 30],⟨areaIndex (2,4,7),true,(136621/1000000)⟩⟩, .regular ⟨.polynomial 60,[244, 17, 40, 27, 1, 279, 16],⟨areaIndex (2,5,7),true,(34399/250000)⟩⟩,
   .regular ⟨.polynomial 19,[245, 10, 45, 28, 21, 280, 17],⟨areaIndex (4,5,7),true,(215293/1000000)⟩⟩, .regular ⟨.polynomial 20,[288, 8, 281, 55, 57, 272, 244],⟨areaIndex (3,7,8),true,(129973/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[284, 9, 282, 18, 30, 273, 245],⟨areaIndex (5,7,8),true,(1339/12500)⟩⟩, .regular ⟨.polynomial 70,[285, 9, 248, 23, 7, 274, 240],⟨areaIndex (0,7,9),true,(15231/100000)⟩⟩,
   .regular ⟨.polynomial 21,[284, 10, 59, 275, 0, 11, 247],⟨areaIndex (7,8,9),true,(20137/125000)⟩⟩, .regular ⟨.polynomial 71,[287, 19, 250, 24, 9, 6, 44],⟨areaIndex (0,7,9),true,(163469/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(163469/1000000)⟩, ⟨areaIndex (7,8,9),true,(20137/125000)⟩, ⟨areaIndex (0,7,9),true,(15231/100000)⟩,
   ⟨areaIndex (5,7,8),true,(1339/12500)⟩, ⟨areaIndex (3,7,8),true,(129973/1000000)⟩, ⟨areaIndex (4,5,7),true,(215293/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(34399/250000)⟩, ⟨areaIndex (2,4,7),true,(136621/1000000)⟩, ⟨areaIndex (2,5,9),true,(192213/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(20123/125000)⟩, ⟨areaIndex (0,5,9),true,(71547/500000)⟩, ⟨areaIndex (4,5,8),true,(179553/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 72,[262, 20, 251, 58, 54, 7, 45],⟨areaIndex (3,7,9),true,(199967/1000000)⟩⟩, .regular ⟨.polynomial 86,[296, 48, 264, 29, 18, 8, 245],⟨areaIndex (2,3,7),true,(4139/20000)⟩⟩,
   .regular ⟨.polynomial 87,[28, 261, 14, 64, 73, 16, 246],⟨areaIndex (1,3,8),true,(56417/250000)⟩⟩, .regular ⟨.polynomial 88,[28, 262, 23, 65, 12, 17, 247],⟨areaIndex (2,3,8),true,(206119/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[306, 55, 284, 71, 13, 281, 36],⟨areaIndex (0,1,9),true,(116067/500000)⟩⟩, .regular ⟨.polynomial 62,[31, 256, 17, 293, 0, 10, 249],⟨areaIndex (1,5,7),true,(150459/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[261, 16, 292, 33, 22, 257, 25],⟨areaIndex (0,4,7),true,(12197/62500)⟩⟩, .regular ⟨.polynomial 75,[40, 0, 284],⟨areaIndex (0,1,4),true,(451013/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[36, 1, 15],⟨areaIndex (0,2,4),true,(491421/1000000)⟩⟩, .regular ⟨.polynomial 31,[302, 295, 13],⟨areaIndex (0,3,8),true,(315973/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[296, 10, 11],⟨areaIndex (0,8,9),true,(83513/200000)⟩⟩, .regular ⟨.polynomial 77,[8, 24, 25],⟨areaIndex (1,3,4),true,(21413/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(21413/50000)⟩, ⟨areaIndex (0,8,9),true,(83513/200000)⟩, ⟨areaIndex (0,3,8),true,(315973/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(491421/1000000)⟩, ⟨areaIndex (0,1,4),true,(451013/1000000)⟩, ⟨areaIndex (0,4,7),true,(12197/62500)⟩,
   ⟨areaIndex (1,5,7),true,(150459/1000000)⟩, ⟨areaIndex (0,1,9),true,(116067/500000)⟩, ⟨areaIndex (2,3,8),true,(206119/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(56417/250000)⟩, ⟨areaIndex (2,3,7),true,(4139/20000)⟩, ⟨areaIndex (3,7,9),true,(199967/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 89,[289, 6, 17],⟨areaIndex (1,4,5),true,(7168/15625)⟩⟩, .regular ⟨.polynomial 90,[290, 55, 44],⟨areaIndex (1,4,9),false,(55587/62500)⟩⟩,
   .regular ⟨.polynomial 34,[10, 283, 28],⟨areaIndex (2,3,4),true,(98351/250000)⟩⟩, .regular ⟨.polynomial 91,[13, 21, 277],⟨areaIndex (2,3,5),true,(218773/500000)⟩⟩,
   .regular ⟨.polynomial 35,[23, 22, 21],⟨areaIndex (2,4,5),true,(48951/100000)⟩⟩, .regular ⟨.polynomial 92,[62, 32, 44],⟨areaIndex (2,5,9),false,(135703/250000)⟩⟩,
   .regular ⟨.polynomial 37,[32, 279, 29],⟨areaIndex (3,4,5),true,(183419/500000)⟩⟩, .regular ⟨.polynomial 63,[33, 23, 274],⟨areaIndex (3,4,7),true,(158629/500000)⟩⟩,
   .regular ⟨.polynomial 38,[282, 19, 271],⟨areaIndex (3,5,9),true,(385967/1000000)⟩⟩, .regular ⟨.polynomial 39,[26, 261, 272],⟨areaIndex (4,7,9),false,(7218/15625)⟩⟩,
   .regular ⟨.polynomial 64,[33, 262, 275],⟨areaIndex (5,8,9),false,(124423/250000)⟩⟩, .regular ⟨.polynomial 40,[278, 276, 24],⟨areaIndex (4,7,9),true,(43387/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(43387/125000)⟩, ⟨areaIndex (5,8,9),false,(124423/250000)⟩, ⟨areaIndex (4,7,9),false,(7218/15625)⟩,
   ⟨areaIndex (3,5,9),true,(385967/1000000)⟩, ⟨areaIndex (3,4,7),true,(158629/500000)⟩, ⟨areaIndex (3,4,5),true,(183419/500000)⟩,
   ⟨areaIndex (2,5,9),false,(135703/250000)⟩, ⟨areaIndex (2,4,5),true,(48951/100000)⟩, ⟨areaIndex (2,3,5),true,(218773/500000)⟩,
   ⟨areaIndex (2,3,4),true,(98351/250000)⟩, ⟨areaIndex (1,4,9),false,(55587/62500)⟩, ⟨areaIndex (1,4,5),true,(7168/15625)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 41,[27, 275, 25],⟨areaIndex (5,8,9),true,(5644/15625)⟩⟩, .support 79 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [319, 71] ⟨areaIndex (0,2,5),true,(52341/500000)⟩,
   .support 80 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [6, 70] ⟨areaIndex (2,4,7),true,(146847/1000000)⟩, .support 93 ⟨areaIndex (2,3,4), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [12, 62] ⟨areaIndex (2,3,7),true,(218229/1000000)⟩,
   .support 42 ⟨areaIndex (2,4,9), areaIndex (4,7,9), areaIndex (2,7,9), (1023/1000)⟩ [48, 6] ⟨areaIndex (2,7,9),true,(107101/500000)⟩, .regular ⟨.polynomial 43,[10],⟨areaIndex (2,3,5),false,(316581/500000)⟩⟩,
   .regular ⟨.polynomial 43,[14],⟨areaIndex (3,4,5),false,(281227/500000)⟩⟩, .regular ⟨.polynomial 44,[16],⟨areaIndex (2,4,5),false,(151649/250000)⟩⟩,
   .regular ⟨.polynomial 44,[15],⟨areaIndex (2,3,4),false,(51049/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[282, 310, 26, 66, 57, 63, 302],⟨areaIndex (2,7,8),true,(36963/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[278, 10, 34, 27, 336, 52, 314],⟨areaIndex (1,2,7),true,(102931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[279, 288, 24, 51, 284, 282],⟨areaIndex (0,1,8),false,(513853/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(513853/1000000)⟩, ⟨areaIndex (1,2,7),true,(102931/1000000)⟩, ⟨areaIndex (2,7,8),true,(36963/250000)⟩,
   ⟨areaIndex (2,3,4),false,(51049/100000)⟩, ⟨areaIndex (2,4,5),false,(151649/250000)⟩, ⟨areaIndex (3,4,5),false,(281227/500000)⟩,
   ⟨areaIndex (2,3,5),false,(316581/500000)⟩, ⟨areaIndex (2,7,9),true,(107101/500000)⟩, ⟨areaIndex (2,3,7),true,(218229/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(146847/1000000)⟩, ⟨areaIndex (0,2,5),true,(52341/500000)⟩, ⟨areaIndex (5,8,9),true,(5644/15625)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[280, 289, 25, 52, 338, 54, 316],⟨areaIndex (1,2,8),true,(11837/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[4, 51, 306, 33, 28, 332],⟨areaIndex (0,4,8),true,(108597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, true⟩,[6, 43, 44, 11, 5, 8],⟨areaIndex (2,3,7),false,(76123/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 44, 45, 12, 6, 8],⟨areaIndex (3,4,7),false,(104107/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 295, 44, 54, 334, 331, 328],⟨areaIndex (0,5,8),true,(67269/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 296, 45, 55, 311, 61, 12],⟨areaIndex (2,8,9),true,(213317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,1, false⟩,[282, 293, 18, 47, 34, 342, 37],⟨areaIndex (0,1,7),true,(43779/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,5, true⟩,[283, 18, 296, 54, 283],⟨areaIndex (4,5,8),false,(316029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[22, 45, 297, 299, 49, 71],⟨areaIndex (4,5,8),true,(7401/40000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[22, 46, 296, 48, 19, 69, 54],⟨areaIndex (0,2,7),true,(171029/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[301, 49],⟨areaIndex (4,5,9),true,(70697/100000)⟩⟩, .regular ⟨.polynomial 65,[1, 40, 20],⟨areaIndex (0,2,4),true,(128257/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(128257/250000)⟩, ⟨areaIndex (4,5,9),true,(70697/100000)⟩, ⟨areaIndex (0,2,7),true,(171029/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(7401/40000)⟩, ⟨areaIndex (4,5,8),false,(316029/1000000)⟩, ⟨areaIndex (0,1,7),true,(43779/250000)⟩,
   ⟨areaIndex (2,8,9),true,(213317/1000000)⟩, ⟨areaIndex (0,5,8),true,(67269/500000)⟩, ⟨areaIndex (3,4,7),false,(104107/250000)⟩,
   ⟨areaIndex (2,3,7),false,(76123/200000)⟩, ⟨areaIndex (0,4,8),true,(108597/500000)⟩, ⟨areaIndex (1,2,8),true,(11837/100000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 50,[2, 334, 14],⟨areaIndex (0,2,8),true,(411881/1000000)⟩⟩, .regular ⟨.polynomial 2,[11, 38, 302],⟨areaIndex (0,4,9),true,(727759/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[294, 12, 303],⟨areaIndex (0,8,9),false,(113999/200000)⟩⟩, .regular ⟨.polynomial 94,[23, 57, 313],⟨areaIndex (2,3,5),true,(17953/40000)⟩⟩,
   .regular ⟨.polynomial 95,[25, 58, 57],⟨areaIndex (2,4,5),true,(62467/125000)⟩⟩, .regular ⟨.polynomial 53,[322, 11, 306],⟨areaIndex (2,4,9),true,(399317/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[60, 20, 57],⟨areaIndex (2,5,8),true,(49071/125000)⟩⟩, .regular ⟨.polynomial 5,[295, 10, 308],⟨areaIndex (5,8,9),false,(24611/50000)⟩⟩,
   .regular ⟨.polynomial 7,[356, 6, 51, 347, 305],⟨areaIndex (0,5,9),true,(76521/500000)⟩⟩, .regular ⟨.polynomial 97,[359, 44, 357, 75, 306],⟨areaIndex (1,2,5),true,(19299/200000)⟩⟩,
   .regular ⟨.polynomial 98,[0, 328, 338, 6, 40],⟨areaIndex (1,2,3),true,(93429/1000000)⟩⟩, .regular ⟨.polynomial 99,[1, 5, 339, 6, 41],⟨areaIndex (1,2,4),true,(31321/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(31321/200000)⟩, ⟨areaIndex (1,2,3),true,(93429/1000000)⟩, ⟨areaIndex (1,2,5),true,(19299/200000)⟩,
   ⟨areaIndex (0,5,9),true,(76521/500000)⟩, ⟨areaIndex (5,8,9),false,(24611/50000)⟩, ⟨areaIndex (2,5,8),true,(49071/125000)⟩,
   ⟨areaIndex (2,4,9),true,(399317/1000000)⟩, ⟨areaIndex (2,4,5),true,(62467/125000)⟩, ⟨areaIndex (2,3,5),true,(17953/40000)⟩,
   ⟨areaIndex (0,8,9),false,(113999/200000)⟩, ⟨areaIndex (0,4,9),true,(727759/1000000)⟩, ⟨areaIndex (0,2,8),true,(411881/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 67,[12, 74, 355, 329, 27],⟨areaIndex (0,4,8),true,(44237/200000)⟩⟩, .regular ⟨.polynomial 82,[305, 28, 356, 7, 13],⟨areaIndex (3,4,9),false,(167829/500000)⟩⟩,
   .regular ⟨.polynomial 82,[306, 29, 14, 325, 357],⟨areaIndex (2,4,9),false,(289349/500000)⟩⟩, .regular ⟨.polynomial 57,[307, 31, 354, 9, 16],⟨areaIndex (0,2,4),false,(702693/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[308, 32, 16, 17, 10],⟨areaIndex (0,4,5),false,(53599/125000)⟩⟩, .regular ⟨.polynomial 100,[360, 18, 0, 3, 309],⟨areaIndex (3,4,5),true,(393903/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[361, 319, 5, 329, 310],⟨areaIndex (3,4,8),true,(96697/1000000)⟩⟩, .regular ⟨.polynomial 101,[358, 320, 6, 20, 311],⟨areaIndex (4,5,8),true,(93741/500000)⟩⟩,
   .regular ⟨.polynomial 68,[8, 0, 55, 337, 36],⟨areaIndex (1,4,8),true,(23747/200000)⟩⟩, .regular ⟨.polynomial 69,[9, 22, 56, 15, 37],⟨areaIndex (1,4,9),true,(484511/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[363, 46, 63, 69, 30],⟨areaIndex (0,7,9),true,(171227/1000000)⟩⟩, .regular ⟨.polynomial 103,[340, 46, 16, 324, 27],⟨areaIndex (2,8,9),true,(221821/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(221821/1000000)⟩, ⟨areaIndex (0,7,9),true,(171227/1000000)⟩, ⟨areaIndex (1,4,9),true,(484511/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(23747/200000)⟩, ⟨areaIndex (4,5,8),true,(93741/500000)⟩, ⟨areaIndex (3,4,8),true,(96697/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(393903/1000000)⟩, ⟨areaIndex (0,4,5),false,(53599/125000)⟩, ⟨areaIndex (0,2,4),false,(702693/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(289349/500000)⟩, ⟨areaIndex (3,4,9),false,(167829/500000)⟩, ⟨areaIndex (0,4,8),true,(44237/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 17,[67, 18, 22, 352, 58],⟨areaIndex (0,2,9),true,(180321/1000000)⟩⟩, .regular ⟨.polynomial 58,[0, 26, 16, 19, 317],⟨areaIndex (2,5,9),true,(42853/200000)⟩⟩,
   .regular ⟨.polynomial 59,[14, 360, 351, 25, 39, 13, 38],⟨areaIndex (2,4,7),true,(147193/1000000)⟩⟩, .regular ⟨.polynomial 60,[326, 26, 46, 34, 1, 361, 24],⟨areaIndex (2,5,7),true,(1909/12500)⟩⟩,
   .regular ⟨.polynomial 19,[327, 15, 52, 35, 29, 362, 25],⟨areaIndex (4,5,7),true,(233363/1000000)⟩⟩, .regular ⟨.polynomial 20,[370, 8, 363, 65, 67, 354, 326],⟨areaIndex (3,7,8),true,(34397/250000)⟩⟩,
   .regular ⟨.polynomial 85,[366, 9, 364, 65, 37, 355, 327],⟨areaIndex (5,7,8),true,(56761/500000)⟩⟩, .regular ⟨.polynomial 21,[365, 9, 68, 356, 8, 10, 328],⟨areaIndex (7,8,9),true,(89339/500000)⟩⟩,
   .regular ⟨.polynomial 71,[368, 26, 331, 32, 23, 5, 48],⟨areaIndex (0,7,9),true,(44253/250000)⟩⟩, .regular ⟨.polynomial 72,[343, 27, 332, 66, 60, 6, 49],⟨areaIndex (3,7,9),true,(26899/125000)⟩⟩,
   .regular ⟨.polynomial 104,[56, 0, 8, 375, 9, 344, 43],⟨areaIndex (0,5,9),true,(77799/500000)⟩⟩, .regular ⟨.polynomial 105,[34, 1, 11, 376, 10, 5, 32],⟨areaIndex (2,3,7),true,(235217/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(235217/1000000)⟩, ⟨areaIndex (0,5,9),true,(77799/500000)⟩, ⟨areaIndex (3,7,9),true,(26899/125000)⟩,
   ⟨areaIndex (0,7,9),true,(44253/250000)⟩, ⟨areaIndex (7,8,9),true,(89339/500000)⟩, ⟨areaIndex (5,7,8),true,(56761/500000)⟩,
   ⟨areaIndex (3,7,8),true,(34397/250000)⟩, ⟨areaIndex (4,5,7),true,(233363/1000000)⟩, ⟨areaIndex (2,5,7),true,(1909/12500)⟩,
   ⟨areaIndex (2,4,7),true,(147193/1000000)⟩, ⟨areaIndex (2,5,9),true,(42853/200000)⟩, ⟨areaIndex (0,2,9),true,(180321/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 106,[353, 2, 337, 0, 30, 6, 44],⟨areaIndex (2,8,9),true,(232523/1000000)⟩⟩, .regular ⟨.polynomial 88,[37, 344, 31, 75, 12, 18, 329],⟨areaIndex (2,3,8),true,(54341/250000)⟩⟩,
   .regular ⟨.polynomial 27,[341, 3, 372, 39, 25, 337, 30],⟨areaIndex (0,4,7),true,(51191/250000)⟩⟩, .regular ⟨.polynomial 107,[23, 382, 54],⟨areaIndex (0,2,3),false,(519183/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[42, 1, 13],⟨areaIndex (0,2,4),true,(261493/500000)⟩⟩, .regular ⟨.polynomial 33,[375, 8, 9],⟨areaIndex (0,8,9),true,(44869/100000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 359, 23],⟨areaIndex (2,3,4),true,(407061/1000000)⟩⟩, .regular ⟨.polynomial 91,[7, 15, 353],⟨areaIndex (2,3,5),true,(480937/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 16, 15],⟨areaIndex (2,4,5),true,(133319/250000)⟩⟩, .regular ⟨.polynomial 92,[61, 30, 46],⟨areaIndex (2,5,9),false,(119581/250000)⟩⟩,
   .regular ⟨.polynomial 36,[363, 9, 347],⟨areaIndex (2,4,9),true,(418523/1000000)⟩⟩, .regular ⟨.polynomial 63,[28, 17, 350],⟨areaIndex (3,4,7),true,(65457/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(65457/200000)⟩, ⟨areaIndex (2,4,9),true,(418523/1000000)⟩, ⟨areaIndex (2,5,9),false,(119581/250000)⟩,
   ⟨areaIndex (2,4,5),true,(133319/250000)⟩, ⟨areaIndex (2,3,5),true,(480937/1000000)⟩, ⟨areaIndex (2,3,4),true,(407061/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(44869/100000)⟩, ⟨areaIndex (0,2,4),true,(261493/500000)⟩, ⟨areaIndex (0,2,3),false,(519183/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(51191/250000)⟩, ⟨areaIndex (2,3,8),true,(54341/250000)⟩, ⟨areaIndex (2,8,9),true,(232523/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 39,[19, 336, 347],⟨areaIndex (4,7,9),false,(221941/500000)⟩⟩, .support 79 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [391, 67] ⟨areaIndex (0,2,5),true,(106319/1000000)⟩,
   .support 80 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [2, 65] ⟨areaIndex (2,4,7),true,(32793/200000)⟩, .support 93 ⟨areaIndex (2,3,4), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [8, 59] ⟨areaIndex (2,3,7),true,(3017/12500)⟩,
   .support 42 ⟨areaIndex (2,4,9), areaIndex (4,7,9), areaIndex (2,7,9), (1023/1000)⟩ [5, 3] ⟨areaIndex (2,7,9),true,(59231/250000)⟩, .regular ⟨.polynomial 43,[35],⟨areaIndex (2,3,5),false,(606097/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10],⟨areaIndex (3,4,5),false,(519063/1000000)⟩⟩, .regular ⟨.polynomial 44,[12],⟨areaIndex (2,4,5),false,(592939/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11],⟨areaIndex (2,3,4),false,(116681/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[354, 382, 18, 62, 56, 68, 374],⟨areaIndex (2,7,8),true,(152747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, true⟩,[350, 359, 16, 45, 23, 346],⟨areaIndex (5,8,9),false,(95773/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[2, 40, 376, 21, 18, 402],⟨areaIndex (0,4,8),true,(3083/12500)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(3083/12500)⟩, ⟨areaIndex (5,8,9),false,(95773/200000)⟩, ⟨areaIndex (2,7,8),true,(152747/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(116681/250000)⟩, ⟨areaIndex (2,4,5),false,(592939/1000000)⟩, ⟨areaIndex (3,4,5),false,(519063/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(606097/1000000)⟩, ⟨areaIndex (2,7,9),true,(59231/250000)⟩, ⟨areaIndex (2,3,7),true,(3017/12500)⟩,
   ⟨areaIndex (2,4,7),true,(32793/200000)⟩, ⟨areaIndex (0,2,5),true,(106319/1000000)⟩, ⟨areaIndex (4,7,9),false,(221941/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[3, 41, 377, 22, 6, 4],⟨areaIndex (2,5,8),false,(474397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,7, false⟩,[4, 42, 378, 23, 10, 13],⟨areaIndex (4,7,8),true,(19837/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 33, 34, 11, 5, 7],⟨areaIndex (3,4,7),false,(91193/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[7, 34, 35, 12, 7],⟨areaIndex (4,5,7),false,(138127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[3, 33, 6, 36, 17, 65, 365],⟨areaIndex (4,7,9),true,(368583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,5,9, true⟩,[4, 34, 7, 37, 39, 6],⟨areaIndex (5,7,9),false,(4963/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[3, 4, 36, 47, 23, 14],⟨areaIndex (2,3,8),true,(2719/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[4, 5, 37, 48, 385, 20, 14],⟨areaIndex (2,8,9),true,(15871/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,7,9, false⟩,[5, 6, 38, 49, 34, 3],⟨areaIndex (7,8,9),true,(98769/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,5,9, true⟩,[20, 0, 370, 7, 357, 3],⟨areaIndex (5,8,9),false,(470031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[0, 1, 369, 39, 20, 69, 45],⟨areaIndex (0,2,7),true,(3693/20000)⟩⟩, .regular ⟨.polynomial 108,[405, 9],⟨areaIndex (0,3,4),true,(139807/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(139807/200000)⟩, ⟨areaIndex (0,2,7),true,(3693/20000)⟩, ⟨areaIndex (5,8,9),false,(470031/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(98769/500000)⟩, ⟨areaIndex (2,8,9),true,(15871/62500)⟩, ⟨areaIndex (2,3,8),true,(2719/12500)⟩,
   ⟨areaIndex (5,7,9),false,(4963/31250)⟩, ⟨areaIndex (4,7,9),true,(368583/1000000)⟩, ⟨areaIndex (4,5,7),false,(138127/500000)⟩,
   ⟨areaIndex (3,4,7),false,(91193/250000)⟩, ⟨areaIndex (4,7,8),true,(19837/200000)⟩, ⟨areaIndex (2,5,8),false,(474397/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 0,[10, 41],⟨areaIndex (4,5,9),true,(719557/1000000)⟩⟩, .regular ⟨.polynomial 65,[2, 34, 22],⟨areaIndex (0,2,4),true,(553379/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 32, 375],⟨areaIndex (0,4,9),true,(78833/100000)⟩⟩, .regular ⟨.polynomial 2,[367, 15, 376],⟨areaIndex (0,8,9),false,(540549/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 393, 57],⟨areaIndex (2,3,4),true,(407217/1000000)⟩⟩, .regular ⟨.polynomial 94,[25, 49, 387],⟨areaIndex (2,3,5),true,(12177/25000)⟩⟩,
   .regular ⟨.polynomial 95,[27, 50, 49],⟨areaIndex (2,4,5),true,(17189/31250)⟩⟩, .regular ⟨.polynomial 53,[396, 11, 380],⟨areaIndex (2,4,9),true,(6874/15625)⟩⟩,
   .regular ⟨.polynomial 109,[18, 381, 11],⟨areaIndex (4,7,9),true,(389723/1000000)⟩⟩, .regular ⟨.polynomial 110,[21, 48, 6, 415, 5],⟨areaIndex (0,4,7),true,(54099/250000)⟩⟩,
   .regular ⟨.polynomial 111,[432, 4, 32, 71, 42],⟨areaIndex (1,2,5),true,(106381/1000000)⟩⟩, .regular ⟨.polynomial 99,[0, 3, 411, 4, 37],⟨areaIndex (1,2,4),true,(51197/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(51197/250000)⟩, ⟨areaIndex (1,2,5),true,(106381/1000000)⟩, ⟨areaIndex (0,4,7),true,(54099/250000)⟩,
   ⟨areaIndex (4,7,9),true,(389723/1000000)⟩, ⟨areaIndex (2,4,9),true,(6874/15625)⟩, ⟨areaIndex (2,4,5),true,(17189/31250)⟩,
   ⟨areaIndex (2,3,5),true,(12177/25000)⟩, ⟨areaIndex (2,3,4),true,(407217/1000000)⟩, ⟨areaIndex (0,8,9),false,(540549/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(78833/100000)⟩, ⟨areaIndex (0,2,4),true,(553379/1000000)⟩, ⟨areaIndex (4,5,9),true,(719557/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 112,[10, 409, 2, 0, 381],⟨areaIndex (2,4,7),true,(164201/1000000)⟩⟩, .regular ⟨.polynomial 113,[13, 0, 3, 8, 22],⟨areaIndex (0,2,4),true,(139061/250000)⟩⟩,
   .regular ⟨.polynomial 82,[378, 29, 14, 6, 0],⟨areaIndex (3,4,9),false,(37133/200000)⟩⟩, .regular ⟨.polynomial 100,[15, 14, 379, 32, 0],⟨areaIndex (0,4,5),true,(49683/200000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 7, 6, 15, 24],⟨areaIndex (0,4,9),true,(457047/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(457047/500000)⟩, ⟨areaIndex (0,4,5),true,(49683/200000)⟩, ⟨areaIndex (3,4,9),false,(37133/200000)⟩,
   ⟨areaIndex (0,2,4),true,(139061/250000)⟩, ⟨areaIndex (2,4,7),true,(164201/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 381)
    (index := areaIndex (0,4,9)) (low := (457047/500000))
    (high := (440094394341/500000000000)) hb32
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmppmStage0
