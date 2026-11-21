module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmpmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmpmStage0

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
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) false, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (0,3,8) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(77024488781/100000000000)⟩, ⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(628737/1000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩,
   ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,2,9),false,(138463393653/200000000000)⟩,
   ⟨areaIndex (0,2,4),false,(85153924157/100000000000)⟩, ⟨areaIndex (0,1,9),false,(54860300483/100000000000)⟩, ⟨areaIndex (0,1,4),false,(145825957539/250000000000)⟩,
   ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(415943/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(415943/1000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(15318139679/62500000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (138463393653/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (145825957539/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37775002747/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation2 : Relation := .fan (1,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (3,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (4,5,9) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (4,5,9) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 7 1 4 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 7 0 3 4 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 7 4 5 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 3 5 1 4 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 3 5 2 4 8 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 5 4 7 8 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 9 0 1 3 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 4 9 0 2 3 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 7 1 4 8 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 8 0 1 4 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 8 0 4 5 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,1,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,2,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,4,8,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,2,4,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,3,5,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,3,4,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,4,5,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,4,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (3,4,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (3,4,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,5,7,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (4,5,8,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (4,7,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (5,7,8,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def terms47 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms48 : SignedPoly := [((1),[(1,7,9),(5,7,9)]), ((1023/1000),[(1,7,9)]), ((-1023/1000),[(1,5,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 1) (c := 0) (d := 5) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms51 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (0,1,8) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,2,4) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,3,5) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,8,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (1,2,4) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,4,9) 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (3,5,9) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨8,0,1,7,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨9,0,1,4,5⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 0 7 1 2 4 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 0 8 4 5 7 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 1 7 0 4 8 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 2 4 3 5 7 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 3 5 1 4 7 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 3 8 0 2 4 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 5 9 0 4 7 8

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 7 9 0 1 4 5

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 7 9 0 2 3 5

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,1,8,9)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (0,3,7,8)

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (1,4,7,8)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (1,4,8,9)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (1,5,7,8)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (1,5,8,9)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (4,5,7,9)

def clause85 : Clause := [(relation85.index facts false).getD []]

def terms86 : SignedPoly := [((1),[(0,3,5),(2,3,5)]), ((-1023/1000),[(0,3,5)]), ((1023/1000),[(0,2,5)])]

def clause86 : Clause := [(terms86.index facts).getD []]

theorem clause86_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause86).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms86 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms86,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms87 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause87 : Clause := [(terms87.index facts).getD []]

theorem clause87_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause87).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms87 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms87,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms88 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause88 : Clause := [(terms88.index facts).getD []]

theorem clause88_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause88).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms88 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms88,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms89 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause89 : Clause := [(terms89.index facts).getD []]

theorem clause89_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause89).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms89 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms89,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation90 : Relation := .fan (0,2,8) 7

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .fan (0,3,8) 7

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .fan (0,4,9) 8

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .fan (1,4,8) 7

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .fan (4,7,9) 8

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .fan (5,8,9) 7

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨0,1,3,8,9⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨8,0,1,2,7⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 0 8 1 5 7 9

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 0 8 2 5 7 9

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 3 7 1 2 4 9

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .six 4 7 1 2 3 9

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .affine (2,3,5,7)

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .six 0 8 2 3 4 9

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .six 0 8 3 4 5 9

def clause109 : Clause := [(relation109.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   clause86_holds S hs,
   clause87_holds S hs,
   clause88_holds S hs,
   clause89_holds S hs,
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 14],⟨areaIndex (4,7,8),false,(34079/200000)⟩⟩, .regular ⟨.polynomial 0,[1, 18],⟨areaIndex (5,7,8),false,(34079/200000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 48, 28],⟨areaIndex (0,3,8),false,(6629/10000)⟩⟩, .regular ⟨.polynomial 1,[10, 51, 29],⟨areaIndex (0,4,8),false,(4769/10000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 41, 19],⟨areaIndex (1,8,9),false,(522341/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 31, 28],⟨areaIndex (4,5,8),false,(398057/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 22, 19],⟨areaIndex (4,5,7),false,(79649/200000)⟩⟩, .regular ⟨.polynomial 5,[7, 26, 22],⟨areaIndex (5,8,9),false,(116849/200000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 53, 63, 55, 19],⟨areaIndex (0,5,9),true,(31369/250000)⟩⟩, .regular ⟨.polynomial 7,[60, 52, 58, 55, 6],⟨areaIndex (0,4,7),true,(11041/100000)⟩⟩,
   .regular ⟨.polynomial 8,[70, 46, 68, 52, 15],⟨areaIndex (0,1,9),true,(95809/1000000)⟩⟩, .regular ⟨.polynomial 9,[69, 37, 62, 48, 15],⟨areaIndex (0,4,8),true,(7109/31250)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(7109/31250)⟩, ⟨areaIndex (0,1,9),true,(95809/1000000)⟩, ⟨areaIndex (0,4,7),true,(11041/100000)⟩,
   ⟨areaIndex (0,5,9),true,(31369/250000)⟩, ⟨areaIndex (5,8,9),false,(116849/200000)⟩, ⟨areaIndex (4,5,7),false,(79649/200000)⟩,
   ⟨areaIndex (4,5,8),false,(398057/1000000)⟩, ⟨areaIndex (1,8,9),false,(522341/1000000)⟩, ⟨areaIndex (0,4,8),false,(4769/10000)⟩,
   ⟨areaIndex (0,3,8),false,(6629/10000)⟩, ⟨areaIndex (5,7,8),false,(34079/200000)⟩, ⟨areaIndex (4,7,8),false,(34079/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[70, 30, 59, 48, 18],⟨areaIndex (1,4,5),true,(39159/250000)⟩⟩, .regular ⟨.polynomial 11,[54, 28, 50, 38, 15],⟨areaIndex (3,4,8),true,(101179/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 29, 51, 32, 16],⟨areaIndex (4,5,8),true,(232789/1000000)⟩⟩, .regular ⟨.polynomial 13,[0, 28, 33, 29, 7],⟨areaIndex (4,5,7),true,(73763/500000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 51, 59, 54, 15],⟨areaIndex (0,1,7),true,(111019/1000000)⟩⟩, .regular ⟨.polynomial 15,[61, 45, 60, 46, 15],⟨areaIndex (0,2,7),true,(101517/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[56, 46, 53, 50, 17],⟨areaIndex (1,2,7),true,(101517/1000000)⟩⟩, .regular ⟨.polynomial 17,[57, 33, 54, 3, 18],⟨areaIndex (1,5,7),true,(32819/250000)⟩⟩,
   .regular ⟨.polynomial 18,[47, 33, 44, 36, 13],⟨areaIndex (3,7,9),true,(65153/500000)⟩⟩, .regular ⟨.polynomial 19,[10, 51, 66, 63, 23],⟨areaIndex (0,2,9),true,(20411/200000)⟩⟩,
   .regular ⟨.polynomial 20,[67, 35, 13, 38, 22],⟨areaIndex (0,7,9),true,(32311/250000)⟩⟩, .regular ⟨.polynomial 21,[60, 0, 38, 6, 59, 66, 18],⟨areaIndex (0,4,7),true,(106181/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(106181/500000)⟩, ⟨areaIndex (0,7,9),true,(32311/250000)⟩, ⟨areaIndex (0,2,9),true,(20411/200000)⟩,
   ⟨areaIndex (3,7,9),true,(65153/500000)⟩, ⟨areaIndex (1,5,7),true,(32819/250000)⟩, ⟨areaIndex (1,2,7),true,(101517/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(101517/1000000)⟩, ⟨areaIndex (0,1,7),true,(111019/1000000)⟩, ⟨areaIndex (4,5,7),true,(73763/500000)⟩,
   ⟨areaIndex (4,5,8),true,(232789/1000000)⟩, ⟨areaIndex (3,4,8),true,(101179/1000000)⟩, ⟨areaIndex (1,4,5),true,(39159/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[75, 59, 10, 7, 72, 62, 20],⟨areaIndex (1,3,7),true,(213297/1000000)⟩⟩, .regular ⟨.polynomial 23,[37, 63, 40, 5, 43, 60, 19],⟨areaIndex (1,7,9),true,(257997/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[63, 48, 41, 66, 62, 49, 27],⟨areaIndex (1,8,9),true,(310013/1000000)⟩⟩, .regular ⟨.polynomial 25,[58, 49, 42, 61, 57, 50, 28],⟨areaIndex (2,8,9),true,(155081/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[45, 50, 43, 52, 44, 51, 29],⟨areaIndex (7,8,9),true,(103659/1000000)⟩⟩, .regular ⟨.polynomial 27,[88, 44, 77, 65, 85, 54, 35],⟨areaIndex (1,3,8),true,(132713/500000)⟩⟩,
   .regular ⟨.polynomial 28,[84, 45, 78, 60, 82, 55, 36],⟨areaIndex (2,3,8),true,(143811/1000000)⟩⟩, .regular ⟨.polynomial 29,[68, 44, 46, 11, 67, 45, 26],⟨areaIndex (4,5,7),true,(19661/100000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 75, 79, 67, 89, 49, 30],⟨areaIndex (0,1,4),true,(187007/1000000)⟩⟩, .regular ⟨.polynomial 31,[80, 4, 51, 76, 24, 50, 39],⟨areaIndex (5,7,8),true,(97537/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 77, 69],⟨areaIndex (0,1,8),true,(297019/1000000)⟩⟩, .regular ⟨.polynomial 33,[17, 78, 63],⟨areaIndex (0,2,8),true,(287517/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(287517/1000000)⟩, ⟨areaIndex (0,1,8),true,(297019/1000000)⟩, ⟨areaIndex (5,7,8),true,(97537/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(187007/1000000)⟩, ⟨areaIndex (4,5,7),true,(19661/100000)⟩, ⟨areaIndex (2,3,8),true,(143811/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(132713/500000)⟩, ⟨areaIndex (7,8,9),true,(103659/1000000)⟩, ⟨areaIndex (2,8,9),true,(155081/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(310013/1000000)⟩, ⟨areaIndex (1,7,9),true,(257997/1000000)⟩, ⟨areaIndex (1,3,7),true,(213297/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[24, 42, 51],⟨areaIndex (0,8,9),false,(559701/1000000)⟩⟩, .regular ⟨.polynomial 35,[80, 14, 8],⟨areaIndex (0,8,9),true,(325903/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 76, 70],⟨areaIndex (1,2,4),true,(287517/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 19, 63],⟨areaIndex (1,3,5),true,(437573/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 71, 26],⟨areaIndex (2,3,4),true,(33799/100000)⟩⟩, .regular ⟨.polynomial 39,[73, 70, 9],⟨areaIndex (2,4,5),true,(38261/100000)⟩⟩,
   .regular ⟨.polynomial 40,[73, 14, 57],⟨areaIndex (2,4,9),true,(341081/1000000)⟩⟩, .regular ⟨.polynomial 41,[29, 66, 28],⟨areaIndex (3,4,5),true,(53371/125000)⟩⟩,
   .regular ⟨.polynomial 42,[30, 65, 61],⟨areaIndex (3,4,7),true,(287179/1000000)⟩⟩, .regular ⟨.polynomial 43,[69, 24, 58],⟨areaIndex (3,5,9),true,(158153/500000)⟩⟩,
   .regular ⟨.polynomial 44,[31, 46, 61],⟨areaIndex (5,8,9),false,(55557/125000)⟩⟩, .regular ⟨.polynomial 45,[64, 62, 18],⟨areaIndex (4,7,9),true,(289659/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(289659/1000000)⟩, ⟨areaIndex (5,8,9),false,(55557/125000)⟩, ⟨areaIndex (3,5,9),true,(158153/500000)⟩,
   ⟨areaIndex (3,4,7),true,(287179/1000000)⟩, ⟨areaIndex (3,4,5),true,(53371/125000)⟩, ⟨areaIndex (2,4,9),true,(341081/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(38261/100000)⟩, ⟨areaIndex (2,3,4),true,(33799/100000)⟩, ⟨areaIndex (1,3,5),true,(437573/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(287517/1000000)⟩, ⟨areaIndex (0,8,9),true,(325903/1000000)⟩, ⟨areaIndex (0,8,9),false,(559701/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[14, 61, 19],⟨areaIndex (5,8,9),true,(73549/250000)⟩⟩, .regular ⟨.polynomial 46,[15, 2, 20],⟨areaIndex (5,7,9),false,(12163/50000)⟩⟩,
   .support 47 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [15, 13] ⟨areaIndex (0,1,9),true,(67257/500000)⟩, .support 48 ⟨areaIndex (1,7,9), areaIndex (5,7,9), areaIndex (1,5,9), (1023/1000)⟩ [25, 1] ⟨areaIndex (1,5,9),true,(196647/1000000)⟩,
   .regular ⟨.polynomial 49,[8],⟨areaIndex (2,3,5),false,(71629/125000)⟩⟩, .regular ⟨.polynomial 50,[12],⟨areaIndex (2,4,5),false,(66201/100000)⟩⟩,
   .regular ⟨.polynomial 50,[12],⟨areaIndex (2,3,4),false,(61739/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[62, 41, 43, 103, 33, 88, 12],⟨areaIndex (2,8,9),true,(175613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[62, 8, 33, 32, 116, 17, 98],⟨areaIndex (1,2,7),true,(60781/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[63, 72, 19, 45, 24, 59],⟨areaIndex (1,4,8),false,(28059/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, true⟩,[21, 29, 35, 101, 68, 53],⟨areaIndex (1,7,9),false,(451383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[22, 30, 36, 102, 106, 44, 77],⟨areaIndex (4,5,7),true,(225141/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(225141/1000000)⟩, ⟨areaIndex (1,7,9),false,(451383/1000000)⟩, ⟨areaIndex (1,4,8),false,(28059/62500)⟩,
   ⟨areaIndex (1,2,7),true,(60781/500000)⟩, ⟨areaIndex (2,8,9),true,(175613/1000000)⟩, ⟨areaIndex (2,3,4),false,(61739/100000)⟩,
   ⟨areaIndex (2,4,5),false,(66201/100000)⟩, ⟨areaIndex (2,3,5),false,(71629/125000)⟩, ⟨areaIndex (1,5,9),true,(196647/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(67257/500000)⟩, ⟨areaIndex (5,7,9),false,(12163/50000)⟩, ⟨areaIndex (5,8,9),true,(73549/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[64, 15, 98, 35, 117, 110, 107],⟨areaIndex (0,5,7),true,(112341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[65, 47, 98, 31, 28, 112],⟨areaIndex (0,4,8),true,(237657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[66, 48, 99, 32, 119, 112, 109],⟨areaIndex (0,5,8),true,(9439/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[5, 80, 98, 101, 105, 20, 7],⟨areaIndex (2,7,9),true,(5047/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[66, 79, 37, 101, 75, 74],⟨areaIndex (0,1,8),false,(511823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[67, 80, 38, 102, 125, 74, 73],⟨areaIndex (0,2,8),false,(703649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[68, 81, 39, 103, 15, 72],⟨areaIndex (0,8,9),false,(62511/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,5,9, true⟩,[69, 82, 40, 104, 15, 67],⟨areaIndex (5,8,9),false,(214707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[13, 54, 99, 37, 15, 14],⟨areaIndex (2,5,8),false,(135029/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[0, 35, 97, 98, 102, 23, 89],⟨areaIndex (3,7,9),true,(131449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[70, 83, 22, 10, 115, 61],⟨areaIndex (0,7,9),true,(6549/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[71, 84, 23, 11, 71],⟨areaIndex (4,5,7),false,(193793/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(193793/500000)⟩, ⟨areaIndex (0,7,9),true,(6549/50000)⟩, ⟨areaIndex (3,7,9),true,(131449/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(135029/250000)⟩, ⟨areaIndex (5,8,9),false,(214707/500000)⟩, ⟨areaIndex (0,8,9),false,(62511/125000)⟩,
   ⟨areaIndex (0,2,8),false,(703649/1000000)⟩, ⟨areaIndex (0,1,8),false,(511823/1000000)⟩, ⟨areaIndex (2,7,9),true,(5047/31250)⟩,
   ⟨areaIndex (0,5,8),true,(9439/62500)⟩, ⟨areaIndex (0,4,8),true,(237657/1000000)⟩, ⟨areaIndex (0,5,7),true,(112341/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,4, false⟩,[72, 23, 87, 57, 119, 78],⟨areaIndex (0,4,8),false,(6664/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,5, true⟩,[73, 24, 88, 58, 73],⟨areaIndex (4,5,8),false,(383049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,1, false⟩,[6, 45, 87, 40, 131, 39, 23],⟨areaIndex (0,1,7),true,(73307/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[7, 46, 88, 41, 128, 39, 53],⟨areaIndex (0,2,7),true,(4287/31250)⟩⟩,
   .regular ⟨.polynomial 51,[111, 47],⟨areaIndex (1,4,9),true,(703509/1000000)⟩⟩, .regular ⟨.polynomial 0,[94, 43],⟨areaIndex (4,5,9),true,(697387/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[78, 44],⟨areaIndex (4,7,8),false,(82929/500000)⟩⟩, .regular ⟨.polynomial 52,[4, 122, 114],⟨areaIndex (0,1,8),true,(166307/500000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 56, 112],⟨areaIndex (0,2,4),true,(221273/500000)⟩⟩, .regular ⟨.polynomial 54,[130, 20, 105],⟨areaIndex (0,3,5),true,(298341/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[125, 11, 53],⟨areaIndex (0,8,9),true,(327639/1000000)⟩⟩, .regular ⟨.polynomial 55,[16, 126, 54],⟨areaIndex (0,7,9),false,(303429/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(303429/1000000)⟩, ⟨areaIndex (0,8,9),true,(327639/1000000)⟩, ⟨areaIndex (0,3,5),true,(298341/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(221273/500000)⟩, ⟨areaIndex (0,1,8),true,(166307/500000)⟩, ⟨areaIndex (4,7,8),false,(82929/500000)⟩,
   ⟨areaIndex (4,5,9),true,(697387/1000000)⟩, ⟨areaIndex (1,4,9),true,(703509/1000000)⟩, ⟨areaIndex (0,2,7),true,(4287/31250)⟩,
   ⟨areaIndex (0,1,7),true,(73307/500000)⟩, ⟨areaIndex (4,5,8),false,(383049/1000000)⟩, ⟨areaIndex (0,4,8),false,(6664/15625)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[27, 122, 116],⟨areaIndex (1,2,4),true,(153781/500000)⟩⟩, .regular ⟨.polynomial 57,[116, 29, 100],⟨areaIndex (2,4,9),true,(361613/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[110, 16, 99],⟨areaIndex (3,5,9),true,(317449/1000000)⟩⟩, .regular ⟨.polynomial 59,[147, 135, 7, 141, 21],⟨areaIndex (0,1,3),true,(19091/125000)⟩⟩,
   .regular ⟨.polynomial 60,[3, 127, 130, 129, 90],⟨areaIndex (1,2,3),true,(104149/1000000)⟩⟩, .regular ⟨.polynomial 61,[143, 2, 7, 122, 36],⟨areaIndex (0,3,9),true,(92097/500000)⟩⟩,
   .regular ⟨.polynomial 62,[1, 3, 50, 123, 37],⟨areaIndex (1,3,9),true,(16089/125000)⟩⟩, .regular ⟨.polynomial 10,[58, 13, 138, 14, 97],⟨areaIndex (1,4,5),true,(89/400)⟩⟩,
   .regular ⟨.polynomial 63,[149, 14, 139, 40, 95],⟨areaIndex (0,5,9),true,(132241/1000000)⟩⟩, .regular ⟨.polynomial 14,[69, 128, 136, 131, 14],⟨areaIndex (0,1,7),true,(85611/500000)⟩⟩,
   .regular ⟨.polynomial 64,[70, 107, 33, 46, 22],⟨areaIndex (0,7,9),true,(2108/15625)⟩⟩, .regular ⟨.polynomial 17,[133, 61, 130, 35, 16],⟨areaIndex (1,5,7),true,(45233/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(45233/250000)⟩, ⟨areaIndex (0,7,9),true,(2108/15625)⟩, ⟨areaIndex (0,1,7),true,(85611/500000)⟩,
   ⟨areaIndex (0,5,9),true,(132241/1000000)⟩, ⟨areaIndex (1,4,5),true,(89/400)⟩, ⟨areaIndex (1,3,9),true,(16089/125000)⟩,
   ⟨areaIndex (0,3,9),true,(92097/500000)⟩, ⟨areaIndex (1,2,3),true,(104149/1000000)⟩, ⟨areaIndex (0,1,3),true,(19091/125000)⟩,
   ⟨areaIndex (3,5,9),true,(317449/1000000)⟩, ⟨areaIndex (2,4,9),true,(361613/1000000)⟩, ⟨areaIndex (1,2,4),true,(153781/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 65,[144, 131, 139, 66, 31],⟨areaIndex (3,7,8),true,(24731/250000)⟩⟩, .regular ⟨.polynomial 66,[35, 132, 140, 134, 32],⟨areaIndex (4,7,8),true,(46939/500000)⟩⟩,
   .regular ⟨.polynomial 67,[141, 71, 15, 133, 33],⟨areaIndex (7,8,9),true,(115863/1000000)⟩⟩, .regular ⟨.polynomial 19,[48, 13, 144, 141, 101],⟨areaIndex (0,2,9),true,(25311/200000)⟩⟩,
   .regular ⟨.polynomial 68,[49, 22, 7, 23, 106],⟨areaIndex (1,5,9),true,(212273/1000000)⟩⟩, .regular ⟨.polynomial 69,[143, 23, 0, 15, 103],⟨areaIndex (2,5,9),true,(39587/250000)⟩⟩,
   .regular ⟨.polynomial 70,[17, 7, 16, 8, 144, 78, 104],⟨areaIndex (0,2,7),true,(137709/1000000)⟩⟩, .regular ⟨.polynomial 71,[116, 41, 55, 40, 25, 146, 36],⟨areaIndex (4,5,7),true,(261363/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[117, 42, 56, 41, 26, 147, 32],⟨areaIndex (0,8,9),true,(337227/1000000)⟩⟩, .regular ⟨.polynomial 22,[156, 140, 91, 11, 153, 143, 32],⟨areaIndex (1,3,7),true,(252787/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[121, 12, 1, 144, 151, 141, 47],⟨areaIndex (0,4,8),true,(3871/15625)⟩⟩, .regular ⟨.polynomial 23,[58, 145, 122, 11, 29, 142, 48],⟨areaIndex (4,5,8),true,(241577/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(241577/1000000)⟩, ⟨areaIndex (0,4,8),true,(3871/15625)⟩, ⟨areaIndex (1,3,7),true,(252787/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(337227/1000000)⟩, ⟨areaIndex (4,5,7),true,(261363/1000000)⟩, ⟨areaIndex (0,2,7),true,(137709/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(39587/250000)⟩, ⟨areaIndex (1,5,9),true,(212273/1000000)⟩, ⟨areaIndex (0,2,9),true,(25311/200000)⟩,
   ⟨areaIndex (7,8,9),true,(115863/1000000)⟩, ⟨areaIndex (4,7,8),true,(46939/500000)⟩, ⟨areaIndex (3,7,8),true,(24731/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[59, 146, 123, 12, 30, 143, 34],⟨areaIndex (1,7,9),true,(284673/1000000)⟩⟩, .regular ⟨.polynomial 73,[133, 23, 122, 68, 22, 141, 55],⟨areaIndex (3,7,9),true,(35719/250000)⟩⟩,
   .regular ⟨.polynomial 74,[148, 133, 145, 66, 147, 134, 31],⟨areaIndex (1,3,5),true,(447997/1000000)⟩⟩, .regular ⟨.polynomial 24,[148, 24, 126, 0, 34, 134, 112],⟨areaIndex (1,8,9),true,(167499/500000)⟩⟩,
   .regular ⟨.polynomial 75,[31, 132, 26, 160, 12, 98, 118],⟨areaIndex (2,3,8),true,(175929/1000000)⟩⟩, .regular ⟨.polynomial 27,[25, 128, 161, 36, 33, 138, 119],⟨areaIndex (1,3,8),true,(274277/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[16, 21, 157, 36, 7, 127, 46],⟨areaIndex (0,4,7),true,(233601/1000000)⟩⟩, .regular ⟨.polynomial 30,[23, 158, 162, 150, 172, 17, 113],⟨areaIndex (0,1,4),true,(111717/500000)⟩⟩,
   .regular ⟨.polynomial 31,[163, 17, 38, 159, 23, 18, 122],⟨areaIndex (5,7,8),true,(100031/1000000)⟩⟩, .regular ⟨.polynomial 77,[1, 130, 164, 8, 174, 69, 33],⟨areaIndex (1,4,5),true,(7641/31250)⟩⟩,
   .regular ⟨.polynomial 78,[172, 131, 36, 54, 171, 8, 65],⟨areaIndex (0,7,9),true,(147049/1000000)⟩⟩, .regular ⟨.polynomial 32,[25, 162, 154],⟨areaIndex (0,1,8),true,(178611/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(178611/500000)⟩, ⟨areaIndex (0,7,9),true,(147049/1000000)⟩, ⟨areaIndex (1,4,5),true,(7641/31250)⟩,
   ⟨areaIndex (5,7,8),true,(100031/1000000)⟩, ⟨areaIndex (0,1,4),true,(111717/500000)⟩, ⟨areaIndex (0,4,7),true,(233601/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(274277/1000000)⟩, ⟨areaIndex (2,3,8),true,(175929/1000000)⟩, ⟨areaIndex (1,8,9),true,(167499/500000)⟩,
   ⟨areaIndex (1,3,5),true,(447997/1000000)⟩, ⟨areaIndex (3,7,9),true,(35719/250000)⟩, ⟨areaIndex (1,7,9),true,(284673/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 79,[0, 53, 8],⟨areaIndex (0,1,9),true,(48033/250000)⟩⟩, .regular ⟨.polynomial 33,[18, 164, 149],⟨areaIndex (0,2,8),true,(323709/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[171, 165, 25],⟨areaIndex (0,3,8),true,(71231/250000)⟩⟩, .regular ⟨.polynomial 35,[166, 4, 24],⟨areaIndex (0,8,9),true,(44489/125000)⟩⟩,
   .regular ⟨.polynomial 37,[18, 28, 148],⟨areaIndex (1,3,5),true,(526719/1000000)⟩⟩, .regular ⟨.polynomial 81,[163, 160, 27],⟨areaIndex (1,4,8),true,(139939/500000)⟩⟩,
   .regular ⟨.polynomial 82,[0, 128, 141],⟨areaIndex (1,8,9),false,(521463/1000000)⟩⟩, .regular ⟨.polynomial 82,[1, 15, 142],⟨areaIndex (1,4,9),true,(176969/250000)⟩⟩,
   .regular ⟨.polynomial 83,[32, 163, 11],⟨areaIndex (1,5,8),true,(373963/1000000)⟩⟩, .regular ⟨.polynomial 84,[0, 17, 61],⟨areaIndex (1,5,9),true,(279547/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 161, 116],⟨areaIndex (2,3,4),true,(92527/250000)⟩⟩, .regular ⟨.polynomial 41,[117, 154, 23],⟨areaIndex (3,4,5),true,(108939/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(108939/250000)⟩, ⟨areaIndex (2,3,4),true,(92527/250000)⟩, ⟨areaIndex (1,5,9),true,(279547/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(373963/1000000)⟩, ⟨areaIndex (1,4,9),true,(176969/250000)⟩, ⟨areaIndex (1,8,9),false,(521463/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(139939/500000)⟩, ⟨areaIndex (1,3,5),true,(526719/1000000)⟩, ⟨areaIndex (0,8,9),true,(44489/125000)⟩,
   ⟨areaIndex (0,3,8),true,(71231/250000)⟩, ⟨areaIndex (0,2,8),true,(323709/1000000)⟩, ⟨areaIndex (0,1,9),true,(48033/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 43,[156, 22, 145],⟨areaIndex (3,5,9),true,(82219/250000)⟩⟩, .regular ⟨.polynomial 85,[29, 133, 146],⟨areaIndex (4,7,9),false,(207941/500000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 147, 35],⟨areaIndex (5,8,9),true,(154447/500000)⟩⟩, .support 86 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [53, 82] ⟨areaIndex (0,2,5),true,(5249/40000)⟩,
   .support 87 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [51, 82] ⟨areaIndex (1,2,5),true,(10853/100000)⟩, .regular ⟨.polynomial 49,[5],⟨areaIndex (2,3,5),false,(141061/250000)⟩⟩,
   .regular ⟨.polynomial 50,[7],⟨areaIndex (2,4,5),false,(157473/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[74, 174, 182, 45, 190, 180, 125],⟨areaIndex (3,4,7),true,(158307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[75, 175, 183, 46, 17, 26],⟨areaIndex (3,7,8),true,(12701/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[76, 176, 184, 47, 34, 15],⟨areaIndex (4,7,8),true,(9587/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[77, 177, 185, 48, 187, 14, 157],⟨areaIndex (4,7,9),true,(39241/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[78, 178, 186, 49, 19, 31],⟨areaIndex (7,8,9),true,(6277/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(6277/50000)⟩, ⟨areaIndex (4,7,9),true,(39241/125000)⟩, ⟨areaIndex (4,7,8),true,(9587/100000)⟩,
   ⟨areaIndex (3,7,8),true,(12701/125000)⟩, ⟨areaIndex (3,4,7),true,(158307/500000)⟩, ⟨areaIndex (2,4,5),false,(157473/250000)⟩,
   ⟨areaIndex (2,3,5),false,(141061/250000)⟩, ⟨areaIndex (1,2,5),true,(10853/100000)⟩, ⟨areaIndex (0,2,5),true,(5249/40000)⟩,
   ⟨areaIndex (5,8,9),true,(154447/500000)⟩, ⟨areaIndex (4,7,9),false,(207941/500000)⟩, ⟨areaIndex (3,5,9),true,(82219/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[151, 130, 37, 21, 44, 177, 58],⟨areaIndex (2,8,9),true,(46789/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[151, 2, 26, 30, 205, 60, 187],⟨areaIndex (1,2,7),true,(25769/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[152, 161, 22, 39, 30, 148],⟨areaIndex (1,4,8),false,(103651/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, true⟩,[80, 3, 28, 190, 157, 20],⟨areaIndex (1,7,9),false,(438601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[152, 8, 186, 42, 205, 66, 195],⟨areaIndex (0,5,7),true,(7147/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[153, 135, 23, 35, 206, 67, 196],⟨areaIndex (0,5,8),true,(7863/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[3, 8, 185, 188, 192, 64, 5],⟨areaIndex (2,7,9),true,(43593/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[153, 166, 39, 25, 162, 161],⟨areaIndex (0,1,8),false,(511789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[154, 167, 40, 26, 31, 158],⟨areaIndex (0,8,9),false,(493233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[155, 168, 41, 27, 35, 75],⟨areaIndex (4,5,8),true,(60917/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,5,9, true⟩,[156, 169, 42, 28, 24, 154],⟨areaIndex (5,8,9),false,(210019/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,7,9, true⟩,[157, 170, 43, 29, 46, 21],⟨areaIndex (7,8,9),false,(106443/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(106443/500000)⟩, ⟨areaIndex (5,8,9),false,(210019/500000)⟩, ⟨areaIndex (4,5,8),true,(60917/250000)⟩,
   ⟨areaIndex (0,8,9),false,(493233/1000000)⟩, ⟨areaIndex (0,1,8),false,(511789/1000000)⟩, ⟨areaIndex (2,7,9),true,(43593/250000)⟩,
   ⟨areaIndex (0,5,8),true,(7863/50000)⟩, ⟨areaIndex (0,5,7),true,(7147/62500)⟩, ⟨areaIndex (1,7,9),false,(438601/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(103651/250000)⟩, ⟨areaIndex (1,2,7),true,(25769/200000)⟩, ⟨areaIndex (2,8,9),true,(46789/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,3,9, true⟩,[156, 169, 13, 52, 181, 23],⟨areaIndex (3,7,9),true,(36317/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[157, 170, 14, 53, 157],⟨areaIndex (4,5,7),false,(363317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,4, false⟩,[158, 23, 173, 4, 205, 164],⟨areaIndex (0,4,8),false,(4097/10000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[159, 24, 174, 5, 74, 22, 201],⟨areaIndex (1,2,8),true,(180921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,1, false⟩,[5, 16, 173, 43, 217, 40, 39],⟨areaIndex (0,1,7),true,(175109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[6, 17, 174, 44, 25, 39, 61],⟨areaIndex (0,2,7),true,(85801/500000)⟩⟩,
   .regular ⟨.polynomial 88,[205, 20],⟨areaIndex (0,3,4),true,(17393/25000)⟩⟩, .regular ⟨.polynomial 89,[198, 22],⟨areaIndex (1,3,4),true,(350729/500000)⟩⟩,
   .regular ⟨.polynomial 51,[199, 20],⟨areaIndex (1,4,9),true,(72539/100000)⟩⟩, .regular ⟨.polynomial 0,[23, 48],⟨areaIndex (4,5,9),true,(702751/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[166, 24],⟨areaIndex (5,7,8),false,(6701/40000)⟩⟩, .regular ⟨.polynomial 52,[6, 210, 202],⟨areaIndex (0,1,8),true,(361109/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(361109/1000000)⟩, ⟨areaIndex (5,7,8),false,(6701/40000)⟩, ⟨areaIndex (4,5,9),true,(702751/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(72539/100000)⟩, ⟨areaIndex (1,3,4),true,(350729/500000)⟩, ⟨areaIndex (0,3,4),true,(17393/25000)⟩,
   ⟨areaIndex (0,2,7),true,(85801/500000)⟩, ⟨areaIndex (0,1,7),true,(175109/1000000)⟩, ⟨areaIndex (1,2,8),true,(180921/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(4097/10000)⟩, ⟨areaIndex (4,5,7),false,(363317/1000000)⟩, ⟨areaIndex (3,7,9),true,(36317/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 53,[6, 53, 200],⟨areaIndex (0,2,4),true,(498203/1000000)⟩⟩, .regular ⟨.polynomial 90,[7, 212, 197],⟨areaIndex (0,2,8),true,(178801/500000)⟩⟩,
   .regular ⟨.polynomial 54,[219, 21, 194],⟨areaIndex (0,3,5),true,(4693/15625)⟩⟩, .regular ⟨.polynomial 91,[220, 214, 30],⟨areaIndex (0,3,8),true,(35951/125000)⟩⟩,
   .regular ⟨.polynomial 92,[65, 48, 187],⟨areaIndex (0,4,9),true,(43541/62500)⟩⟩, .regular ⟨.polynomial 55,[216, 54, 29],⟨areaIndex (0,8,9),true,(365589/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[28, 212, 206],⟨areaIndex (1,2,4),true,(62969/200000)⟩⟩, .regular ⟨.polynomial 93,[213, 210, 33],⟨areaIndex (1,4,8),true,(28187/100000)⟩⟩,
   .regular ⟨.polynomial 2,[178, 0, 191],⟨areaIndex (1,8,9),false,(519471/1000000)⟩⟩, .regular ⟨.polynomial 57,[208, 32, 192],⟨areaIndex (2,4,9),true,(93289/250000)⟩⟩,
   .regular ⟨.polynomial 58,[202, 21, 191],⟨areaIndex (3,5,9),true,(82817/250000)⟩⟩, .regular ⟨.polynomial 94,[37, 194, 35],⟨areaIndex (4,7,9),true,(31441/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(31441/100000)⟩, ⟨areaIndex (3,5,9),true,(82817/250000)⟩, ⟨areaIndex (2,4,9),true,(93289/250000)⟩,
   ⟨areaIndex (1,8,9),false,(519471/1000000)⟩, ⟨areaIndex (1,4,8),true,(28187/100000)⟩, ⟨areaIndex (1,2,4),true,(62969/200000)⟩,
   ⟨areaIndex (0,8,9),true,(365589/1000000)⟩, ⟨areaIndex (0,4,9),true,(43541/62500)⟩, ⟨areaIndex (0,3,8),true,(35951/125000)⟩,
   ⟨areaIndex (0,3,5),true,(4693/15625)⟩, ⟨areaIndex (0,2,8),true,(178801/500000)⟩, ⟨areaIndex (0,2,4),true,(498203/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 95,[63, 193, 36],⟨areaIndex (5,8,9),true,(318571/1000000)⟩⟩, .regular ⟨.polynomial 96,[13, 91, 60, 9, 28],⟨areaIndex (0,1,3),true,(123443/500000)⟩⟩,
   .regular ⟨.polynomial 60,[7, 91, 224, 18, 184],⟨areaIndex (1,2,3),true,(59127/500000)⟩⟩, .regular ⟨.polynomial 62,[0, 4, 58, 216, 45],⟨areaIndex (1,3,9),true,(78121/500000)⟩⟩,
   .regular ⟨.polynomial 10,[68, 18, 231, 19, 190],⟨areaIndex (1,4,5),true,(51007/200000)⟩⟩, .regular ⟨.polynomial 11,[21, 200, 9, 210, 187],⟨areaIndex (3,4,8),true,(102253/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[50, 20, 233, 84, 47],⟨areaIndex (0,5,9),true,(84891/500000)⟩⟩, .regular ⟨.polynomial 98,[230, 78, 68, 222, 31],⟨areaIndex (0,1,7),true,(188599/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[48, 201, 212, 8, 30],⟨areaIndex (3,7,9),true,(80763/500000)⟩⟩, .regular ⟨.polynomial 99,[19, 224, 232, 29, 37],⟨areaIndex (2,7,8),true,(97857/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[22, 4, 18, 14, 31],⟨areaIndex (1,3,8),true,(287997/1000000)⟩⟩, .regular ⟨.polynomial 65,[19, 226, 234, 0, 39],⟨areaIndex (3,7,8),true,(26149/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(26149/250000)⟩, ⟨areaIndex (1,3,8),true,(287997/1000000)⟩, ⟨areaIndex (2,7,8),true,(97857/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(80763/500000)⟩, ⟨areaIndex (0,1,7),true,(188599/1000000)⟩, ⟨areaIndex (0,5,9),true,(84891/500000)⟩,
   ⟨areaIndex (3,4,8),true,(102253/1000000)⟩, ⟨areaIndex (1,4,5),true,(51007/200000)⟩, ⟨areaIndex (1,3,9),true,(78121/500000)⟩,
   ⟨areaIndex (1,2,3),true,(59127/500000)⟩, ⟨areaIndex (0,1,3),true,(123443/500000)⟩, ⟨areaIndex (5,8,9),true,(318571/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 66,[85, 227, 235, 16, 40],⟨areaIndex (4,7,8),true,(96239/1000000)⟩⟩, .regular ⟨.polynomial 101,[25, 208, 19, 17, 16],⟨areaIndex (0,4,8),true,(13151/50000)⟩⟩,
   .regular ⟨.polynomial 67,[237, 82, 20, 229, 42],⟨areaIndex (7,8,9),true,(127307/1000000)⟩⟩, .regular ⟨.polynomial 102,[23, 210, 1, 215, 42],⟨areaIndex (3,4,8),true,(103821/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[75, 18, 23, 238, 198],⟨areaIndex (0,2,9),true,(4769/31250)⟩⟩, .regular ⟨.polynomial 68,[76, 31, 10, 32, 203],⟨areaIndex (1,5,9),true,(146661/500000)⟩⟩,
   .regular ⟨.polynomial 69,[240, 32, 0, 20, 200],⟨areaIndex (2,5,9),true,(195463/1000000)⟩⟩, .regular ⟨.polynomial 103,[212, 31, 90, 49, 1, 242, 46],⟨areaIndex (1,5,7),true,(214157/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[213, 30, 49, 50, 1, 243, 47],⟨areaIndex (2,5,7),true,(159877/1000000)⟩⟩, .regular ⟨.polynomial 71,[214, 7, 21, 51, 35, 244, 48],⟨areaIndex (4,5,7),true,(141171/500000)⟩⟩,
   .regular ⟨.polynomial 71,[215, 8, 22, 52, 36, 245, 44],⟨areaIndex (0,8,9),true,(383303/1000000)⟩⟩, .regular ⟨.polynomial 22,[40, 238, 7, 15, 31, 241, 44],⟨areaIndex (1,3,7),true,(271003/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(271003/1000000)⟩, ⟨areaIndex (0,8,9),true,(383303/1000000)⟩, ⟨areaIndex (4,5,7),true,(141171/500000)⟩,
   ⟨areaIndex (2,5,7),true,(159877/1000000)⟩, ⟨areaIndex (1,5,7),true,(214157/1000000)⟩, ⟨areaIndex (2,5,9),true,(195463/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(146661/500000)⟩, ⟨areaIndex (0,2,9),true,(4769/31250)⟩, ⟨areaIndex (3,4,8),true,(103821/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(127307/1000000)⟩, ⟨areaIndex (0,4,8),true,(13151/50000)⟩, ⟨areaIndex (4,7,8),true,(96239/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 72,[219, 16, 1, 242, 31, 239, 56],⟨areaIndex (0,4,8),true,(134491/500000)⟩⟩, .regular ⟨.polynomial 23,[24, 243, 220, 5, 39, 240, 57],⟨areaIndex (4,5,8),true,(16373/62500)⟩⟩,
   .regular ⟨.polynomial 24,[30, 27, 221, 81, 41, 229, 207],⟨areaIndex (1,8,9),true,(179623/500000)⟩⟩, .regular ⟨.polynomial 105,[32, 18, 29, 3, 249, 67, 209],⟨areaIndex (2,3,7),true,(202861/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[39, 228, 30, 36, 11, 12, 214],⟨areaIndex (2,3,8),true,(192571/1000000)⟩⟩, .regular ⟨.polynomial 106,[242, 247, 25, 241, 251, 69, 75],⟨areaIndex (1,2,3),true,(126537/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[28, 225, 38, 45, 42, 235, 216],⟨areaIndex (1,3,8),true,(150633/500000)⟩⟩, .regular ⟨.polynomial 30,[26, 254, 258, 246, 268, 18, 44],⟨areaIndex (0,1,4),true,(123317/500000)⟩⟩,
   .regular ⟨.polynomial 31,[259, 17, 46, 255, 25, 19, 218],⟨areaIndex (5,7,8),true,(106267/1000000)⟩⟩, .regular ⟨.polynomial 78,[267, 226, 42, 62, 77, 24, 75],⟨areaIndex (0,7,9),true,(170781/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 257, 249],⟨areaIndex (0,1,8),true,(374599/1000000)⟩⟩, .regular ⟨.polynomial 79,[0, 62, 8],⟨areaIndex (0,1,9),true,(60153/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(60153/250000)⟩, ⟨areaIndex (0,1,8),true,(374599/1000000)⟩, ⟨areaIndex (0,7,9),true,(170781/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(106267/1000000)⟩, ⟨areaIndex (0,1,4),true,(123317/500000)⟩, ⟨areaIndex (1,3,8),true,(150633/500000)⟩,
   ⟨areaIndex (1,2,3),true,(126537/1000000)⟩, ⟨areaIndex (2,3,8),true,(192571/1000000)⟩, ⟨areaIndex (2,3,7),true,(202861/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(179623/500000)⟩, ⟨areaIndex (4,5,8),true,(16373/62500)⟩, ⟨areaIndex (0,4,8),true,(134491/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 33,[54, 259, 26],⟨areaIndex (0,2,8),true,(362459/1000000)⟩⟩, .regular ⟨.polynomial 80,[266, 260, 25],⟨areaIndex (0,3,8),true,(72649/250000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 15, 233],⟨areaIndex (0,4,9),true,(149057/200000)⟩⟩, .regular ⟨.polynomial 35,[262, 5, 24],⟨areaIndex (0,8,9),true,(24443/62500)⟩⟩,
   .regular ⟨.polynomial 37,[16, 20, 244],⟨areaIndex (1,3,5),true,(7227/12500)⟩⟩, .regular ⟨.polynomial 81,[259, 256, 28],⟨areaIndex (1,4,8),true,(282239/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[0, 15, 237],⟨areaIndex (1,4,9),true,(146897/200000)⟩⟩, .regular ⟨.polynomial 83,[23, 258, 10],⟨areaIndex (1,5,8),true,(25839/62500)⟩⟩,
   .regular ⟨.polynomial 84,[0, 17, 69],⟨areaIndex (1,5,9),true,(44079/125000)⟩⟩, .regular ⟨.polynomial 38,[16, 256, 29],⟨areaIndex (2,3,4),true,(24337/62500)⟩⟩,
   .regular ⟨.polynomial 107,[18, 25, 250],⟨areaIndex (2,3,5),true,(227869/500000)⟩⟩, .regular ⟨.polynomial 39,[259, 26, 25],⟨areaIndex (2,4,5),true,(535219/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(535219/1000000)⟩, ⟨areaIndex (2,3,5),true,(227869/500000)⟩, ⟨areaIndex (2,3,4),true,(24337/62500)⟩,
   ⟨areaIndex (1,5,9),true,(44079/125000)⟩, ⟨areaIndex (1,5,8),true,(25839/62500)⟩, ⟨areaIndex (1,4,9),true,(146897/200000)⟩,
   ⟨areaIndex (1,4,8),true,(282239/1000000)⟩, ⟨areaIndex (1,3,5),true,(7227/12500)⟩, ⟨areaIndex (0,8,9),true,(24443/62500)⟩,
   ⟨areaIndex (0,4,9),true,(149057/200000)⟩, ⟨areaIndex (0,3,8),true,(72649/250000)⟩, ⟨areaIndex (0,2,8),true,(362459/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 41,[32, 251, 22],⟨areaIndex (3,4,5),true,(458789/1000000)⟩⟩, .regular ⟨.polynomial 43,[253, 40, 242],⟨areaIndex (3,5,9),true,(173763/500000)⟩⟩,
   .support 86 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [59, 92] ⟨areaIndex (0,2,5),true,(13469/100000)⟩, .regular ⟨.polynomial 49,[2],⟨areaIndex (2,3,5),false,(541211/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[5],⟨areaIndex (3,4,5),false,(272131/500000)⟩⟩, .regular ⟨.polynomial 50,[7],⟨areaIndex (2,4,5),false,(38163/62500)⟩⟩,
   .regular ⟨.polynomial 50,[6],⟨areaIndex (2,3,4),false,(464781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,8, false⟩,[83, 270, 278, 47, 18, 75],⟨areaIndex (2,7,8),true,(4937/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[84, 271, 279, 48, 18, 25],⟨areaIndex (3,7,8),true,(2151/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[85, 272, 280, 49, 32, 15],⟨areaIndex (4,7,8),true,(20033/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[86, 273, 281, 50, 19, 15, 253],⟨areaIndex (4,7,9),true,(164049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[246, 43, 34, 21, 23, 55, 16],⟨areaIndex (1,8,9),true,(72901/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(72901/200000)⟩, ⟨areaIndex (4,7,9),true,(164049/500000)⟩, ⟨areaIndex (4,7,8),true,(20033/200000)⟩,
   ⟨areaIndex (3,7,8),true,(2151/20000)⟩, ⟨areaIndex (2,7,8),true,(4937/50000)⟩, ⟨areaIndex (2,3,4),false,(464781/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(38163/62500)⟩, ⟨areaIndex (3,4,5),false,(272131/500000)⟩, ⟨areaIndex (2,3,5),false,(541211/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(13469/100000)⟩, ⟨areaIndex (3,5,9),true,(173763/500000)⟩, ⟨areaIndex (3,4,5),true,(458789/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[247, 44, 35, 22, 43, 273, 62],⟨areaIndex (2,8,9),true,(196193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[247, 256, 21, 36, 29, 243],⟨areaIndex (1,4,8),false,(376411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[0, 4, 277, 280, 32, 16, 33],⟨areaIndex (2,3,7),true,(41559/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[1, 5, 278, 281, 285, 65, 2],⟨areaIndex (2,7,9),true,(93857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[246, 259, 4, 22, 28, 250],⟨areaIndex (0,8,9),false,(121467/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,5, false⟩,[247, 260, 5, 23, 24, 12, 15],⟨areaIndex (3,5,8),false,(2283/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,5,9, true⟩,[248, 261, 6, 24, 21, 246],⟨areaIndex (5,8,9),false,(102601/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[12, 51, 278, 38, 12],⟨areaIndex (2,3,8),false,(6699/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,8, true⟩,[16, 272, 47, 5, 0, 2],⟨areaIndex (3,7,8),false,(142021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 47, 48, 281, 14, 16],⟨areaIndex (3,4,7),false,(73001/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[0, 12, 13, 54, 283, 72, 6],⟨areaIndex (2,8,9),true,(202489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,5,7, false⟩,[1, 13, 14, 55, 275, 49],⟨areaIndex (5,7,8),true,(54357/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(54357/500000)⟩, ⟨areaIndex (2,8,9),true,(202489/1000000)⟩, ⟨areaIndex (3,4,7),false,(73001/200000)⟩,
   ⟨areaIndex (3,7,8),false,(142021/1000000)⟩, ⟨areaIndex (2,3,8),false,(6699/25000)⟩, ⟨areaIndex (5,8,9),false,(102601/250000)⟩,
   ⟨areaIndex (3,5,8),false,(2283/15625)⟩, ⟨areaIndex (0,8,9),false,(121467/250000)⟩, ⟨areaIndex (2,7,9),true,(93857/500000)⟩,
   ⟨areaIndex (2,3,7),true,(41559/200000)⟩, ⟨areaIndex (1,4,8),false,(376411/1000000)⟩, ⟨areaIndex (2,8,9),true,(196193/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,5,9, false⟩,[2, 14, 15, 56, 22, 86, 265],⟨areaIndex (5,8,9),true,(21407/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,7,9, false⟩,[3, 15, 16, 57, 64, 14],⟨areaIndex (7,8,9),true,(141001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[254, 267, 15, 52, 254],⟨areaIndex (4,5,7),false,(349147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,4, false⟩,[255, 2, 270, 49, 302, 261],⟨areaIndex (0,4,8),false,(92821/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,1, false⟩,[9, 2, 269, 4, 313, 41, 40],⟨areaIndex (0,1,7),true,(195913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[10, 3, 270, 5, 26, 40, 60],⟨areaIndex (0,2,7),true,(3821/20000)⟩⟩,
   .regular ⟨.polynomial 0,[20, 6],⟨areaIndex (4,5,9),true,(715729/1000000)⟩⟩, .regular ⟨.polynomial 52,[2, 302, 294],⟨areaIndex (0,1,8),true,(381913/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[2, 303, 24],⟨areaIndex (0,2,8),true,(38279/100000)⟩⟩, .regular ⟨.polynomial 91,[310, 304, 24],⟨areaIndex (0,3,8),true,(5871/20000)⟩⟩,
   .regular ⟨.polynomial 55,[305, 48, 8],⟨areaIndex (0,8,9),true,(202391/500000)⟩⟩, .regular ⟨.polynomial 93,[301, 298, 25],⟨areaIndex (1,4,8),true,(57233/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(57233/200000)⟩, ⟨areaIndex (0,8,9),true,(202391/500000)⟩, ⟨areaIndex (0,3,8),true,(5871/20000)⟩,
   ⟨areaIndex (0,2,8),true,(38279/100000)⟩, ⟨areaIndex (0,1,8),true,(381913/1000000)⟩, ⟨areaIndex (4,5,9),true,(715729/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(3821/20000)⟩, ⟨areaIndex (0,1,7),true,(195913/1000000)⟩, ⟨areaIndex (0,4,8),false,(92821/250000)⟩,
   ⟨areaIndex (4,5,7),false,(349147/1000000)⟩, ⟨areaIndex (7,8,9),true,(141001/1000000)⟩, ⟨areaIndex (5,8,9),true,(21407/62500)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 2,[266, 0, 279],⟨areaIndex (1,8,9),false,(64397/125000)⟩⟩, .regular ⟨.polynomial 57,[296, 14, 280],⟨areaIndex (2,4,9),true,(388489/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[28, 281, 12],⟨areaIndex (4,7,9),true,(167083/500000)⟩⟩, .regular ⟨.polynomial 100,[7, 71, 5, 3, 11],⟨areaIndex (1,3,8),true,(66609/200000)⟩⟩,
   .regular ⟨.polynomial 65,[6, 303, 311, 0, 19],⟨areaIndex (0,1,8),true,(205157/500000)⟩⟩, .regular ⟨.polynomial 101,[0, 284, 6, 5, 4],⟨areaIndex (0,4,8),true,(149457/500000)⟩⟩,
   .regular ⟨.polynomial 108,[35, 25, 4, 8, 303, 0, 9],⟨areaIndex (3,4,9),false,(54849/250000)⟩⟩, .regular ⟨.polynomial 109,[12, 9, 41, 1, 38, 26, 0],⟨areaIndex (0,5,8),true,(28227/125000)⟩⟩,
   .regular ⟨.polynomial 71,[285, 2, 5, 0, 13, 315, 27],⟨areaIndex (4,5,7),true,(174761/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(174761/500000)⟩, ⟨areaIndex (0,5,8),true,(28227/125000)⟩, ⟨areaIndex (3,4,9),false,(54849/250000)⟩,
   ⟨areaIndex (0,4,8),true,(149457/500000)⟩, ⟨areaIndex (0,1,8),true,(205157/500000)⟩, ⟨areaIndex (1,3,8),true,(66609/200000)⟩,
   ⟨areaIndex (4,7,9),true,(167083/500000)⟩, ⟨areaIndex (2,4,9),true,(388489/1000000)⟩, ⟨areaIndex (1,8,9),false,(64397/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 18)
    (index := areaIndex (4,5,7)) (low := (174761/500000))
    (high := (349147/1000000)) hb23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmpmStage0
