module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmpmpppmpL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmplStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(661487/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(123409/250000)), ((57297/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((90879/500000),(12362/15625)), ((21133/200000),(645551/1000000)), ((272379/1000000),(852991/1000000)), ((71/100),(1)), ((119863/1000000),(142589/250000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(177181550817/250000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,5,6),false,(8950932424778842813/10252707804583000000)⟩,
   ⟨areaIndex (2,5,9),false,(52510777/62500000)⟩, ⟨areaIndex (2,4,9),false,(38994432729/50000000000)⟩, ⟨areaIndex (2,4,5),false,(87969269523/125000000000)⟩,
   ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,4,5),false,(68218950363/125000000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,1,9),false,(130370981791/200000000000)⟩,
   ⟨areaIndex (0,1,4),false,(578323662277/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(806304561641/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (177181550817/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,6) true false
      [((-1),[7]), ((-1),[5, 6]), ((1),[5]), ((1),[3, 6])] (8950932424778842813/10252707804583000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (52510777/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (38994432729/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (87969269523/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (68218950363/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (130370981791/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (578323662277/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (806304561641/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,0,2,3,6⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 1 2 3 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 4 2 5 8 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (0,1,3,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,3,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,4,7,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,5,8,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,5,8,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (4,5,7,9)

def clause14 : Clause := [(relation14.index facts false).getD []]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((-1),[(0,4,9),(0,1,4)]), ((20164/15625),[(0,4,9)]), ((-20164/15625),[(1,4,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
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
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation18 : Relation := .fan (0,1,3) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,1,4) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,3,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,5,9) 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (1,3,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,3,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,5,7) 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (4,5,9) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,5,7) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 58, 18],⟨areaIndex (0,7,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[62, 57, 61, 58, 11],⟨areaIndex (0,8,9),true,(106603/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[65, 45, 64, 46, 15],⟨areaIndex (3,5,7),true,(56113/500000)⟩⟩, .regular ⟨.polynomial 3,[66, 33, 58, 40, 5],⟨areaIndex (0,2,5),true,(103649/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 19, 32, 27, 7],⟨areaIndex (3,5,8),true,(53851/500000)⟩⟩, .regular ⟨.polynomial 5,[63, 21, 59, 23, 4],⟨areaIndex (4,5,7),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 22, 58, 24, 6],⟨areaIndex (0,7,9),true,(63839/500000)⟩⟩, .regular ⟨.polynomial 7,[4, 74, 36, 73, 43, 71, 14],⟨areaIndex (0,1,7),true,(251/2500)⟩⟩,
   .regular ⟨.polynomial 8,[36, 47, 23, 58, 35, 48, 16],⟨areaIndex (2,8,9),true,(22187/200000)⟩⟩, .regular ⟨.polynomial 9,[1, 71, 52],⟨areaIndex (0,1,3),true,(179/625)⟩⟩,
   .regular ⟨.polynomial 10,[71, 63, 5],⟨areaIndex (0,3,5),true,(146851/500000)⟩⟩, .regular ⟨.polynomial 11,[20, 4, 29],⟨areaIndex (0,4,7),false,(659459/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(659459/1000000)⟩, ⟨areaIndex (0,3,5),true,(146851/500000)⟩, ⟨areaIndex (0,1,3),true,(179/625)⟩,
   ⟨areaIndex (2,8,9),true,(22187/200000)⟩, ⟨areaIndex (0,1,7),true,(251/2500)⟩, ⟨areaIndex (0,7,9),true,(63839/500000)⟩,
   ⟨areaIndex (4,5,7),true,(51063/500000)⟩, ⟨areaIndex (3,5,8),true,(53851/500000)⟩, ⟨areaIndex (0,2,5),true,(103649/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(56113/500000)⟩, ⟨areaIndex (0,8,9),true,(106603/1000000)⟩, ⟨areaIndex (0,7,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65, 10, 27],⟨areaIndex (0,5,9),true,(292603/1000000)⟩⟩, .regular ⟨.polynomial 13,[41, 4, 28],⟨areaIndex (2,5,9),true,(59387/200000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 32, 30],⟨areaIndex (4,5,9),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 15,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 15,[53],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 16,[51],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[31, 61, 80, 10, 14, 67, 2],⟨areaIndex (2,5,7),false,(67509/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[32, 62, 81, 11, 8, 63],⟨areaIndex (3,5,7),true,(56961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[8, 39, 71, 77, 76, 13],⟨areaIndex (0,8,9),true,(28969/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[29, 41, 59, 61, 68, 54, 50],⟨areaIndex (2,7,8),true,(24939/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[30, 42, 60, 62, 67, 53, 8],⟨areaIndex (2,8,9),true,(159447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[5, 48, 56, 59, 69, 65, 63],⟨areaIndex (1,7,8),true,(116991/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(116991/1000000)⟩, ⟨areaIndex (2,8,9),true,(159447/1000000)⟩, ⟨areaIndex (2,7,8),true,(24939/200000)⟩,
   ⟨areaIndex (0,8,9),true,(28969/250000)⟩, ⟨areaIndex (3,5,7),true,(56961/500000)⟩, ⟨areaIndex (2,5,7),false,(67509/100000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (4,5,9),true,(144063/500000)⟩, ⟨areaIndex (2,5,9),true,(59387/200000)⟩, ⟨areaIndex (0,5,9),true,(292603/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 4, 53, 60, 91, 14, 88],⟨areaIndex (0,1,7),true,(152491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[30, 45, 53, 57, 92, 90, 89],⟨areaIndex (0,1,8),true,(117579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 43, 4, 54, 63, 6],⟨areaIndex (3,5,8),true,(55649/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[30, 42, 4, 55, 33, 28],⟨areaIndex (3,8,9),false,(137719/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[0, 42, 49, 50, 54, 48, 13],⟨areaIndex (4,5,7),true,(119353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[29, 45, 47, 0, 88, 38],⟨areaIndex (0,4,7),false,(159237/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[30, 46, 48, 1, 86, 17],⟨areaIndex (0,7,9),true,(129463/1000000)⟩⟩, .support 17 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [87, 43] ⟨areaIndex (1,4,9),true,(38299/100000)⟩,
   .regular ⟨.polynomial 18,[7, 94, 75],⟨areaIndex (0,1,3),true,(338491/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 90, 73],⟨areaIndex (0,1,4),true,(303579/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[95, 87, 7],⟨areaIndex (0,3,5),true,(148649/500000)⟩⟩, .regular ⟨.polynomial 21,[88, 14, 50],⟨areaIndex (0,5,9),true,(75469/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(75469/250000)⟩, ⟨areaIndex (0,3,5),true,(148649/500000)⟩, ⟨areaIndex (0,1,4),true,(303579/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(338491/1000000)⟩, ⟨areaIndex (1,4,9),true,(38299/100000)⟩, ⟨areaIndex (0,7,9),true,(129463/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(159237/250000)⟩, ⟨areaIndex (4,5,7),true,(119353/1000000)⟩, ⟨areaIndex (3,8,9),false,(137719/200000)⟩,
   ⟨areaIndex (3,5,8),true,(55649/500000)⟩, ⟨areaIndex (0,1,8),true,(117579/1000000)⟩, ⟨areaIndex (0,1,7),true,(152491/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[79, 12, 58],⟨areaIndex (1,3,8),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 23,[73, 15, 59],⟨areaIndex (2,3,8),true,(62139/200000)⟩⟩,
   .regular ⟨.polynomial 24,[66, 16, 55],⟨areaIndex (2,5,7),true,(62139/200000)⟩⟩, .regular ⟨.polynomial 25,[10, 57, 55],⟨areaIndex (4,5,9),true,(305353/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[97, 9, 96, 91, 10],⟨areaIndex (0,8,9),true,(15029/125000)⟩⟩, .regular ⟨.polynomial 27,[108, 9, 7, 86, 52],⟨areaIndex (1,2,4),true,(3061/31250)⟩⟩,
   .regular ⟨.polynomial 2,[7, 85, 104, 86, 55],⟨areaIndex (3,5,7),true,(114337/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 73, 98, 80, 45],⟨areaIndex (0,2,5),true,(52799/500000)⟩⟩,
   .regular ⟨.polynomial 28,[81, 61, 72, 1, 25],⟨areaIndex (3,5,8),true,(27839/250000)⟩⟩, .regular ⟨.polynomial 6,[101, 61, 9, 63, 45],⟨areaIndex (0,7,9),true,(3267/25000)⟩⟩,
   .regular ⟨.polynomial 10,[107, 99, 1],⟨areaIndex (0,3,5),true,(74339/250000)⟩⟩, .regular ⟨.polynomial 12,[100, 6, 62],⟨areaIndex (0,5,9),true,(38279/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(38279/125000)⟩, ⟨areaIndex (0,3,5),true,(74339/250000)⟩, ⟨areaIndex (0,7,9),true,(3267/25000)⟩,
   ⟨areaIndex (3,5,8),true,(27839/250000)⟩, ⟨areaIndex (0,2,5),true,(52799/500000)⟩, ⟨areaIndex (3,5,7),true,(114337/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(3061/31250)⟩, ⟨areaIndex (0,8,9),true,(15029/125000)⟩, ⟨areaIndex (4,5,9),true,(305353/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(62139/200000)⟩, ⟨areaIndex (2,3,8),true,(62139/200000)⟩, ⟨areaIndex (1,3,8),true,(302991/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[61, 91, 110, 23, 4, 97, 32],⟨areaIndex (2,5,7),false,(134973/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[62, 92, 111, 24, 2, 93],⟨areaIndex (3,5,7),true,(14293/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[20, 69, 101, 107, 106, 4],⟨areaIndex (0,8,9),true,(12041/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[21, 70, 102, 108, 118, 9, 98],⟨areaIndex (1,2,8),true,(93723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[61, 70, 6, 110, 119, 10, 97],⟨areaIndex (1,2,7),true,(18747/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[61, 73, 91, 93, 0, 86, 14],⟨areaIndex (2,7,8),true,(65111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[36, 79, 87, 90, 2, 17, 94],⟨areaIndex (1,7,8),true,(120179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[39, 5, 16, 91, 122, 22, 119],⟨areaIndex (0,1,7),true,(177093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[40, 11, 84, 18, 60, 80, 56],⟨areaIndex (4,8,9),false,(66601/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[62, 77, 85, 89, 124, 23, 121],⟨areaIndex (0,1,8),true,(120827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 75, 4, 86, 95, 8],⟨areaIndex (3,5,8),true,(55697/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[31, 73, 80, 81, 85, 79, 19],⟨areaIndex (4,5,7),true,(121679/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(121679/1000000)⟩, ⟨areaIndex (3,5,8),true,(55697/500000)⟩, ⟨areaIndex (0,1,8),true,(120827/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(66601/100000)⟩, ⟨areaIndex (0,1,7),true,(177093/1000000)⟩, ⟨areaIndex (1,7,8),true,(120179/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(65111/500000)⟩, ⟨areaIndex (1,2,7),true,(18747/200000)⟩, ⟨areaIndex (1,2,8),true,(93723/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(12041/100000)⟩, ⟨areaIndex (3,5,7),true,(14293/125000)⟩, ⟨areaIndex (2,5,7),false,(134973/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[60, 76, 78, 0, 116, 12],⟨areaIndex (0,7,9),true,(131251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 75, 79, 80, 19, 9, 106],⟨areaIndex (1,2,7),true,(2931/31250)⟩⟩,
   .regular ⟨.polynomial 18,[6, 124, 105],⟨areaIndex (0,1,3),true,(363093/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 120, 103],⟨areaIndex (0,1,4),true,(306827/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[125, 117, 5],⟨areaIndex (0,3,5),true,(148697/500000)⟩⟩, .regular ⟨.polynomial 21,[118, 14, 80],⟨areaIndex (0,5,9),true,(30641/100000)⟩⟩,
   .regular ⟨.polynomial 22,[109, 11, 88],⟨areaIndex (1,3,8),true,(306179/1000000)⟩⟩, .regular ⟨.polynomial 23,[103, 13, 89],⟨areaIndex (2,3,8),true,(158111/500000)⟩⟩,
   .regular ⟨.polynomial 24,[96, 14, 85],⟨areaIndex (2,5,7),true,(158111/500000)⟩⟩, .regular ⟨.polynomial 25,[9, 87, 85],⟨areaIndex (4,5,9),true,(307679/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[127, 9, 126, 121, 40],⟨areaIndex (0,8,9),true,(120493/1000000)⟩⟩, .regular ⟨.polynomial 27,[138, 39, 7, 116, 82],⟨areaIndex (1,2,4),true,(6151/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(6151/62500)⟩, ⟨areaIndex (0,8,9),true,(120493/1000000)⟩, ⟨areaIndex (4,5,9),true,(307679/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(158111/500000)⟩, ⟨areaIndex (2,3,8),true,(158111/500000)⟩, ⟨areaIndex (1,3,8),true,(306179/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(30641/100000)⟩, ⟨areaIndex (0,3,5),true,(148697/500000)⟩, ⟨areaIndex (0,1,4),true,(306827/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(363093/1000000)⟩, ⟨areaIndex (1,2,7),true,(2931/31250)⟩, ⟨areaIndex (0,7,9),true,(131251/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 2,[7, 115, 134, 116, 85],⟨areaIndex (3,5,7),true,(28587/250000)⟩⟩, .regular ⟨.polynomial 6,[129, 89, 7, 91, 73],⟨areaIndex (0,7,9),true,(5251/40000)⟩⟩,
   .regular ⟨.polynomial 12,[127, 3, 89],⟨areaIndex (0,5,9),true,(306493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[45, 94, 126, 132, 142, 3, 13],⟨areaIndex (1,2,8),true,(46953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[85, 94, 2, 134, 143, 4, 121],⟨areaIndex (1,2,7),true,(93807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[85, 97, 115, 117, 0, 110, 8],⟨areaIndex (2,7,8),true,(16397/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[60, 103, 111, 114, 2, 11, 118],⟨areaIndex (1,7,8),true,(60307/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[63, 6, 10, 115, 146, 16, 143],⟨areaIndex (0,1,7),true,(93583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[64, 21, 108, 12, 84, 104, 80],⟨areaIndex (4,8,9),false,(83197/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[86, 101, 109, 113, 148, 17, 145],⟨areaIndex (0,1,8),true,(15157/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[54, 96, 103, 104, 108, 102, 12],⟨areaIndex (4,5,7),true,(60997/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[83, 99, 101, 0, 139, 8],⟨areaIndex (0,7,9),true,(65643/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(65643/500000)⟩, ⟨areaIndex (4,5,7),true,(60997/500000)⟩, ⟨areaIndex (0,1,8),true,(15157/125000)⟩,
   ⟨areaIndex (4,8,9),false,(83197/125000)⟩, ⟨areaIndex (0,1,7),true,(93583/500000)⟩, ⟨areaIndex (1,7,8),true,(60307/500000)⟩,
   ⟨areaIndex (2,7,8),true,(16397/125000)⟩, ⟨areaIndex (1,2,7),true,(93807/1000000)⟩, ⟨areaIndex (1,2,8),true,(46953/500000)⟩,
   ⟨areaIndex (0,5,9),true,(306493/1000000)⟩, ⟨areaIndex (0,7,9),true,(5251/40000)⟩, ⟨areaIndex (3,5,7),true,(28587/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[3, 98, 102, 103, 12, 8, 129],⟨areaIndex (1,2,7),true,(93883/1000000)⟩⟩, .regular ⟨.polynomial 18,[5, 147, 128],⟨areaIndex (0,1,3),true,(186583/500000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 143, 126],⟨areaIndex (0,1,4),true,(38407/125000)⟩⟩, .regular ⟨.polynomial 29,[149, 3, 108],⟨areaIndex (0,3,9),true,(158643/500000)⟩⟩,
   .regular ⟨.polynomial 22,[131, 9, 110],⟨areaIndex (1,3,8),true,(153307/500000)⟩⟩, .regular ⟨.polynomial 23,[125, 11, 111],⟨areaIndex (2,3,8),true,(39647/125000)⟩⟩,
   .regular ⟨.polynomial 24,[118, 12, 107],⟨areaIndex (2,5,7),true,(39647/125000)⟩⟩, .regular ⟨.polynomial 27,[158, 59, 4, 136, 102],⟨areaIndex (1,2,4),true,(98477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[62, 111, 143, 149, 159, 0, 7],⟨areaIndex (1,2,8),true,(11741/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[101, 113, 131, 133, 8, 126, 2],⟨areaIndex (2,7,8),true,(131351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[76, 119, 127, 130, 1, 5, 134],⟨areaIndex (1,7,8),true,(120673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[79, 22, 4, 131, 162, 9, 159],⟨areaIndex (0,1,7),true,(190973/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(190973/1000000)⟩, ⟨areaIndex (1,7,8),true,(120673/1000000)⟩, ⟨areaIndex (2,7,8),true,(131351/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(11741/125000)⟩, ⟨areaIndex (1,2,4),true,(98477/1000000)⟩, ⟨areaIndex (2,5,7),true,(39647/125000)⟩,
   ⟨areaIndex (2,3,8),true,(39647/125000)⟩, ⟨areaIndex (1,3,8),true,(153307/500000)⟩, ⟨areaIndex (0,3,9),true,(158643/500000)⟩,
   ⟨areaIndex (0,1,4),true,(38407/125000)⟩, ⟨areaIndex (0,1,3),true,(186583/500000)⟩, ⟨areaIndex (1,2,7),true,(93883/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[80, 37, 124, 6, 163, 10, 160],⟨areaIndex (0,1,8),true,(121727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[81, 38, 125, 7, 101, 121, 97],⟨areaIndex (4,8,9),false,(665501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[0, 112, 116, 117, 6, 5, 143],⟨areaIndex (1,2,7),true,(18779/200000)⟩⟩, .regular ⟨.polynomial 18,[3, 161, 142],⟨areaIndex (0,1,3),true,(376973/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 157, 140],⟨areaIndex (0,1,4),true,(307727/1000000)⟩⟩, .regular ⟨.polynomial 22,[144, 6, 123],⟨areaIndex (1,3,8),true,(306673/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[138, 8, 124],⟨areaIndex (2,3,8),true,(317351/1000000)⟩⟩, .regular ⟨.polynomial 24,[131, 9, 120],⟨areaIndex (2,5,7),true,(317351/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[171, 72, 3, 149, 115],⟨areaIndex (1,2,4),true,(6159/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[75, 124, 156, 162, 172, 0, 6],⟨areaIndex (1,2,8),true,(4697/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[114, 126, 144, 146, 7, 139, 2],⟨areaIndex (2,7,8),true,(131383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[89, 132, 140, 143, 1, 5, 147],⟨areaIndex (1,7,8),true,(60341/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(60341/500000)⟩, ⟨areaIndex (2,7,8),true,(131383/1000000)⟩, ⟨areaIndex (1,2,8),true,(4697/50000)⟩,
   ⟨areaIndex (1,2,4),true,(6159/62500)⟩, ⟨areaIndex (2,5,7),true,(317351/1000000)⟩, ⟨areaIndex (2,3,8),true,(317351/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(306673/1000000)⟩, ⟨areaIndex (0,1,4),true,(307727/1000000)⟩, ⟨areaIndex (0,1,3),true,(376973/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(18779/200000)⟩, ⟨areaIndex (4,8,9),false,(665501/1000000)⟩, ⟨areaIndex (0,1,8),true,(121727/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[92, 35, 4, 144, 175, 8, 172],⟨areaIndex (0,1,7),true,(192359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[93, 50, 137, 6, 176, 9, 173],⟨areaIndex (0,1,8),true,(122117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[94, 51, 138, 7, 114, 134, 110],⟨areaIndex (4,8,9),false,(41593/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[0, 125, 129, 130, 6, 5, 156],⟨areaIndex (1,2,7),true,(46953/500000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 174, 155],⟨areaIndex (0,1,3),true,(378359/1000000)⟩⟩, .regular ⟨.polynomial 19,[3, 170, 153],⟨areaIndex (0,1,4),true,(308117/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[157, 6, 136],⟨areaIndex (1,3,8),true,(153341/500000)⟩⟩, .regular ⟨.polynomial 23,[151, 8, 137],⟨areaIndex (2,3,8),true,(317383/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[144, 9, 133],⟨areaIndex (2,5,7),true,(317383/1000000)⟩⟩, .regular ⟨.polynomial 27,[184, 85, 3, 162, 128],⟨areaIndex (1,2,4),true,(493/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[88, 137, 169, 175, 185, 0, 6],⟨areaIndex (1,2,8),true,(93949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[127, 139, 157, 159, 7, 152, 2],⟨areaIndex (2,7,8),true,(13139/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(13139/100000)⟩, ⟨areaIndex (1,2,8),true,(93949/1000000)⟩, ⟨areaIndex (1,2,4),true,(493/5000)⟩,
   ⟨areaIndex (2,5,7),true,(317383/1000000)⟩, ⟨areaIndex (2,3,8),true,(317383/1000000)⟩, ⟨areaIndex (1,3,8),true,(153341/500000)⟩,
   ⟨areaIndex (0,1,4),true,(308117/1000000)⟩, ⟨areaIndex (0,1,3),true,(378359/1000000)⟩, ⟨areaIndex (1,2,7),true,(46953/500000)⟩,
   ⟨areaIndex (4,8,9),false,(41593/62500)⟩, ⟨areaIndex (0,1,8),true,(122117/1000000)⟩, ⟨areaIndex (0,1,7),true,(192359/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[102, 145, 153, 156, 1, 5, 160],⟨areaIndex (1,7,8),true,(30171/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[105, 48, 4, 157, 188, 8, 185],⟨areaIndex (0,1,7),true,(96427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[106, 63, 150, 6, 189, 9, 186],⟨areaIndex (0,1,8),true,(122259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[107, 64, 151, 7, 127, 147, 123],⟨areaIndex (4,8,9),false,(133097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[0, 138, 142, 143, 6, 5, 169],⟨areaIndex (1,2,7),true,(18783/200000)⟩⟩, .regular ⟨.polynomial 18,[3, 187, 168],⟨areaIndex (0,1,3),true,(189427/500000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 183, 166],⟨areaIndex (0,1,4),true,(308259/1000000)⟩⟩, .regular ⟨.polynomial 22,[170, 6, 149],⟨areaIndex (1,3,8),true,(76671/250000)⟩⟩,
   .regular ⟨.polynomial 23,[164, 8, 150],⟨areaIndex (2,3,8),true,(31739/100000)⟩⟩, .regular ⟨.polynomial 24,[157, 9, 146],⟨areaIndex (2,5,7),true,(31739/100000)⟩⟩,
   .regular ⟨.polynomial 27,[197, 98, 3, 175, 141],⟨areaIndex (1,2,4),true,(4931/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[101, 150, 182, 188, 198, 0, 6],⟨areaIndex (1,2,8),true,(46977/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(46977/500000)⟩, ⟨areaIndex (1,2,4),true,(4931/50000)⟩, ⟨areaIndex (2,5,7),true,(31739/100000)⟩,
   ⟨areaIndex (2,3,8),true,(31739/100000)⟩, ⟨areaIndex (1,3,8),true,(76671/250000)⟩, ⟨areaIndex (0,1,4),true,(308259/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(189427/500000)⟩, ⟨areaIndex (1,2,7),true,(18783/200000)⟩, ⟨areaIndex (4,8,9),false,(133097/200000)⟩,
   ⟨areaIndex (0,1,8),true,(122259/1000000)⟩, ⟨areaIndex (0,1,7),true,(96427/500000)⟩, ⟨areaIndex (1,7,8),true,(30171/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[140, 152, 170, 172, 7, 165, 2],⟨areaIndex (2,7,8),true,(131393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[115, 158, 166, 169, 1, 5, 173],⟨areaIndex (1,7,8),true,(24137/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[118, 61, 4, 170, 201, 8, 198],⟨areaIndex (0,1,7),true,(193029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[119, 76, 163, 6, 202, 9, 199],⟨areaIndex (0,1,8),true,(12231/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[12, 150, 154, 155, 5, 4, 181],⟨areaIndex (1,2,7),true,(46959/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 199, 180],⟨areaIndex (0,1,3),true,(379029/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 195, 178],⟨areaIndex (0,1,4),true,(30831/100000)⟩⟩, .regular ⟨.polynomial 22,[182, 5, 161],⟨areaIndex (1,3,8),true,(61337/200000)⟩⟩,
   .regular ⟨.polynomial 23,[176, 7, 162],⟨areaIndex (2,3,8),true,(317393/1000000)⟩⟩, .regular ⟨.polynomial 24,[169, 8, 158],⟨areaIndex (2,5,7),true,(317393/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[209, 110, 3, 187, 153],⟨areaIndex (1,2,4),true,(98627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[113, 162, 194, 200, 210, 0, 6],⟨areaIndex (1,2,8),true,(18791/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(18791/200000)⟩, ⟨areaIndex (1,2,4),true,(98627/1000000)⟩, ⟨areaIndex (2,5,7),true,(317393/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(317393/1000000)⟩, ⟨areaIndex (1,3,8),true,(61337/200000)⟩, ⟨areaIndex (0,1,4),true,(30831/100000)⟩,
   ⟨areaIndex (0,1,3),true,(379029/1000000)⟩, ⟨areaIndex (1,2,7),true,(46959/500000)⟩, ⟨areaIndex (0,1,8),true,(12231/100000)⟩,
   ⟨areaIndex (0,1,7),true,(193029/1000000)⟩, ⟨areaIndex (1,7,8),true,(24137/200000)⟩, ⟨areaIndex (2,7,8),true,(131393/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[152, 164, 182, 184, 7, 177, 2],⟨areaIndex (2,7,8),true,(65697/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[129, 72, 3, 181, 212, 7, 209],⟨areaIndex (0,1,7),true,(48273/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[130, 87, 174, 5, 213, 8, 210],⟨areaIndex (0,1,8),true,(15291/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[131, 88, 175, 6, 151, 171, 147],⟨areaIndex (4,8,9),false,(166371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[0, 162, 166, 167, 5, 4, 193],⟨areaIndex (1,2,7),true,(93919/1000000)⟩⟩, .regular ⟨.polynomial 18,[3, 211, 192],⟨areaIndex (0,1,3),true,(94773/250000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 207, 190],⟨areaIndex (0,1,4),true,(38541/125000)⟩⟩, .regular ⟨.polynomial 23,[187, 6, 173],⟨areaIndex (2,3,8),true,(158697/500000)⟩⟩,
   .regular ⟨.polynomial 27,[219, 120, 1, 197, 163],⟨areaIndex (1,2,4),true,(9863/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[123, 172, 204, 210, 220, 0, 4],⟨areaIndex (1,2,8),true,(23489/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[136, 179, 187, 190, 0, 14, 194],⟨areaIndex (1,7,8),true,(60343/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[139, 96, 183, 3, 222, 5, 219],⟨areaIndex (0,1,8),true,(61167/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(61167/500000)⟩, ⟨areaIndex (1,7,8),true,(60343/500000)⟩, ⟨areaIndex (1,2,8),true,(23489/250000)⟩,
   ⟨areaIndex (1,2,4),true,(9863/100000)⟩, ⟨areaIndex (2,3,8),true,(158697/500000)⟩, ⟨areaIndex (0,1,4),true,(38541/125000)⟩,
   ⟨areaIndex (0,1,3),true,(94773/250000)⟩, ⟨areaIndex (1,2,7),true,(93919/1000000)⟩, ⟨areaIndex (4,8,9),false,(166371/250000)⟩,
   ⟨areaIndex (0,1,8),true,(15291/125000)⟩, ⟨areaIndex (0,1,7),true,(48273/250000)⟩, ⟨areaIndex (2,7,8),true,(65697/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 19,[0, 213, 196],⟨areaIndex (0,1,4),true,(154167/500000)⟩⟩, .regular ⟨.polynomial 30,[195, 2, 174],⟨areaIndex (1,5,7),true,(153343/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(153343/500000)⟩, ⟨areaIndex (0,1,4),true,(154167/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(154167/500000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(158643/500000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(65643/500000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(153343/500000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩]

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
  have hsub : exported.all (state13.contains) = true := by decide +kernel
  intro e he
  exact hb14 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmplStage0
