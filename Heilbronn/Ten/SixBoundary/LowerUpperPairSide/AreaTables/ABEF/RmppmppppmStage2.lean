module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmppppm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppppmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(330821/500000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((56683/500000),(881577/1000000)), ((458221/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(82817/125000)), ((119863/1000000),(283969/500000)), ((243927/1000000),(907/1000)), ((14253/50000),(35373/40000)), ((71/100),(1)), ((119863/1000000),(65497/100000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(420033815283/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(21791221/25000000)⟩,
   ⟨areaIndex (2,4,9),false,(39869875549/50000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(211642275167/250000000000)⟩,
   ⟨areaIndex (0,2,9),false,(41197501/62500000)⟩, ⟨areaIndex (0,2,8),false,(796421505091/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(8261710037/12500000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(9785890053/12500000000)⟩,
   ⟨areaIndex (0,1,3),false,(403184066903/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (420033815283/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (21791221/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (39869875549/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (211642275167/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (41197501/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (796421505091/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (8261710037/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (9785890053/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (403184066903/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 0 3 1 4 5 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 0 7 2 3 5 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 8 2 3 5 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 4 2 3 5 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 5 1 3 4 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 7 1 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 7 9 0 1 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,1,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,5,7,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,5,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,2,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,2,9) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,3,4) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,4,5) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,4,9) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,5,8) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,5,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (3,4,7) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (4,7,9) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 1 7 2 4 5 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 5 0 3 4 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 3 5 1 2 4 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,1,4,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,1,7,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,4,8,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,4,5,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,5,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,3,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,1,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,2,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,4,9) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 4 0 3 5 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 5 0 4 7 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 3 5 0 2 4 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (0,3,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨0,1,4,7,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 4 7 0 1 2 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,2,4,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,3,4,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 62, 29],⟨areaIndex (0,5,8),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[70, 30, 63, 42, 11],⟨areaIndex (2,3,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 2,[71, 30, 66, 42, 7],⟨areaIndex (0,3,9),true,(107507/1000000)⟩⟩, .regular ⟨.polynomial 3,[55, 33, 50, 40, 8],⟨areaIndex (1,5,7),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 67, 0, 69, 49, 68, 22],⟨areaIndex (4,5,7),true,(19357/200000)⟩⟩, .regular ⟨.polynomial 5,[46, 60, 33, 73, 45, 63, 7],⟨areaIndex (0,3,7),true,(14217/125000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 73, 41, 68, 46, 63, 11],⟨areaIndex (0,8,9),true,(58233/500000)⟩⟩, .regular ⟨.polynomial 7,[48, 52, 37, 60, 44, 55, 13],⟨areaIndex (2,3,7),true,(33019/250000)⟩⟩,
   .regular ⟨.polynomial 8,[56, 45, 40, 60, 53, 49, 12],⟨areaIndex (1,3,7),true,(33019/250000)⟩⟩, .regular ⟨.polynomial 9,[63, 4, 50, 54, 61, 41, 16],⟨areaIndex (2,4,7),true,(100477/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[57, 65, 74, 52, 81, 37, 28],⟨areaIndex (5,7,9),true,(122943/1000000)⟩⟩, .regular ⟨.polynomial 11,[81, 5, 2],⟨areaIndex (0,1,3),true,(84703/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(84703/250000)⟩, ⟨areaIndex (5,7,9),true,(122943/1000000)⟩, ⟨areaIndex (2,4,7),true,(100477/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(33019/250000)⟩, ⟨areaIndex (2,3,7),true,(33019/250000)⟩, ⟨areaIndex (0,8,9),true,(58233/500000)⟩,
   ⟨areaIndex (0,3,7),true,(14217/125000)⟩, ⟨areaIndex (4,5,7),true,(19357/200000)⟩, ⟨areaIndex (1,5,7),true,(93731/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(107507/1000000)⟩, ⟨areaIndex (2,3,8),true,(25703/250000)⟩, ⟨areaIndex (0,5,8),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[80, 6, 4],⟨areaIndex (0,2,3),true,(84703/250000)⟩⟩, .regular ⟨.polynomial 13,[9, 56, 33],⟨areaIndex (1,5,8),true,(279731/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 53, 45],⟨areaIndex (2,3,4),true,(72203/250000)⟩⟩, .regular ⟨.polynomial 15,[5, 52, 10],⟨areaIndex (2,4,5),true,(145131/500000)⟩⟩,
   .regular ⟨.polynomial 16,[53, 50, 5],⟨areaIndex (2,5,9),true,(308943/1000000)⟩⟩, .regular ⟨.polynomial 17,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 17,[59],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (2,4,5),false,(177797/250000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (2,3,4),false,(354869/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[38, 66, 81, 91, 88, 71, 60],⟨areaIndex (2,7,8),true,(23019/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[39, 67, 82, 92, 88, 71, 60],⟨areaIndex (2,7,9),true,(137191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[38, 65, 78, 93, 80, 9, 42],⟨areaIndex (5,7,8),true,(59637/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(59637/500000)⟩, ⟨areaIndex (2,7,9),true,(137191/1000000)⟩, ⟨areaIndex (2,7,8),true,(23019/200000)⟩,
   ⟨areaIndex (2,3,4),false,(354869/500000)⟩, ⟨areaIndex (2,4,5),false,(177797/250000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,5,9),true,(308943/1000000)⟩, ⟨areaIndex (2,4,5),true,(145131/500000)⟩,
   ⟨areaIndex (2,3,4),true,(72203/250000)⟩, ⟨areaIndex (1,5,8),true,(279731/1000000)⟩, ⟨areaIndex (0,2,3),true,(84703/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[37, 2, 80, 92, 21, 64, 50],⟨areaIndex (3,7,9),true,(11887/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[37, 2, 80, 93, 89, 66, 53],⟨areaIndex (3,5,7),true,(337551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[38, 3, 81, 94, 88, 24, 52],⟨areaIndex (3,7,8),true,(5899/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[39, 4, 82, 95, 88, 11, 51],⟨areaIndex (4,5,7),true,(147073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[39, 59, 87, 90, 83, 3, 50],⟨areaIndex (7,8,9),true,(113663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[39, 58, 86, 91, 16, 70],⟨areaIndex (2,3,8),true,(27283/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[40, 59, 87, 92, 96, 70, 13],⟨areaIndex (2,8,9),true,(135471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[40, 52, 24, 90, 48, 46],⟨areaIndex (0,1,8),false,(137453/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[38, 4, 28, 77, 86, 17, 73],⟨areaIndex (2,3,7),true,(8861/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[12, 64, 72, 3, 84, 24, 78],⟨areaIndex (1,7,8),true,(2453/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 8, 71, 1, 106, 22, 105],⟨areaIndex (0,1,7),true,(29551/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[17, 9, 72, 2, 14, 16],⟨areaIndex (3,4,7),false,(279039/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(279039/500000)⟩, ⟨areaIndex (0,1,7),true,(29551/250000)⟩, ⟨areaIndex (1,7,8),true,(2453/25000)⟩,
   ⟨areaIndex (2,3,7),true,(8861/50000)⟩, ⟨areaIndex (0,1,8),false,(137453/200000)⟩, ⟨areaIndex (2,8,9),true,(135471/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(27283/250000)⟩, ⟨areaIndex (7,8,9),true,(113663/1000000)⟩, ⟨areaIndex (4,5,7),true,(147073/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(5899/62500)⟩, ⟨areaIndex (3,5,7),true,(337551/1000000)⟩, ⟨areaIndex (3,7,9),true,(11887/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[18, 10, 73, 3, 18],⟨areaIndex (3,5,7),false,(31839/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[19, 66, 73, 7, 19],⟨areaIndex (2,5,8),false,(176217/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[0, 14, 16, 75, 78, 66, 64],⟨areaIndex (3,7,9),true,(123371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 62, 12, 70, 103, 100, 97],⟨areaIndex (0,5,8),true,(24799/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 16, 13, 69, 87, 31],⟨areaIndex (1,3,8),true,(61077/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[42, 60, 67, 70, 35, 99, 96],⟨areaIndex (0,7,8),true,(11921/125000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 15],⟨areaIndex (1,3,5),true,(349677/500000)⟩⟩, .regular ⟨.polynomial 20,[21, 16],⟨areaIndex (2,3,5),true,(716329/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[112, 2, 22],⟨areaIndex (0,2,8),true,(303463/1000000)⟩⟩, .regular ⟨.polynomial 22,[113, 100, 22],⟨areaIndex (0,2,9),true,(323191/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[108, 6, 75],⟨areaIndex (0,3,5),true,(61999/200000)⟩⟩, .regular ⟨.polynomial 23,[6, 91, 78],⟨areaIndex (1,3,4),true,(154077/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(154077/500000)⟩, ⟨areaIndex (0,3,5),true,(61999/200000)⟩, ⟨areaIndex (0,2,9),true,(323191/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(303463/1000000)⟩, ⟨areaIndex (2,3,5),true,(716329/1000000)⟩, ⟨areaIndex (1,3,5),true,(349677/500000)⟩,
   ⟨areaIndex (0,7,8),true,(11921/125000)⟩, ⟨areaIndex (1,3,8),true,(61077/500000)⟩, ⟨areaIndex (0,5,8),true,(24799/200000)⟩,
   ⟨areaIndex (3,7,9),true,(123371/1000000)⟩, ⟨areaIndex (2,5,8),false,(176217/250000)⟩, ⟨areaIndex (3,5,7),false,(31839/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 24,[38, 85, 20],⟨areaIndex (2,4,5),true,(6811/20000)⟩⟩, .regular ⟨.polynomial 25,[88, 18, 70],⟨areaIndex (2,4,9),true,(321471/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[87, 28, 26],⟨areaIndex (2,5,8),true,(327369/1000000)⟩⟩, .regular ⟨.polynomial 27,[88, 28, 40],⟨areaIndex (2,5,9),true,(176567/500000)⟩⟩,
   .regular ⟨.polynomial 28,[83, 25, 75],⟨areaIndex (3,4,7),true,(4381/15625)⟩⟩, .regular ⟨.polynomial 29,[76, 74, 24],⟨areaIndex (4,7,9),true,(299663/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[108, 82, 11, 94, 36],⟨areaIndex (1,3,9),true,(25079/250000)⟩⟩, .regular ⟨.polynomial 31,[11, 28, 22, 84, 18],⟨areaIndex (2,3,8),true,(132057/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[127, 12, 9, 108, 63],⟨areaIndex (0,2,5),true,(19279/200000)⟩⟩, .regular ⟨.polynomial 3,[109, 31, 14, 94, 39],⟨areaIndex (1,5,7),true,(106319/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[14, 113, 86, 126, 98, 116, 60],⟨areaIndex (0,3,7),true,(58059/500000)⟩⟩, .regular ⟨.polynomial 6,[87, 14, 7, 121, 99, 19, 41],⟨areaIndex (0,8,9),true,(14227/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(14227/100000)⟩, ⟨areaIndex (0,3,7),true,(58059/500000)⟩, ⟨areaIndex (1,5,7),true,(106319/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(19279/200000)⟩, ⟨areaIndex (2,3,8),true,(132057/1000000)⟩, ⟨areaIndex (1,3,9),true,(25079/250000)⟩,
   ⟨areaIndex (4,7,9),true,(299663/1000000)⟩, ⟨areaIndex (3,4,7),true,(4381/15625)⟩, ⟨areaIndex (2,5,9),true,(176567/500000)⟩,
   ⟨areaIndex (2,5,8),true,(327369/1000000)⟩, ⟨areaIndex (2,4,9),true,(321471/1000000)⟩, ⟨areaIndex (2,4,5),true,(6811/20000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[84, 111, 8, 105, 10, 2, 40],⟨areaIndex (1,7,9),true,(817/6250)⟩⟩, .regular ⟨.polynomial 34,[126, 98, 8, 4, 2, 12, 43],⟨areaIndex (0,4,7),true,(20401/200000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 99, 9, 114, 107, 18, 42],⟨areaIndex (1,3,7),true,(170633/1000000)⟩⟩, .regular ⟨.polynomial 35,[116, 37, 108, 19, 114, 96, 70],⟨areaIndex (2,4,7),true,(53859/500000)⟩⟩,
   .regular ⟨.polynomial 10,[21, 119, 17, 3, 135, 25, 82],⟨areaIndex (5,7,9),true,(145139/1000000)⟩⟩, .regular ⟨.polynomial 11,[30, 6, 2],⟨areaIndex (0,1,3),true,(80991/200000)⟩⟩,
   .regular ⟨.polynomial 36,[31, 4, 111],⟨areaIndex (0,1,4),true,(313209/1000000)⟩⟩, .regular ⟨.polynomial 37,[32, 122, 6],⟨areaIndex (0,1,9),true,(85481/250000)⟩⟩,
   .regular ⟨.polynomial 38,[127, 8, 89],⟨areaIndex (0,4,9),true,(32827/100000)⟩⟩, .regular ⟨.polynomial 39,[114, 11, 41],⟨areaIndex (1,4,5),true,(43299/125000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 9, 5],⟨areaIndex (1,5,9),true,(191089/500000)⟩⟩, .regular ⟨.polynomial 14,[15, 110, 102],⟨areaIndex (2,3,4),true,(318057/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(318057/1000000)⟩, ⟨areaIndex (1,5,9),true,(191089/500000)⟩, ⟨areaIndex (1,4,5),true,(43299/125000)⟩,
   ⟨areaIndex (0,4,9),true,(32827/100000)⟩, ⟨areaIndex (0,1,9),true,(85481/250000)⟩, ⟨areaIndex (0,1,4),true,(313209/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(80991/200000)⟩, ⟨areaIndex (5,7,9),true,(145139/1000000)⟩, ⟨areaIndex (2,4,7),true,(53859/500000)⟩,
   ⟨areaIndex (1,3,7),true,(170633/1000000)⟩, ⟨areaIndex (0,4,7),true,(20401/200000)⟩, ⟨areaIndex (1,7,9),true,(817/6250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 41,[54, 16, 101],⟨areaIndex (2,5,8),false,(681943/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 110, 45],⟨areaIndex (2,4,5),true,(347791/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[30],⟨areaIndex (3,4,5),false,(283671/1000000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,5),false,(681943/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,4),false,(652209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[94, 122, 15, 42, 32, 127, 116],⟨areaIndex (2,7,8),true,(118001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[95, 123, 16, 43, 32, 127, 28],⟨areaIndex (2,7,9),true,(154841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, true⟩,[94, 18, 134, 44, 12, 10],⟨areaIndex (0,4,7),true,(5139/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[95, 19, 135, 45, 141, 10, 104],⟨areaIndex (4,5,7),true,(161919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[93, 2, 136, 149, 34, 37, 109],⟨areaIndex (3,5,7),true,(347983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[94, 3, 137, 150, 144, 26, 108],⟨areaIndex (3,7,8),true,(9851/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[95, 4, 138, 151, 43, 32, 102],⟨areaIndex (5,7,8),true,(133347/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(133347/1000000)⟩, ⟨areaIndex (3,7,8),true,(9851/100000)⟩, ⟨areaIndex (3,5,7),true,(347983/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(161919/1000000)⟩, ⟨areaIndex (0,4,7),true,(5139/50000)⟩, ⟨areaIndex (2,7,9),true,(154841/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(118001/1000000)⟩, ⟨areaIndex (2,3,4),false,(652209/1000000)⟩, ⟨areaIndex (2,4,5),false,(681943/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(283671/1000000)⟩, ⟨areaIndex (2,4,5),true,(347791/1000000)⟩, ⟨areaIndex (2,5,8),false,(681943/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[95, 115, 143, 146, 139, 45, 30],⟨areaIndex (7,8,9),true,(119039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[95, 114, 45, 147, 17, 30, 14],⟨areaIndex (1,8,9),true,(38907/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[92, 5, 28, 131, 140, 14, 42],⟨areaIndex (2,3,7),true,(92949/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 118, 126, 31, 138, 24, 132],⟨areaIndex (1,7,8),true,(104069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[70, 6, 125, 1, 160, 22, 159],⟨areaIndex (0,1,7),true,(62493/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 8, 126, 25, 12, 14],⟨areaIndex (3,4,7),false,(505051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 9, 127, 26, 72, 123],⟨areaIndex (3,5,7),false,(313679/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[18, 7, 13, 128, 131, 119, 117],⟨areaIndex (3,7,9),true,(1956/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 115, 9, 123, 45, 153, 150],⟨areaIndex (0,5,8),true,(132957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 116, 10, 124, 133, 43, 14],⟨areaIndex (2,8,9),true,(2979/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 10, 11, 123, 51, 31],⟨areaIndex (1,3,8),true,(135109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[96, 114, 121, 124, 36, 153, 150],⟨areaIndex (0,7,8),true,(2391/25000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(2391/25000)⟩, ⟨areaIndex (1,3,8),true,(135109/1000000)⟩, ⟨areaIndex (2,8,9),true,(2979/20000)⟩,
   ⟨areaIndex (0,5,8),true,(132957/1000000)⟩, ⟨areaIndex (3,7,9),true,(1956/15625)⟩, ⟨areaIndex (3,5,7),false,(313679/500000)⟩,
   ⟨areaIndex (3,4,7),false,(505051/1000000)⟩, ⟨areaIndex (0,1,7),true,(62493/500000)⟩, ⟨areaIndex (1,7,8),true,(104069/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(92949/500000)⟩, ⟨areaIndex (1,8,9),true,(38907/250000)⟩, ⟨areaIndex (7,8,9),true,(119039/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 19,[8, 13],⟨areaIndex (1,3,5),true,(709429/1000000)⟩⟩, .regular ⟨.polynomial 20,[19, 14],⟨areaIndex (2,3,5),true,(723361/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 18, 143],⟨areaIndex (0,1,4),true,(160383/500000)⟩⟩, .regular ⟨.polynomial 43,[167, 19, 35],⟨areaIndex (0,2,4),true,(151749/500000)⟩⟩,
   .regular ⟨.polynomial 21,[168, 4, 22],⟨areaIndex (0,2,8),true,(306641/1000000)⟩⟩, .regular ⟨.polynomial 22,[169, 156, 22],⟨areaIndex (0,2,9),true,(340841/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[164, 9, 131],⟨areaIndex (0,3,5),true,(318957/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 147, 134],⟨areaIndex (1,3,4),true,(321109/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[148, 18, 125],⟨areaIndex (1,4,9),true,(85407/250000)⟩⟩, .regular ⟨.polynomial 24,[41, 142, 24],⟨areaIndex (2,4,5),true,(362637/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[145, 12, 127],⟨areaIndex (2,4,9),true,(6699/20000)⟩⟩, .regular ⟨.polynomial 26,[144, 29, 23],⟨areaIndex (2,5,8),true,(86087/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(86087/250000)⟩, ⟨areaIndex (2,4,9),true,(6699/20000)⟩, ⟨areaIndex (2,4,5),true,(362637/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(85407/250000)⟩, ⟨areaIndex (1,3,4),true,(321109/1000000)⟩, ⟨areaIndex (0,3,5),true,(318957/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(340841/1000000)⟩, ⟨areaIndex (0,2,8),true,(306641/1000000)⟩, ⟨areaIndex (0,2,4),true,(151749/500000)⟩,
   ⟨areaIndex (0,1,4),true,(160383/500000)⟩, ⟨areaIndex (2,3,5),true,(723361/1000000)⟩, ⟨areaIndex (1,3,5),true,(709429/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[145, 29, 43],⟨areaIndex (2,5,9),true,(19649/50000)⟩⟩, .regular ⟨.polynomial 28,[140, 26, 132],⟨areaIndex (3,4,7),true,(28451/100000)⟩⟩,
   .regular ⟨.polynomial 29,[133, 131, 25],⟨areaIndex (4,7,9),true,(305039/1000000)⟩⟩, .regular ⟨.polynomial 45,[183, 6, 12, 160, 126],⟨areaIndex (1,2,4),true,(18641/200000)⟩⟩,
   .regular ⟨.polynomial 30,[166, 140, 15, 152, 94],⟨areaIndex (1,3,9),true,(101349/1000000)⟩⟩, .regular ⟨.polynomial 31,[15, 30, 26, 142, 22],⟨areaIndex (2,3,8),true,(70571/500000)⟩⟩,
   .regular ⟨.polynomial 32,[185, 16, 11, 166, 121],⟨areaIndex (0,2,5),true,(97897/1000000)⟩⟩, .regular ⟨.polynomial 3,[167, 33, 18, 152, 97],⟨areaIndex (1,5,7),true,(54211/500000)⟩⟩,
   .regular ⟨.polynomial 5,[18, 171, 144, 184, 156, 174, 118],⟨areaIndex (0,3,7),true,(29217/250000)⟩⟩, .regular ⟨.polynomial 6,[145, 16, 8, 179, 157, 24, 99],⟨areaIndex (0,8,9),true,(37063/250000)⟩⟩,
   .regular ⟨.polynomial 33,[142, 169, 9, 163, 11, 2, 42],⟨areaIndex (1,7,9),true,(72447/500000)⟩⟩, .regular ⟨.polynomial 46,[16, 158, 148, 19, 181, 13, 42],⟨areaIndex (0,5,8),true,(70233/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(70233/500000)⟩, ⟨areaIndex (1,7,9),true,(72447/500000)⟩, ⟨areaIndex (0,8,9),true,(37063/250000)⟩,
   ⟨areaIndex (0,3,7),true,(29217/250000)⟩, ⟨areaIndex (1,5,7),true,(54211/500000)⟩, ⟨areaIndex (0,2,5),true,(97897/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(70571/500000)⟩, ⟨areaIndex (1,3,9),true,(101349/1000000)⟩, ⟨areaIndex (1,2,4),true,(18641/200000)⟩,
   ⟨areaIndex (4,7,9),true,(305039/1000000)⟩, ⟨areaIndex (3,4,7),true,(28451/100000)⟩, ⟨areaIndex (2,5,9),true,(19649/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 47,[9, 5, 175, 14, 51, 157, 122],⟨areaIndex (0,4,7),true,(4319/40000)⟩⟩, .regular ⟨.polynomial 8,[17, 158, 11, 173, 166, 23, 45],⟨areaIndex (1,3,7),true,(181239/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 151, 161, 19, 21, 155, 104],⟨areaIndex (0,4,8),true,(19053/200000)⟩⟩, .regular ⟨.polynomial 9,[177, 42, 25, 168, 175, 13, 130],⟨areaIndex (2,4,7),true,(10987/100000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 179, 21, 5, 195, 32, 142],⟨areaIndex (5,7,9),true,(15357/100000)⟩⟩, .regular ⟨.polynomial 11,[36, 8, 3],⟨areaIndex (0,1,3),true,(423093/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[37, 5, 171],⟨areaIndex (0,1,4),true,(325961/1000000)⟩⟩, .regular ⟨.polynomial 37,[38, 182, 8],⟨areaIndex (0,1,9),true,(1134/3125)⟩⟩,
   .regular ⟨.polynomial 49,[190, 8, 157],⟨areaIndex (0,3,5),true,(163233/500000)⟩⟩, .regular ⟨.polynomial 38,[6, 11, 150],⟨areaIndex (0,4,9),true,(336517/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[175, 14, 49],⟨areaIndex (1,4,5),true,(363341/1000000)⟩⟩, .regular ⟨.polynomial 40,[15, 12, 6],⟨areaIndex (1,5,9),true,(203443/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(203443/500000)⟩, ⟨areaIndex (1,4,5),true,(363341/1000000)⟩, ⟨areaIndex (0,4,9),true,(336517/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(163233/500000)⟩, ⟨areaIndex (0,1,9),true,(1134/3125)⟩, ⟨areaIndex (0,1,4),true,(325961/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(423093/1000000)⟩, ⟨areaIndex (5,7,9),true,(15357/100000)⟩, ⟨areaIndex (2,4,7),true,(10987/100000)⟩,
   ⟨areaIndex (0,4,8),true,(19053/200000)⟩, ⟨areaIndex (1,3,7),true,(181239/1000000)⟩, ⟨areaIndex (0,4,7),true,(4319/40000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 14,[18, 171, 163],⟨areaIndex (2,3,4),true,(163571/500000)⟩⟩, .regular ⟨.polynomial 41,[115, 19, 162],⟨areaIndex (2,5,8),false,(336429/500000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 171, 53],⟨areaIndex (2,4,5),true,(364789/1000000)⟩⟩, .regular ⟨.polynomial 17,[37],⟨areaIndex (3,4,5),false,(276639/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,5),false,(336429/500000)⟩⟩, .regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,4),false,(635211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[155, 183, 17, 49, 36, 187, 31],⟨areaIndex (2,7,9),true,(161069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[107, 51, 43, 50, 155, 138],⟨areaIndex (0,5,7),false,(564677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, true⟩,[155, 21, 195, 51, 13, 10],⟨areaIndex (0,4,7),true,(54751/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[156, 22, 196, 52, 202, 10, 165],⟨areaIndex (4,5,7),true,(41553/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[154, 3, 197, 210, 13, 44, 170],⟨areaIndex (3,5,7),true,(88323/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[155, 4, 198, 211, 205, 29, 169],⟨areaIndex (3,7,8),true,(6237/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(6237/62500)⟩, ⟨areaIndex (3,5,7),true,(88323/250000)⟩, ⟨areaIndex (4,5,7),true,(41553/250000)⟩,
   ⟨areaIndex (0,4,7),true,(54751/500000)⟩, ⟨areaIndex (0,5,7),false,(564677/1000000)⟩, ⟨areaIndex (2,7,9),true,(161069/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(635211/1000000)⟩, ⟨areaIndex (2,4,5),false,(336429/500000)⟩, ⟨areaIndex (3,4,5),false,(276639/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(364789/1000000)⟩, ⟨areaIndex (2,5,8),false,(336429/500000)⟩, ⟨areaIndex (2,3,4),true,(163571/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[156, 5, 199, 212, 24, 36, 163],⟨areaIndex (5,7,8),true,(7003/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[156, 176, 22, 207, 200, 53, 34],⟨areaIndex (7,8,9),true,(23983/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[156, 175, 26, 208, 18, 33, 14],⟨areaIndex (1,8,9),true,(40317/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[156, 168, 29, 24, 164, 162],⟨areaIndex (0,1,8),false,(686951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[157, 169, 30, 25, 220, 36, 197],⟨areaIndex (1,2,8),true,(46517/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[156, 6, 33, 27, 156],⟨areaIndex (1,5,7),false,(11391/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[156, 8, 34, 195, 204, 17, 52],⟨areaIndex (2,3,7),true,(94147/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[157, 9, 35, 196, 2, 190, 43],⟨areaIndex (2,7,8),true,(119521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[14, 183, 191, 38, 203, 30, 197],⟨areaIndex (1,7,8),true,(52959/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[135, 10, 190, 2, 225, 27, 224],⟨areaIndex (0,1,7),true,(63423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 12, 191, 30, 16, 18],⟨areaIndex (3,4,7),false,(15277/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[18, 13, 192, 31, 137, 188],⟨areaIndex (3,5,7),false,(620681/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(620681/1000000)⟩, ⟨areaIndex (3,4,7),false,(15277/31250)⟩, ⟨areaIndex (0,1,7),true,(63423/500000)⟩,
   ⟨areaIndex (1,7,8),true,(52959/500000)⟩, ⟨areaIndex (2,7,8),true,(119521/1000000)⟩, ⟨areaIndex (2,3,7),true,(94147/500000)⟩,
   ⟨areaIndex (1,5,7),false,(11391/25000)⟩, ⟨areaIndex (1,2,8),true,(46517/500000)⟩, ⟨areaIndex (0,1,8),false,(686951/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(40317/250000)⟩, ⟨areaIndex (7,8,9),true,(23983/200000)⟩, ⟨areaIndex (5,7,8),true,(7003/50000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[22, 11, 4, 193, 196, 184, 182],⟨areaIndex (3,7,9),true,(126039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 180, 13, 188, 197, 50, 18],⟨areaIndex (2,8,9),true,(77669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[2, 13, 14, 187, 168, 18],⟨areaIndex (0,5,8),false,(172841/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 14, 15, 188, 62, 37],⟨areaIndex (1,3,8),true,(4413/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[4, 15, 16, 189, 167, 10],⟨areaIndex (1,5,8),false,(750881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[162, 180, 187, 190, 44, 219, 216],⟨areaIndex (0,7,8),true,(47863/500000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 18],⟨areaIndex (1,3,5),true,(8907/12500)⟩⟩, .regular ⟨.polynomial 20,[11, 19],⟨areaIndex (2,3,5),true,(726163/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 23, 209],⟨areaIndex (0,1,4),true,(82337/250000)⟩⟩, .regular ⟨.polynomial 43,[233, 24, 41],⟨areaIndex (0,2,4),true,(78093/250000)⟩⟩,
   .regular ⟨.polynomial 21,[234, 4, 14],⟨areaIndex (0,2,8),true,(308247/1000000)⟩⟩, .regular ⟨.polynomial 22,[235, 222, 28],⟨areaIndex (0,2,9),true,(347069/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(347069/1000000)⟩, ⟨areaIndex (0,2,8),true,(308247/1000000)⟩, ⟨areaIndex (0,2,4),true,(78093/250000)⟩,
   ⟨areaIndex (0,1,4),true,(82337/250000)⟩, ⟨areaIndex (2,3,5),true,(726163/1000000)⟩, ⟨areaIndex (1,3,5),true,(8907/12500)⟩,
   ⟨areaIndex (0,7,8),true,(47863/500000)⟩, ⟨areaIndex (1,5,8),false,(750881/1000000)⟩, ⟨areaIndex (1,3,8),true,(4413/31250)⟩,
   ⟨areaIndex (0,5,8),false,(172841/250000)⟩, ⟨areaIndex (2,8,9),true,(77669/500000)⟩, ⟨areaIndex (3,7,9),true,(126039/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 23,[8, 212, 199],⟨areaIndex (1,3,4),true,(20451/62500)⟩⟩, .regular ⟨.polynomial 44,[213, 22, 190],⟨areaIndex (1,4,9),true,(86817/250000)⟩⟩,
   .regular ⟨.polynomial 24,[46, 207, 28],⟨areaIndex (2,4,5),true,(184541/500000)⟩⟩, .regular ⟨.polynomial 25,[210, 13, 192],⟨areaIndex (2,4,9),true,(170669/500000)⟩⟩,
   .regular ⟨.polynomial 26,[209, 20, 27],⟨areaIndex (2,5,8),true,(352581/1000000)⟩⟩, .regular ⟨.polynomial 27,[210, 34, 48],⟨areaIndex (2,5,9),true,(407639/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[205, 30, 197],⟨areaIndex (3,4,7),true,(8931/31250)⟩⟩, .regular ⟨.polynomial 29,[198, 196, 29],⟨areaIndex (4,7,9),true,(61183/200000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 231, 22, 46, 191],⟨areaIndex (0,4,7),true,(55463/500000)⟩⟩, .regular ⟨.polynomial 45,[249, 7, 12, 226, 192],⟨areaIndex (1,2,4),true,(47603/500000)⟩⟩,
   .regular ⟨.polynomial 30,[232, 206, 15, 218, 160],⟨areaIndex (1,3,9),true,(10167/100000)⟩⟩, .regular ⟨.polynomial 31,[15, 35, 28, 208, 23],⟨areaIndex (2,3,8),true,(36241/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(36241/250000)⟩, ⟨areaIndex (1,3,9),true,(10167/100000)⟩, ⟨areaIndex (1,2,4),true,(47603/500000)⟩,
   ⟨areaIndex (0,4,7),true,(55463/500000)⟩, ⟨areaIndex (4,7,9),true,(61183/200000)⟩, ⟨areaIndex (3,4,7),true,(8931/31250)⟩,
   ⟨areaIndex (2,5,9),true,(407639/1000000)⟩, ⟨areaIndex (2,5,8),true,(352581/1000000)⟩, ⟨areaIndex (2,4,9),true,(170669/500000)⟩,
   ⟨areaIndex (2,4,5),true,(184541/500000)⟩, ⟨areaIndex (1,4,9),true,(86817/250000)⟩, ⟨areaIndex (1,3,4),true,(20451/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 3,[232, 37, 17, 217, 162],⟨areaIndex (1,5,7),true,(13661/125000)⟩⟩, .regular ⟨.polynomial 5,[17, 236, 209, 249, 221, 239, 183],⟨areaIndex (0,3,7),true,(117167/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[210, 15, 8, 244, 222, 62, 164],⟨areaIndex (0,8,9),true,(151019/1000000)⟩⟩, .regular ⟨.polynomial 33,[207, 234, 9, 228, 11, 2, 46],⟨areaIndex (1,7,9),true,(75173/500000)⟩⟩,
   .regular ⟨.polynomial 46,[55, 223, 213, 18, 246, 13, 46],⟨areaIndex (0,5,8),true,(147567/1000000)⟩⟩, .regular ⟨.polynomial 8,[16, 222, 10, 237, 230, 21, 48],⟨areaIndex (1,3,7),true,(37019/200000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 215, 225, 57, 19, 219, 168],⟨areaIndex (0,4,8),true,(9711/100000)⟩⟩, .regular ⟨.polynomial 35,[9, 44, 232, 23, 238, 220, 194],⟨areaIndex (2,4,7),true,(110907/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[25, 243, 59, 4, 259, 31, 206],⟨areaIndex (5,7,9),true,(78793/500000)⟩⟩, .regular ⟨.polynomial 11,[35, 7, 3],⟨areaIndex (0,1,3),true,(107277/250000)⟩⟩,
   .regular ⟨.polynomial 36,[36, 13, 235],⟨areaIndex (0,1,4),true,(82693/250000)⟩⟩, .regular ⟨.polynomial 37,[37, 246, 7],⟨areaIndex (0,1,9),true,(23137/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(23137/62500)⟩, ⟨areaIndex (0,1,4),true,(82693/250000)⟩, ⟨areaIndex (0,1,3),true,(107277/250000)⟩,
   ⟨areaIndex (5,7,9),true,(78793/500000)⟩, ⟨areaIndex (2,4,7),true,(110907/1000000)⟩, ⟨areaIndex (0,4,8),true,(9711/100000)⟩,
   ⟨areaIndex (1,3,7),true,(37019/200000)⟩, ⟨areaIndex (0,5,8),true,(147567/1000000)⟩, ⟨areaIndex (1,7,9),true,(75173/500000)⟩,
   ⟨areaIndex (0,8,9),true,(151019/1000000)⟩, ⟨areaIndex (0,3,7),true,(117167/1000000)⟩, ⟨areaIndex (1,5,7),true,(13661/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 49,[254, 7, 221],⟨areaIndex (0,3,5),true,(333567/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 10, 214],⟨areaIndex (0,4,9),true,(341129/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[239, 13, 52],⟨areaIndex (1,4,5),true,(737/2000)⟩⟩, .regular ⟨.polynomial 40,[14, 11, 6],⟨areaIndex (1,5,9),true,(20861/50000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 235, 227],⟨areaIndex (2,3,4),true,(82741/250000)⟩⟩, .regular ⟨.polynomial 41,[179, 17, 226],⟨areaIndex (2,5,8),false,(167259/250000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 235, 56],⟨areaIndex (2,4,5),true,(370119/1000000)⟩⟩, .regular ⟨.polynomial 17,[35],⟨areaIndex (3,4,5),false,(273837/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,5),false,(167259/250000)⟩⟩, .regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,4),false,(629881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[219, 247, 25, 48, 34, 251, 30],⟨areaIndex (2,7,9),true,(163419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[55, 50, 41, 49, 219, 44],⟨areaIndex (0,5,7),false,(560769/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(560769/1000000)⟩, ⟨areaIndex (2,7,9),true,(163419/1000000)⟩, ⟨areaIndex (2,3,4),false,(629881/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(167259/250000)⟩, ⟨areaIndex (3,4,5),false,(273837/1000000)⟩, ⟨areaIndex (2,4,5),true,(370119/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(167259/250000)⟩, ⟨areaIndex (2,3,4),true,(82741/250000)⟩, ⟨areaIndex (1,5,9),true,(20861/50000)⟩,
   ⟨areaIndex (1,4,5),true,(737/2000)⟩, ⟨areaIndex (0,4,9),true,(341129/1000000)⟩, ⟨areaIndex (0,3,5),true,(333567/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,0,4, true⟩,[219, 20, 259, 50, 13, 10],⟨areaIndex (0,4,7),true,(112011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[220, 21, 260, 51, 266, 10, 229],⟨areaIndex (4,5,7),true,(83731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[218, 3, 261, 274, 13, 42, 234],⟨areaIndex (3,5,7),true,(355617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[219, 4, 262, 275, 269, 27, 233],⟨areaIndex (3,7,8),true,(100331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[220, 5, 263, 276, 23, 35, 227],⟨areaIndex (5,7,8),true,(8947/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[220, 240, 22, 271, 264, 52, 33],⟨areaIndex (7,8,9),true,(120179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[220, 239, 25, 272, 18, 31, 14],⟨areaIndex (1,8,9),true,(81693/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[220, 232, 28, 24, 283, 33, 260],⟨areaIndex (1,2,8),true,(46689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[219, 5, 31, 26, 219],⟨areaIndex (1,5,7),false,(449459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[219, 7, 32, 258, 1, 252, 40],⟨areaIndex (2,7,8),true,(24091/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[53, 5, 61, 33, 268, 50, 34],⟨areaIndex (2,3,7),true,(47469/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[13, 246, 254, 35, 266, 29, 260],⟨areaIndex (1,7,8),true,(106597/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(106597/1000000)⟩, ⟨areaIndex (2,3,7),true,(47469/250000)⟩, ⟨areaIndex (2,7,8),true,(24091/200000)⟩,
   ⟨areaIndex (1,5,7),false,(449459/1000000)⟩, ⟨areaIndex (1,2,8),true,(46689/500000)⟩, ⟨areaIndex (1,8,9),true,(81693/500000)⟩,
   ⟨areaIndex (7,8,9),true,(120179/1000000)⟩, ⟨areaIndex (5,7,8),true,(8947/62500)⟩, ⟨areaIndex (3,7,8),true,(100331/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(355617/1000000)⟩, ⟨areaIndex (4,5,7),true,(83731/500000)⟩, ⟨areaIndex (0,4,7),true,(112011/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[198, 9, 253, 1, 288, 26, 287],⟨areaIndex (0,1,7),true,(127463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[199, 10, 254, 2, 199],⟨areaIndex (2,3,7),false,(458383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 12, 255, 30, 16, 18],⟨areaIndex (3,4,7),false,(241651/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[18, 13, 256, 31, 201, 252],⟨areaIndex (3,5,7),false,(15441/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[22, 11, 6, 257, 260, 248, 246],⟨areaIndex (3,7,9),true,(126487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 244, 13, 252, 261, 49, 18],⟨areaIndex (2,8,9),true,(19763/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[2, 13, 14, 251, 232, 18],⟨areaIndex (0,5,8),false,(344539/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 14, 15, 252, 60, 37],⟨areaIndex (1,3,8),true,(7181/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[4, 15, 16, 253, 231, 11],⟨areaIndex (1,5,8),false,(186977/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[226, 244, 251, 254, 43, 283, 280],⟨areaIndex (0,7,8),true,(1197/12500)⟩⟩,
   .regular ⟨.polynomial 19,[10, 18],⟨areaIndex (1,3,5),true,(356889/500000)⟩⟩, .regular ⟨.polynomial 20,[13, 19],⟨areaIndex (2,3,5),true,(181909/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(181909/250000)⟩, ⟨areaIndex (1,3,5),true,(356889/500000)⟩, ⟨areaIndex (0,7,8),true,(1197/12500)⟩,
   ⟨areaIndex (1,5,8),false,(186977/250000)⟩, ⟨areaIndex (1,3,8),true,(7181/50000)⟩, ⟨areaIndex (0,5,8),false,(344539/500000)⟩,
   ⟨areaIndex (2,8,9),true,(19763/125000)⟩, ⟨areaIndex (3,7,9),true,(126487/1000000)⟩, ⟨areaIndex (3,5,7),false,(15441/25000)⟩,
   ⟨areaIndex (3,4,7),false,(241651/500000)⟩, ⟨areaIndex (2,3,7),false,(458383/1000000)⟩, ⟨areaIndex (0,1,7),true,(127463/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 42,[11, 23, 273],⟨areaIndex (0,1,4),true,(166237/500000)⟩⟩, .regular ⟨.polynomial 43,[297, 24, 41],⟨areaIndex (0,2,4),true,(157959/500000)⟩⟩,
   .regular ⟨.polynomial 21,[298, 4, 16],⟨areaIndex (0,2,8),true,(61843/200000)⟩⟩, .regular ⟨.polynomial 22,[299, 286, 28],⟨areaIndex (0,2,9),true,(349419/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 276, 263],⟨areaIndex (1,3,4),true,(16481/50000)⟩⟩, .regular ⟨.polynomial 44,[277, 22, 254],⟨areaIndex (1,4,9),true,(174693/500000)⟩⟩,
   .regular ⟨.polynomial 24,[46, 271, 28],⟨areaIndex (2,4,5),true,(371369/1000000)⟩⟩, .regular ⟨.polynomial 25,[274, 13, 256],⟨areaIndex (2,4,9),true,(43013/125000)⟩⟩,
   .regular ⟨.polynomial 26,[273, 22, 27],⟨areaIndex (2,5,8),true,(356607/1000000)⟩⟩, .regular ⟨.polynomial 27,[274, 34, 48],⟨areaIndex (2,5,9),true,(82801/200000)⟩⟩,
   .regular ⟨.polynomial 28,[269, 30, 261],⟨areaIndex (3,4,7),true,(286331/1000000)⟩⟩, .regular ⟨.polynomial 29,[262, 260, 29],⟨areaIndex (4,7,9),true,(306179/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(306179/1000000)⟩, ⟨areaIndex (3,4,7),true,(286331/1000000)⟩, ⟨areaIndex (2,5,9),true,(82801/200000)⟩,
   ⟨areaIndex (2,5,8),true,(356607/1000000)⟩, ⟨areaIndex (2,4,9),true,(43013/125000)⟩, ⟨areaIndex (2,4,5),true,(371369/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(174693/500000)⟩, ⟨areaIndex (1,3,4),true,(16481/50000)⟩, ⟨areaIndex (0,2,9),true,(349419/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(61843/200000)⟩, ⟨areaIndex (0,2,4),true,(157959/500000)⟩, ⟨areaIndex (0,1,4),true,(166237/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 50,[11, 295, 23, 46, 255],⟨areaIndex (0,4,7),true,(112569/1000000)⟩⟩, .regular ⟨.polynomial 51,[313, 14, 312, 295, 259],⟨areaIndex (1,2,5),true,(93047/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[314, 8, 13, 291, 257],⟨areaIndex (1,2,4),true,(11993/125000)⟩⟩, .regular ⟨.polynomial 30,[297, 271, 16, 283, 225],⟨areaIndex (1,3,9),true,(20359/200000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 36, 29, 273, 24],⟨areaIndex (2,3,8),true,(146789/1000000)⟩⟩, .regular ⟨.polynomial 52,[296, 38, 59, 282, 27],⟨areaIndex (1,5,7),true,(109703/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[18, 301, 274, 314, 286, 304, 248],⟨areaIndex (0,3,7),true,(29331/250000)⟩⟩, .regular ⟨.polynomial 6,[275, 16, 9, 309, 287, 62, 229],⟨areaIndex (0,8,9),true,(76349/500000)⟩⟩,
   .regular ⟨.polynomial 33,[272, 299, 10, 293, 12, 2, 47],⟨areaIndex (1,7,9),true,(30551/200000)⟩⟩, .regular ⟨.polynomial 46,[56, 288, 278, 19, 311, 14, 47],⟨areaIndex (0,5,8),true,(6029/40000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 287, 11, 8, 295, 22, 49],⟨areaIndex (1,3,7),true,(93393/500000)⟩⟩, .regular ⟨.polynomial 48,[21, 280, 290, 58, 20, 284, 233],⟨areaIndex (0,4,8),true,(98301/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(98301/1000000)⟩, ⟨areaIndex (1,3,7),true,(93393/500000)⟩, ⟨areaIndex (0,5,8),true,(6029/40000)⟩,
   ⟨areaIndex (1,7,9),true,(30551/200000)⟩, ⟨areaIndex (0,8,9),true,(76349/500000)⟩, ⟨areaIndex (0,3,7),true,(29331/250000)⟩,
   ⟨areaIndex (1,5,7),true,(109703/1000000)⟩, ⟨areaIndex (2,3,8),true,(146789/1000000)⟩, ⟨areaIndex (1,3,9),true,(20359/200000)⟩,
   ⟨areaIndex (1,2,4),true,(11993/125000)⟩, ⟨areaIndex (1,2,5),true,(93047/1000000)⟩, ⟨areaIndex (0,4,7),true,(112569/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 35,[9, 45, 297, 24, 303, 285, 259],⟨areaIndex (2,4,7),true,(55767/500000)⟩⟩, .regular ⟨.polynomial 10,[26, 308, 60, 4, 324, 32, 271],⟨areaIndex (5,7,9),true,(80049/500000)⟩⟩,
   .regular ⟨.polynomial 11,[37, 7, 3],⟨areaIndex (0,1,3),true,(431573/1000000)⟩⟩, .regular ⟨.polynomial 36,[38, 14, 300],⟨areaIndex (0,1,4),true,(41629/125000)⟩⟩,
   .regular ⟨.polynomial 37,[39, 311, 7],⟨areaIndex (0,1,9),true,(186609/500000)⟩⟩, .regular ⟨.polynomial 49,[319, 7, 286],⟨areaIndex (0,3,5),true,(13469/40000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 10, 279],⟨areaIndex (0,4,9),true,(343999/1000000)⟩⟩, .regular ⟨.polynomial 39,[304, 13, 53],⟨areaIndex (1,4,5),true,(74033/200000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 11, 6],⟨areaIndex (1,5,9),true,(105639/250000)⟩⟩, .regular ⟨.polynomial 14,[16, 300, 292],⟨areaIndex (2,3,4),true,(332789/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[244, 17, 291],⟨areaIndex (2,5,8),false,(667211/1000000)⟩⟩, .regular ⟨.polynomial 15,[10, 300, 57],⟨areaIndex (2,4,5),true,(92999/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(92999/250000)⟩, ⟨areaIndex (2,5,8),false,(667211/1000000)⟩, ⟨areaIndex (2,3,4),true,(332789/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(105639/250000)⟩, ⟨areaIndex (1,4,5),true,(74033/200000)⟩, ⟨areaIndex (0,4,9),true,(343999/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(13469/40000)⟩, ⟨areaIndex (0,1,9),true,(186609/500000)⟩, ⟨areaIndex (0,1,4),true,(41629/125000)⟩,
   ⟨areaIndex (0,1,3),true,(431573/1000000)⟩, ⟨areaIndex (5,7,9),true,(80049/500000)⟩, ⟨areaIndex (2,4,7),true,(55767/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 17,[36],⟨areaIndex (3,4,5),false,(68091/250000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,5),false,(667211/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,4),false,(157001/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[284, 312, 26, 50, 35, 316, 31],⟨areaIndex (2,7,9),true,(20543/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, true⟩,[283, 19, 323, 51, 12, 9],⟨areaIndex (0,4,7),true,(113201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[284, 20, 324, 52, 330, 9, 293],⟨areaIndex (4,5,7),true,(16787/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[282, 2, 325, 338, 12, 42, 298],⟨areaIndex (3,5,7),true,(356689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[283, 3, 326, 339, 333, 26, 297],⟨areaIndex (3,7,8),true,(100589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[284, 4, 327, 340, 22, 35, 291],⟨areaIndex (5,7,8),true,(18073/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[284, 304, 21, 335, 328, 52, 33],⟨areaIndex (7,8,9),true,(120307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[284, 303, 24, 336, 17, 30, 13],⟨areaIndex (1,8,9),true,(10273/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[284, 296, 27, 23, 347, 32, 324],⟨areaIndex (1,2,8),true,(9351/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(9351/100000)⟩, ⟨areaIndex (1,8,9),true,(10273/62500)⟩, ⟨areaIndex (7,8,9),true,(120307/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(18073/125000)⟩, ⟨areaIndex (3,7,8),true,(100589/1000000)⟩, ⟨areaIndex (3,5,7),true,(356689/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(16787/100000)⟩, ⟨areaIndex (0,4,7),true,(113201/1000000)⟩, ⟨areaIndex (2,7,9),true,(20543/125000)⟩,
   ⟨areaIndex (2,3,4),false,(157001/250000)⟩, ⟨areaIndex (2,4,5),false,(667211/1000000)⟩, ⟨areaIndex (3,4,5),false,(68091/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[283, 5, 30, 25, 283],⟨areaIndex (1,5,7),false,(55837/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[283, 7, 31, 322, 1, 316, 40],⟨areaIndex (2,7,8),true,(24181/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[53, 5, 62, 32, 294, 55],⟨areaIndex (0,5,7),false,(558017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[54, 6, 63, 33, 333, 51, 34],⟨areaIndex (2,3,7),true,(95671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[13, 311, 319, 35, 331, 29, 325],⟨areaIndex (1,7,8),true,(13361/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[263, 10, 318, 1, 353, 26, 352],⟨areaIndex (0,1,7),true,(25543/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[264, 11, 319, 2, 264],⟨areaIndex (2,3,7),false,(457311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 13, 320, 30, 16, 18],⟨areaIndex (3,4,7),false,(481019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[18, 14, 321, 31, 266, 317],⟨areaIndex (3,5,7),false,(153999/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[22, 12, 7, 322, 325, 313, 311],⟨areaIndex (3,7,9),true,(7919/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[2, 309, 14, 317, 340, 43, 337],⟨areaIndex (1,2,8),true,(18723/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 310, 15, 318, 327, 51, 19],⟨areaIndex (2,8,9),true,(159303/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(159303/1000000)⟩, ⟨areaIndex (1,2,8),true,(18723/200000)⟩, ⟨areaIndex (3,7,9),true,(7919/62500)⟩,
   ⟨areaIndex (3,5,7),false,(153999/250000)⟩, ⟨areaIndex (3,4,7),false,(481019/1000000)⟩, ⟨areaIndex (2,3,7),false,(457311/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(25543/200000)⟩, ⟨areaIndex (1,7,8),true,(13361/125000)⟩, ⟨areaIndex (2,3,7),true,(95671/500000)⟩,
   ⟨areaIndex (0,5,7),false,(558017/1000000)⟩, ⟨areaIndex (2,7,8),true,(24181/200000)⟩, ⟨areaIndex (1,5,7),false,(55837/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[3, 15, 16, 317, 298, 9],⟨areaIndex (0,5,8),false,(85973/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[4, 16, 17, 318, 62, 38],⟨areaIndex (1,3,8),true,(36189/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[5, 17, 18, 319, 297, 13],⟨areaIndex (1,5,8),false,(74643/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[292, 310, 317, 320, 44, 349, 346],⟨areaIndex (0,7,8),true,(47889/500000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 20],⟨areaIndex (1,3,5),true,(714327/1000000)⟩⟩, .regular ⟨.polynomial 20,[15, 21],⟨areaIndex (2,3,5),true,(91043/125000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 25, 339],⟨areaIndex (0,1,4),true,(83479/250000)⟩⟩, .regular ⟨.polynomial 43,[363, 26, 42],⟨areaIndex (0,2,4),true,(63547/200000)⟩⟩,
   .regular ⟨.polynomial 21,[364, 4, 18],⟨areaIndex (0,2,8),true,(309683/1000000)⟩⟩, .regular ⟨.polynomial 22,[365, 352, 29],⟨areaIndex (0,2,9),true,(43793/125000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 342, 329],⟨areaIndex (1,3,4),true,(82689/250000)⟩⟩, .regular ⟨.polynomial 44,[343, 24, 320],⟨areaIndex (1,4,9),true,(10949/31250)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(10949/31250)⟩, ⟨areaIndex (1,3,4),true,(82689/250000)⟩, ⟨areaIndex (0,2,9),true,(43793/125000)⟩,
   ⟨areaIndex (0,2,8),true,(309683/1000000)⟩, ⟨areaIndex (0,2,4),true,(63547/200000)⟩, ⟨areaIndex (0,1,4),true,(83479/250000)⟩,
   ⟨areaIndex (2,3,5),true,(91043/125000)⟩, ⟨areaIndex (1,3,5),true,(714327/1000000)⟩, ⟨areaIndex (0,7,8),true,(47889/500000)⟩,
   ⟨areaIndex (1,5,8),false,(74643/100000)⟩, ⟨areaIndex (1,3,8),true,(36189/250000)⟩, ⟨areaIndex (0,5,8),false,(85973/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 24,[47, 337, 30],⟨areaIndex (2,4,5),true,(93101/250000)⟩⟩, .regular ⟨.polynomial 25,[340, 13, 322],⟨areaIndex (2,4,9),true,(345303/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[339, 24, 29],⟨areaIndex (2,5,8),true,(358489/1000000)⟩⟩, .regular ⟨.polynomial 27,[340, 35, 49],⟨areaIndex (2,5,9),true,(208721/500000)⟩⟩,
   .regular ⟨.polynomial 28,[335, 32, 327],⟨areaIndex (3,4,7),true,(286589/1000000)⟩⟩, .regular ⟨.polynomial 29,[328, 326, 31],⟨areaIndex (4,7,9),true,(306307/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 361, 24, 47, 321],⟨areaIndex (0,4,7),true,(113457/1000000)⟩⟩, .regular ⟨.polynomial 51,[379, 14, 378, 361, 325],⟨areaIndex (1,2,5),true,(9311/100000)⟩⟩,
   .regular ⟨.polynomial 45,[380, 8, 13, 357, 323],⟨areaIndex (1,2,4),true,(19257/200000)⟩⟩, .regular ⟨.polynomial 30,[363, 337, 16, 349, 291],⟨areaIndex (1,3,9),true,(101851/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 38, 30, 339, 25],⟨areaIndex (2,3,8),true,(73911/500000)⟩⟩, .regular ⟨.polynomial 52,[362, 40, 60, 348, 28],⟨areaIndex (1,5,7),true,(55261/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(55261/500000)⟩, ⟨areaIndex (2,3,8),true,(73911/500000)⟩, ⟨areaIndex (1,3,9),true,(101851/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(19257/200000)⟩, ⟨areaIndex (1,2,5),true,(9311/100000)⟩, ⟨areaIndex (0,4,7),true,(113457/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(306307/1000000)⟩, ⟨areaIndex (3,4,7),true,(286589/1000000)⟩, ⟨areaIndex (2,5,9),true,(208721/500000)⟩,
   ⟨areaIndex (2,5,8),true,(358489/1000000)⟩, ⟨areaIndex (2,4,9),true,(345303/1000000)⟩, ⟨areaIndex (2,4,5),true,(93101/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 5,[18, 367, 340, 380, 352, 370, 314],⟨areaIndex (0,3,7),true,(587/5000)⟩⟩, .regular ⟨.polynomial 6,[341, 16, 9, 375, 353, 63, 295],⟨areaIndex (0,8,9),true,(76759/500000)⟩⟩,
   .regular ⟨.polynomial 33,[338, 365, 10, 359, 12, 2, 48],⟨areaIndex (1,7,9),true,(154273/1000000)⟩⟩, .regular ⟨.polynomial 46,[57, 354, 344, 19, 377, 14, 48],⟨areaIndex (0,5,8),true,(76033/500000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 353, 11, 8, 361, 22, 50],⟨areaIndex (1,3,7),true,(187617/1000000)⟩⟩, .regular ⟨.polynomial 48,[21, 346, 356, 59, 20, 350, 299],⟨areaIndex (0,4,8),true,(98859/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 47, 363, 24, 369, 351, 325],⟨areaIndex (2,4,7),true,(27957/250000)⟩⟩, .regular ⟨.polynomial 10,[26, 374, 61, 4, 390, 33, 337],⟨areaIndex (5,7,9),true,(161419/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[38, 7, 3],⟨areaIndex (0,1,3),true,(108183/250000)⟩⟩, .regular ⟨.polynomial 36,[39, 14, 366],⟨areaIndex (0,1,4),true,(83543/250000)⟩⟩,
   .regular ⟨.polynomial 37,[40, 377, 7],⟨areaIndex (0,1,9),true,(93747/250000)⟩⟩, .regular ⟨.polynomial 49,[385, 7, 352],⟨areaIndex (0,3,5),true,(169033/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(169033/500000)⟩, ⟨areaIndex (0,1,9),true,(93747/250000)⟩, ⟨areaIndex (0,1,4),true,(83543/250000)⟩,
   ⟨areaIndex (0,1,3),true,(108183/250000)⟩, ⟨areaIndex (5,7,9),true,(161419/1000000)⟩, ⟨areaIndex (2,4,7),true,(27957/250000)⟩,
   ⟨areaIndex (0,4,8),true,(98859/1000000)⟩, ⟨areaIndex (1,3,7),true,(187617/1000000)⟩, ⟨areaIndex (0,5,8),true,(76033/500000)⟩,
   ⟨areaIndex (1,7,9),true,(154273/1000000)⟩, ⟨areaIndex (0,8,9),true,(76759/500000)⟩, ⟨areaIndex (0,3,7),true,(587/5000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 38,[6, 10, 345],⟨areaIndex (0,4,9),true,(345377/1000000)⟩⟩, .regular ⟨.polynomial 39,[370, 13, 55],⟨areaIndex (1,4,5),true,(5803/15625)⟩⟩,
   .regular ⟨.polynomial 40,[14, 11, 6],⟨areaIndex (1,5,9),true,(213107/500000)⟩⟩, .regular ⟨.polynomial 14,[16, 366, 358],⟨areaIndex (2,3,4),true,(166911/500000)⟩⟩,
   .regular ⟨.polynomial 41,[310, 17, 357],⟨areaIndex (2,5,8),false,(333089/500000)⟩⟩, .regular ⟨.polynomial 15,[10, 366, 59],⟨areaIndex (2,4,5),true,(186349/500000)⟩⟩,
   .regular ⟨.polynomial 17,[36],⟨areaIndex (3,4,5),false,(33957/125000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,5),false,(333089/500000)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,4),false,(313651/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[350, 378, 26, 51, 35, 382, 31],⟨areaIndex (2,7,9),true,(16473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, true⟩,[349, 19, 389, 52, 12, 9],⟨areaIndex (0,4,7),true,(113759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[350, 20, 390, 53, 396, 9, 359],⟨areaIndex (4,5,7),true,(168113/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(168113/1000000)⟩, ⟨areaIndex (0,4,7),true,(113759/1000000)⟩, ⟨areaIndex (2,7,9),true,(16473/100000)⟩,
   ⟨areaIndex (2,3,4),false,(313651/500000)⟩, ⟨areaIndex (2,4,5),false,(333089/500000)⟩, ⟨areaIndex (3,4,5),false,(33957/125000)⟩,
   ⟨areaIndex (2,4,5),true,(186349/500000)⟩, ⟨areaIndex (2,5,8),false,(333089/500000)⟩, ⟨areaIndex (2,3,4),true,(166911/500000)⟩,
   ⟨areaIndex (1,5,9),true,(213107/500000)⟩, ⟨areaIndex (1,4,5),true,(5803/15625)⟩, ⟨areaIndex (0,4,9),true,(345377/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[348, 2, 391, 404, 12, 42, 364],⟨areaIndex (3,5,7),true,(178579/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[349, 3, 392, 405, 399, 26, 363],⟨areaIndex (3,7,8),true,(50367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[350, 4, 393, 406, 22, 35, 357],⟨areaIndex (5,7,8),true,(72609/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[350, 370, 21, 401, 394, 53, 33],⟨areaIndex (7,8,9),true,(7523/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[350, 369, 24, 402, 17, 30, 13],⟨areaIndex (1,8,9),true,(82493/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[348, 4, 29, 24, 348],⟨areaIndex (1,5,7),false,(111349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[348, 6, 30, 387, 55, 381, 39],⟨areaIndex (2,7,8),true,(30281/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[52, 4, 62, 31, 359, 54],⟨areaIndex (0,5,7),false,(69561/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[53, 5, 63, 32, 398, 50, 33],⟨areaIndex (2,3,7),true,(192097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[12, 376, 384, 34, 396, 28, 390],⟨areaIndex (1,7,8),true,(107027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[328, 9, 383, 1, 418, 25, 417],⟨areaIndex (0,1,7),true,(63917/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[329, 10, 384, 2, 329],⟨areaIndex (2,3,7),false,(228421/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(228421/500000)⟩, ⟨areaIndex (0,1,7),true,(63917/500000)⟩, ⟨areaIndex (1,7,8),true,(107027/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(192097/1000000)⟩, ⟨areaIndex (0,5,7),false,(69561/125000)⟩, ⟨areaIndex (2,7,8),true,(30281/250000)⟩,
   ⟨areaIndex (1,5,7),false,(111349/250000)⟩, ⟨areaIndex (1,8,9),true,(82493/500000)⟩, ⟨areaIndex (7,8,9),true,(7523/62500)⟩,
   ⟨areaIndex (5,7,8),true,(72609/500000)⟩, ⟨areaIndex (3,7,8),true,(50367/500000)⟩, ⟨areaIndex (3,5,7),true,(178579/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 12, 385, 29, 15, 17],⟨areaIndex (3,4,7),false,(480029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[17, 13, 386, 30, 331, 382],⟨areaIndex (3,5,7),false,(123029/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[21, 11, 7, 387, 390, 378, 376],⟨areaIndex (3,7,9),true,(63409/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[2, 374, 13, 382, 405, 42, 402],⟨areaIndex (1,2,8),true,(93689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 375, 14, 383, 392, 50, 18],⟨areaIndex (2,8,9),true,(79921/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[3, 14, 15, 382, 363, 9],⟨areaIndex (0,5,8),false,(687079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[4, 15, 16, 383, 61, 37],⟨areaIndex (1,3,8),true,(7267/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[5, 16, 17, 384, 362, 13],⟨areaIndex (1,5,8),false,(745663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[357, 375, 382, 385, 43, 414, 411],⟨areaIndex (0,7,8),true,(95787/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 19],⟨areaIndex (1,3,5),true,(714611/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 20],⟨areaIndex (2,3,5),true,(182177/250000)⟩⟩, .regular ⟨.polynomial 42,[12, 24, 404],⟨areaIndex (0,1,4),true,(334593/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(334593/1000000)⟩, ⟨areaIndex (2,3,5),true,(182177/250000)⟩, ⟨areaIndex (1,3,5),true,(714611/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(95787/1000000)⟩, ⟨areaIndex (1,5,8),false,(745663/1000000)⟩, ⟨areaIndex (1,3,8),true,(7267/50000)⟩,
   ⟨areaIndex (0,5,8),false,(687079/1000000)⟩, ⟨areaIndex (2,8,9),true,(79921/500000)⟩, ⟨areaIndex (1,2,8),true,(93689/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(63409/500000)⟩, ⟨areaIndex (3,5,7),false,(123029/200000)⟩, ⟨areaIndex (3,4,7),false,(480029/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 43,[428, 25, 41],⟨areaIndex (0,2,4),true,(318587/1000000)⟩⟩, .regular ⟨.polynomial 21,[429, 4, 18],⟨areaIndex (0,2,8),true,(309911/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[430, 417, 28],⟨areaIndex (0,2,9),true,(35073/100000)⟩⟩, .regular ⟨.polynomial 23,[8, 407, 394],⟨areaIndex (1,3,4),true,(16567/50000)⟩⟩,
   .regular ⟨.polynomial 44,[408, 23, 385],⟨areaIndex (1,4,9),true,(175493/500000)⟩⟩, .regular ⟨.polynomial 24,[46, 402, 29],⟨areaIndex (2,4,5),true,(372941/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[405, 13, 387],⟨areaIndex (2,4,9),true,(172921/500000)⟩⟩, .regular ⟨.polynomial 26,[404, 24, 28],⟨areaIndex (2,5,8),true,(179671/500000)⟩⟩,
   .regular ⟨.polynomial 27,[405, 34, 48],⟨areaIndex (2,5,9),true,(419149/1000000)⟩⟩, .regular ⟨.polynomial 28,[400, 31, 392],⟨areaIndex (3,4,7),true,(143367/500000)⟩⟩,
   .regular ⟨.polynomial 29,[393, 391, 30],⟨areaIndex (4,7,9),true,(4787/15625)⟩⟩, .regular ⟨.polynomial 50,[11, 426, 24, 46, 386],⟨areaIndex (0,4,7),true,(2847/25000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(2847/25000)⟩, ⟨areaIndex (4,7,9),true,(4787/15625)⟩, ⟨areaIndex (3,4,7),true,(143367/500000)⟩,
   ⟨areaIndex (2,5,9),true,(419149/1000000)⟩, ⟨areaIndex (2,5,8),true,(179671/500000)⟩, ⟨areaIndex (2,4,9),true,(172921/500000)⟩,
   ⟨areaIndex (2,4,5),true,(372941/1000000)⟩, ⟨areaIndex (1,4,9),true,(175493/500000)⟩, ⟨areaIndex (1,3,4),true,(16567/50000)⟩,
   ⟨areaIndex (0,2,9),true,(35073/100000)⟩, ⟨areaIndex (0,2,8),true,(309911/1000000)⟩, ⟨areaIndex (0,2,4),true,(318587/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 51,[444, 14, 443, 426, 390],⟨areaIndex (1,2,5),true,(93143/1000000)⟩⟩, .regular ⟨.polynomial 45,[445, 8, 13, 422, 388],⟨areaIndex (1,2,4),true,(96467/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[428, 402, 16, 414, 356],⟨areaIndex (1,3,9),true,(2547/25000)⟩⟩, .regular ⟨.polynomial 31,[16, 37, 30, 404, 25],⟨areaIndex (2,3,8),true,(37093/250000)⟩⟩,
   .regular ⟨.polynomial 52,[427, 39, 59, 413, 28],⟨areaIndex (1,5,7),true,(1109/10000)⟩⟩, .regular ⟨.polynomial 5,[18, 432, 405, 445, 417, 435, 379],⟨areaIndex (0,3,7),true,(117439/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[406, 16, 9, 440, 418, 62, 360],⟨areaIndex (0,8,9),true,(1539/10000)⟩⟩, .regular ⟨.polynomial 33,[403, 430, 10, 424, 12, 2, 47],⟨areaIndex (1,7,9),true,(38759/250000)⟩⟩,
   .regular ⟨.polynomial 46,[56, 419, 409, 19, 442, 14, 47],⟨areaIndex (0,5,8),true,(152641/1000000)⟩⟩, .regular ⟨.polynomial 8,[17, 418, 11, 8, 426, 22, 49],⟨areaIndex (1,3,7),true,(7523/40000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 411, 421, 58, 20, 415, 364],⟨areaIndex (0,4,8),true,(99107/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 46, 428, 24, 434, 416, 390],⟨areaIndex (2,4,7),true,(111973/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(111973/1000000)⟩, ⟨areaIndex (0,4,8),true,(99107/1000000)⟩, ⟨areaIndex (1,3,7),true,(7523/40000)⟩,
   ⟨areaIndex (0,5,8),true,(152641/1000000)⟩, ⟨areaIndex (1,7,9),true,(38759/250000)⟩, ⟨areaIndex (0,8,9),true,(1539/10000)⟩,
   ⟨areaIndex (0,3,7),true,(117439/1000000)⟩, ⟨areaIndex (1,5,7),true,(1109/10000)⟩, ⟨areaIndex (2,3,8),true,(37093/250000)⟩,
   ⟨areaIndex (1,3,9),true,(2547/25000)⟩, ⟨areaIndex (1,2,4),true,(96467/1000000)⟩, ⟨areaIndex (1,2,5),true,(93143/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 10,[26, 439, 60, 4, 455, 33, 402],⟨areaIndex (5,7,9),true,(162041/1000000)⟩⟩, .regular ⟨.polynomial 11,[38, 7, 3],⟨areaIndex (0,1,3),true,(108337/250000)⟩⟩,
   .regular ⟨.polynomial 36,[39, 14, 431],⟨areaIndex (0,1,4),true,(167357/500000)⟩⟩, .regular ⟨.polynomial 37,[40, 442, 7],⟨areaIndex (0,1,9),true,(37587/100000)⟩⟩,
   .regular ⟨.polynomial 49,[450, 7, 417],⟨areaIndex (0,3,5),true,(338641/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 10, 410],⟨areaIndex (0,4,9),true,(346007/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[435, 13, 54],⟨areaIndex (1,4,5),true,(372013/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 11, 6],⟨areaIndex (1,5,9),true,(427977/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 431, 423],⟨areaIndex (2,3,4),true,(83593/250000)⟩⟩, .regular ⟨.polynomial 41,[375, 17, 422],⟨areaIndex (2,5,8),false,(166407/250000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 431, 58],⟨areaIndex (2,4,5),true,(186543/500000)⟩⟩, .regular ⟨.polynomial 17,[36],⟨areaIndex (3,4,5),false,(67823/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(67823/250000)⟩, ⟨areaIndex (2,4,5),true,(186543/500000)⟩, ⟨areaIndex (2,5,8),false,(166407/250000)⟩,
   ⟨areaIndex (2,3,4),true,(83593/250000)⟩, ⟨areaIndex (1,5,9),true,(427977/1000000)⟩, ⟨areaIndex (1,4,5),true,(372013/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(346007/1000000)⟩, ⟨areaIndex (0,3,5),true,(338641/1000000)⟩, ⟨areaIndex (0,1,9),true,(37587/100000)⟩,
   ⟨areaIndex (0,1,4),true,(167357/500000)⟩, ⟨areaIndex (0,1,3),true,(108337/250000)⟩, ⟨areaIndex (5,7,9),true,(162041/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,5),false,(166407/250000)⟩⟩, .regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,4),false,(313457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[415, 443, 26, 51, 35, 447, 31],⟨areaIndex (2,7,9),true,(82451/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, true⟩,[414, 19, 454, 52, 12, 9],⟨areaIndex (0,4,7),true,(114019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[415, 20, 455, 53, 461, 9, 424],⟨areaIndex (4,5,7),true,(84117/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[413, 2, 456, 469, 12, 42, 429],⟨areaIndex (3,5,7),true,(357369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[414, 3, 457, 470, 464, 26, 428],⟨areaIndex (3,7,8),true,(25203/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[415, 4, 458, 471, 22, 35, 422],⟨areaIndex (5,7,8),true,(72749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[415, 435, 21, 466, 459, 53, 33],⟨areaIndex (7,8,9),true,(60199/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[415, 434, 24, 467, 17, 30, 13],⟨areaIndex (1,8,9),true,(20661/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[413, 4, 29, 24, 413],⟨areaIndex (1,5,7),false,(444727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[413, 6, 30, 452, 55, 446, 39],⟨areaIndex (2,7,8),true,(30307/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(30307/250000)⟩, ⟨areaIndex (1,5,7),false,(444727/1000000)⟩, ⟨areaIndex (1,8,9),true,(20661/125000)⟩,
   ⟨areaIndex (7,8,9),true,(60199/500000)⟩, ⟨areaIndex (5,7,8),true,(72749/500000)⟩, ⟨areaIndex (3,7,8),true,(25203/250000)⟩,
   ⟨areaIndex (3,5,7),true,(357369/1000000)⟩, ⟨areaIndex (4,5,7),true,(84117/500000)⟩, ⟨areaIndex (0,4,7),true,(114019/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(82451/500000)⟩, ⟨areaIndex (2,3,4),false,(313457/500000)⟩, ⟨areaIndex (2,4,5),false,(166407/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[52, 4, 62, 31, 424, 54],⟨areaIndex (0,5,7),false,(111139/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[53, 5, 63, 32, 463, 50, 33],⟨areaIndex (2,3,7),true,(1203/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[12, 441, 449, 34, 461, 28, 455],⟨areaIndex (1,7,8),true,(107103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[393, 9, 448, 1, 483, 25, 482],⟨areaIndex (0,1,7),true,(127897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[394, 10, 449, 2, 394],⟨areaIndex (2,3,7),false,(456631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 12, 450, 29, 15, 17],⟨areaIndex (3,4,7),false,(959/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[17, 13, 451, 30, 396, 447],⟨areaIndex (3,5,7),false,(307353/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[21, 11, 7, 452, 455, 443, 441],⟨areaIndex (3,7,9),true,(203/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[2, 439, 13, 447, 470, 42, 467],⟨areaIndex (1,2,8),true,(2929/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 440, 14, 448, 457, 50, 18],⟨areaIndex (2,8,9),true,(20013/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[3, 14, 15, 447, 428, 9],⟨areaIndex (0,5,8),false,(686709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[4, 15, 16, 448, 61, 37],⟨areaIndex (1,3,8),true,(2913/20000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(2913/20000)⟩, ⟨areaIndex (0,5,8),false,(686709/1000000)⟩, ⟨areaIndex (2,8,9),true,(20013/125000)⟩,
   ⟨areaIndex (1,2,8),true,(2929/31250)⟩, ⟨areaIndex (3,7,9),true,(203/1600)⟩, ⟨areaIndex (3,5,7),false,(307353/500000)⟩,
   ⟨areaIndex (3,4,7),false,(959/2000)⟩, ⟨areaIndex (2,3,7),false,(456631/1000000)⟩, ⟨areaIndex (0,1,7),true,(127897/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(107103/1000000)⟩, ⟨areaIndex (2,3,7),true,(1203/6250)⟩, ⟨areaIndex (0,5,7),false,(111139/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[5, 16, 17, 449, 427, 13],⟨areaIndex (1,5,8),false,(745261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[422, 440, 447, 450, 43, 479, 476],⟨areaIndex (0,7,8),true,(95791/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 19],⟨areaIndex (1,3,5),true,(142953/200000)⟩⟩, .regular ⟨.polynomial 20,[15, 20],⟨areaIndex (2,3,5),true,(72889/100000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 24, 469],⟨areaIndex (0,1,4),true,(83729/250000)⟩⟩, .regular ⟨.polynomial 43,[493, 25, 41],⟨areaIndex (0,2,4),true,(19937/62500)⟩⟩,
   .regular ⟨.polynomial 21,[494, 4, 18],⟨areaIndex (0,2,8),true,(310019/1000000)⟩⟩, .regular ⟨.polynomial 22,[495, 482, 28],⟨areaIndex (0,2,9),true,(175451/500000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 472, 459],⟨areaIndex (1,3,4),true,(6633/20000)⟩⟩, .regular ⟨.polynomial 44,[473, 23, 450],⟨areaIndex (1,4,9),true,(43911/125000)⟩⟩,
   .regular ⟨.polynomial 24,[46, 467, 29],⟨areaIndex (2,4,5),true,(373207/1000000)⟩⟩, .regular ⟨.polynomial 25,[470, 13, 452],⟨areaIndex (2,4,9),true,(43263/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(43263/125000)⟩, ⟨areaIndex (2,4,5),true,(373207/1000000)⟩, ⟨areaIndex (1,4,9),true,(43911/125000)⟩,
   ⟨areaIndex (1,3,4),true,(6633/20000)⟩, ⟨areaIndex (0,2,9),true,(175451/500000)⟩, ⟨areaIndex (0,2,8),true,(310019/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(19937/62500)⟩, ⟨areaIndex (0,1,4),true,(83729/250000)⟩, ⟨areaIndex (2,3,5),true,(72889/100000)⟩,
   ⟨areaIndex (1,3,5),true,(142953/200000)⟩, ⟨areaIndex (0,7,8),true,(95791/1000000)⟩, ⟨areaIndex (1,5,8),false,(745261/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 26,[469, 24, 28],⟨areaIndex (2,5,8),true,(179863/500000)⟩⟩, .regular ⟨.polynomial 27,[470, 34, 48],⟨areaIndex (2,5,9),true,(419943/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[465, 31, 457],⟨areaIndex (3,4,7),true,(71703/250000)⟩⟩, .regular ⟨.polynomial 29,[458, 456, 30],⟨areaIndex (4,7,9),true,(153199/500000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 491, 24, 46, 451],⟨areaIndex (0,4,7),true,(114081/1000000)⟩⟩, .regular ⟨.polynomial 51,[509, 14, 508, 491, 455],⟨areaIndex (1,2,5),true,(93161/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[510, 8, 13, 487, 453],⟨areaIndex (1,2,4),true,(19311/200000)⟩⟩, .regular ⟨.polynomial 30,[493, 467, 16, 479, 421],⟨areaIndex (1,3,9),true,(12737/125000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 37, 30, 469, 25],⟨areaIndex (2,3,8),true,(74329/500000)⟩⟩, .regular ⟨.polynomial 52,[492, 39, 59, 478, 28],⟨areaIndex (1,5,7),true,(6943/62500)⟩⟩,
   .regular ⟨.polynomial 5,[18, 497, 470, 510, 482, 500, 444],⟨areaIndex (0,3,7),true,(58729/500000)⟩⟩, .regular ⟨.polynomial 6,[471, 16, 9, 505, 483, 62, 425],⟨areaIndex (0,8,9),true,(77037/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(77037/500000)⟩, ⟨areaIndex (0,3,7),true,(58729/500000)⟩, ⟨areaIndex (1,5,7),true,(6943/62500)⟩,
   ⟨areaIndex (2,3,8),true,(74329/500000)⟩, ⟨areaIndex (1,3,9),true,(12737/125000)⟩, ⟨areaIndex (1,2,4),true,(19311/200000)⟩,
   ⟨areaIndex (1,2,5),true,(93161/1000000)⟩, ⟨areaIndex (0,4,7),true,(114081/1000000)⟩, ⟨areaIndex (4,7,9),true,(153199/500000)⟩,
   ⟨areaIndex (3,4,7),true,(71703/250000)⟩, ⟨areaIndex (2,5,9),true,(419943/1000000)⟩, ⟨areaIndex (2,5,8),true,(179863/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 33,[468, 495, 10, 489, 12, 2, 47],⟨areaIndex (1,7,9),true,(19427/125000)⟩⟩, .regular ⟨.polynomial 46,[56, 484, 474, 19, 507, 14, 47],⟨areaIndex (0,5,8),true,(3823/25000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 483, 11, 8, 491, 22, 49],⟨areaIndex (1,3,7),true,(94159/500000)⟩⟩, .regular ⟨.polynomial 48,[21, 476, 486, 58, 20, 480, 429],⟨areaIndex (0,4,8),true,(99219/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 46, 493, 24, 499, 481, 455],⟨areaIndex (2,4,7),true,(56021/500000)⟩⟩, .regular ⟨.polynomial 10,[26, 504, 60, 4, 520, 33, 467],⟨areaIndex (5,7,9),true,(5073/31250)⟩⟩,
   .regular ⟨.polynomial 11,[38, 7, 3],⟨areaIndex (0,1,3),true,(433673/1000000)⟩⟩, .regular ⟨.polynomial 36,[39, 14, 496],⟨areaIndex (0,1,4),true,(167489/500000)⟩⟩,
   .regular ⟨.polynomial 37,[40, 507, 7],⟨areaIndex (0,1,9),true,(376313/1000000)⟩⟩, .regular ⟨.polynomial 49,[515, 7, 482],⟨areaIndex (0,3,5),true,(8473/25000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 10, 475],⟨areaIndex (0,4,9),true,(346293/1000000)⟩⟩, .regular ⟨.polynomial 39,[500, 13, 54],⟨areaIndex (1,4,5),true,(186161/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(186161/500000)⟩, ⟨areaIndex (0,4,9),true,(346293/1000000)⟩, ⟨areaIndex (0,3,5),true,(8473/25000)⟩,
   ⟨areaIndex (0,1,9),true,(376313/1000000)⟩, ⟨areaIndex (0,1,4),true,(167489/500000)⟩, ⟨areaIndex (0,1,3),true,(433673/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(5073/31250)⟩, ⟨areaIndex (2,4,7),true,(56021/500000)⟩, ⟨areaIndex (0,4,8),true,(99219/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(94159/500000)⟩, ⟨areaIndex (0,5,8),true,(3823/25000)⟩, ⟨areaIndex (1,7,9),true,(19427/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 40,[14, 11, 6],⟨areaIndex (1,5,9),true,(10721/25000)⟩⟩, .regular ⟨.polynomial 14,[16, 496, 488],⟨areaIndex (2,3,4),true,(167329/500000)⟩⟩,
   .regular ⟨.polynomial 41,[440, 17, 487],⟨areaIndex (2,5,8),false,(332671/500000)⟩⟩, .regular ⟨.polynomial 15,[10, 496, 58],⟨areaIndex (2,4,5),true,(93319/250000)⟩⟩,
   .regular ⟨.polynomial 17,[36],⟨areaIndex (3,4,5),false,(27111/100000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,5),false,(332671/500000)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,4),false,(156681/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[480, 508, 26, 51, 35, 512, 31],⟨areaIndex (2,7,9),true,(82493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, true⟩,[479, 19, 519, 52, 12, 9],⟨areaIndex (0,4,7),true,(22829/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[480, 20, 520, 53, 526, 9, 489],⟨areaIndex (4,5,7),true,(33659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[478, 2, 521, 534, 12, 42, 494],⟨areaIndex (3,5,7),true,(11171/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[479, 3, 522, 535, 529, 26, 493],⟨areaIndex (3,7,8),true,(25213/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(25213/250000)⟩, ⟨areaIndex (3,5,7),true,(11171/31250)⟩, ⟨areaIndex (4,5,7),true,(33659/200000)⟩,
   ⟨areaIndex (0,4,7),true,(22829/200000)⟩, ⟨areaIndex (2,7,9),true,(82493/500000)⟩, ⟨areaIndex (2,3,4),false,(156681/250000)⟩,
   ⟨areaIndex (2,4,5),false,(332671/500000)⟩, ⟨areaIndex (3,4,5),false,(27111/100000)⟩, ⟨areaIndex (2,4,5),true,(93319/250000)⟩,
   ⟨areaIndex (2,5,8),false,(332671/500000)⟩, ⟨areaIndex (2,3,4),true,(167329/500000)⟩, ⟨areaIndex (1,5,9),true,(10721/25000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[480, 4, 523, 536, 22, 35, 487],⟨areaIndex (5,7,8),true,(145629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[480, 500, 21, 531, 524, 53, 33],⟨areaIndex (7,8,9),true,(120413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[480, 499, 24, 532, 17, 30, 13],⟨areaIndex (1,8,9),true,(165439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[478, 4, 29, 24, 478],⟨areaIndex (1,5,7),false,(444381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[478, 6, 30, 517, 55, 511, 39],⟨areaIndex (2,7,8),true,(30319/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[52, 4, 62, 31, 489, 54],⟨areaIndex (0,5,7),false,(6941/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[53, 5, 63, 32, 528, 50, 33],⟨areaIndex (2,3,7),true,(192681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[12, 506, 514, 34, 526, 28, 520],⟨areaIndex (1,7,8),true,(13393/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[458, 9, 513, 1, 548, 25, 547],⟨areaIndex (0,1,7),true,(127931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[459, 10, 514, 2, 459],⟨areaIndex (2,3,7),false,(28533/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 12, 515, 29, 15, 17],⟨areaIndex (3,4,7),false,(239619/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[17, 13, 516, 30, 461, 512],⟨areaIndex (3,5,7),false,(307243/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(307243/500000)⟩, ⟨areaIndex (3,4,7),false,(239619/500000)⟩, ⟨areaIndex (2,3,7),false,(28533/62500)⟩,
   ⟨areaIndex (0,1,7),true,(127931/1000000)⟩, ⟨areaIndex (1,7,8),true,(13393/125000)⟩, ⟨areaIndex (2,3,7),true,(192681/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(6941/12500)⟩, ⟨areaIndex (2,7,8),true,(30319/250000)⟩, ⟨areaIndex (1,5,7),false,(444381/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(165439/1000000)⟩, ⟨areaIndex (7,8,9),true,(120413/1000000)⟩, ⟨areaIndex (5,7,8),true,(145629/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[21, 11, 7, 517, 520, 508, 506],⟨areaIndex (3,7,9),true,(126903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[2, 504, 13, 512, 535, 42, 532],⟨areaIndex (1,2,8),true,(23437/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 505, 14, 513, 522, 50, 18],⟨areaIndex (2,8,9),true,(160233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[3, 14, 15, 512, 493, 9],⟨areaIndex (0,5,8),false,(17163/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[4, 15, 16, 513, 61, 37],⟨areaIndex (1,3,8),true,(145811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[5, 16, 17, 514, 492, 13],⟨areaIndex (1,5,8),false,(745057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[487, 505, 512, 515, 43, 544, 541],⟨areaIndex (0,7,8),true,(95793/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 19],⟨areaIndex (1,3,5),true,(357423/500000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 20],⟨areaIndex (2,3,5),true,(364489/500000)⟩⟩, .regular ⟨.polynomial 42,[12, 24, 534],⟨areaIndex (0,1,4),true,(83769/250000)⟩⟩,
   .regular ⟨.polynomial 43,[558, 25, 41],⟨areaIndex (0,2,4),true,(319187/1000000)⟩⟩, .regular ⟨.polynomial 21,[559, 4, 18],⟨areaIndex (0,2,8),true,(310069/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(310069/1000000)⟩, ⟨areaIndex (0,2,4),true,(319187/1000000)⟩, ⟨areaIndex (0,1,4),true,(83769/250000)⟩,
   ⟨areaIndex (2,3,5),true,(364489/500000)⟩, ⟨areaIndex (1,3,5),true,(357423/500000)⟩, ⟨areaIndex (0,7,8),true,(95793/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(745057/1000000)⟩, ⟨areaIndex (1,3,8),true,(145811/1000000)⟩, ⟨areaIndex (0,5,8),false,(17163/25000)⟩,
   ⟨areaIndex (2,8,9),true,(160233/1000000)⟩, ⟨areaIndex (1,2,8),true,(23437/250000)⟩, ⟨areaIndex (3,7,9),true,(126903/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 22,[560, 547, 28],⟨areaIndex (0,2,9),true,(175493/500000)⟩⟩, .regular ⟨.polynomial 23,[8, 537, 524],⟨areaIndex (1,3,4),true,(331811/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[538, 23, 515],⟨areaIndex (1,4,9),true,(351439/1000000)⟩⟩, .regular ⟨.polynomial 24,[46, 532, 29],⟨areaIndex (2,4,5),true,(373337/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[535, 13, 517],⟨areaIndex (2,4,9),true,(346233/1000000)⟩⟩, .regular ⟨.polynomial 26,[534, 24, 28],⟨areaIndex (2,5,8),true,(71981/200000)⟩⟩,
   .regular ⟨.polynomial 27,[535, 34, 48],⟨areaIndex (2,5,9),true,(210161/500000)⟩⟩, .regular ⟨.polynomial 28,[530, 31, 522],⟨areaIndex (3,4,7),true,(71713/250000)⟩⟩,
   .regular ⟨.polynomial 29,[523, 521, 30],⟨areaIndex (4,7,9),true,(306413/1000000)⟩⟩, .regular ⟨.polynomial 50,[11, 556, 24, 46, 516],⟨areaIndex (0,4,7),true,(1784/15625)⟩⟩,
   .regular ⟨.polynomial 51,[574, 14, 573, 556, 520],⟨areaIndex (1,2,5),true,(9317/100000)⟩⟩, .regular ⟨.polynomial 45,[575, 8, 13, 552, 518],⟨areaIndex (1,2,4),true,(96599/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(96599/1000000)⟩, ⟨areaIndex (1,2,5),true,(9317/100000)⟩, ⟨areaIndex (0,4,7),true,(1784/15625)⟩,
   ⟨areaIndex (4,7,9),true,(306413/1000000)⟩, ⟨areaIndex (3,4,7),true,(71713/250000)⟩, ⟨areaIndex (2,5,9),true,(210161/500000)⟩,
   ⟨areaIndex (2,5,8),true,(71981/200000)⟩, ⟨areaIndex (2,4,9),true,(346233/1000000)⟩, ⟨areaIndex (2,4,5),true,(373337/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(351439/1000000)⟩, ⟨areaIndex (1,3,4),true,(331811/1000000)⟩, ⟨areaIndex (0,2,9),true,(175493/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 30,[558, 532, 16, 544, 486],⟨areaIndex (1,3,9),true,(6369/62500)⟩⟩, .regular ⟨.polynomial 31,[16, 37, 30, 534, 25],⟨areaIndex (2,3,8),true,(37201/250000)⟩⟩,
   .regular ⟨.polynomial 52,[557, 39, 59, 543, 28],⟨areaIndex (1,5,7),true,(111183/1000000)⟩⟩, .regular ⟨.polynomial 5,[18, 562, 535, 575, 547, 565, 509],⟨areaIndex (0,3,7),true,(29367/250000)⟩⟩,
   .regular ⟨.polynomial 6,[536, 16, 9, 570, 548, 62, 490],⟨areaIndex (0,8,9),true,(154157/1000000)⟩⟩, .regular ⟨.polynomial 33,[533, 560, 10, 554, 12, 2, 47],⟨areaIndex (1,7,9),true,(155607/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[56, 549, 539, 19, 572, 14, 47],⟨areaIndex (0,5,8),true,(4783/31250)⟩⟩, .regular ⟨.polynomial 8,[17, 548, 11, 8, 556, 22, 49],⟨areaIndex (1,3,7),true,(188443/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 541, 551, 58, 20, 545, 494],⟨areaIndex (0,4,8),true,(12409/125000)⟩⟩, .regular ⟨.polynomial 35,[9, 46, 558, 24, 564, 546, 520],⟨areaIndex (2,4,7),true,(112077/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[26, 569, 60, 4, 585, 33, 532],⟨areaIndex (5,7,9),true,(81241/500000)⟩⟩, .regular ⟨.polynomial 11,[38, 7, 3],⟨areaIndex (0,1,3),true,(216921/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(216921/500000)⟩, ⟨areaIndex (5,7,9),true,(81241/500000)⟩, ⟨areaIndex (2,4,7),true,(112077/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(12409/125000)⟩, ⟨areaIndex (1,3,7),true,(188443/1000000)⟩, ⟨areaIndex (0,5,8),true,(4783/31250)⟩,
   ⟨areaIndex (1,7,9),true,(155607/1000000)⟩, ⟨areaIndex (0,8,9),true,(154157/1000000)⟩, ⟨areaIndex (0,3,7),true,(29367/250000)⟩,
   ⟨areaIndex (1,5,7),true,(111183/1000000)⟩, ⟨areaIndex (2,3,8),true,(37201/250000)⟩, ⟨areaIndex (1,3,9),true,(6369/62500)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 36,[39, 14, 561],⟨areaIndex (0,1,4),true,(335107/1000000)⟩⟩, .regular ⟨.polynomial 37,[40, 572, 7],⟨areaIndex (0,1,9),true,(188269/500000)⟩⟩,
   .regular ⟨.polynomial 49,[580, 7, 547],⟨areaIndex (0,3,5),true,(21191/62500)⟩⟩, .regular ⟨.polynomial 38,[6, 10, 540],⟨areaIndex (0,4,9),true,(346429/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[565, 13, 54],⟨areaIndex (1,4,5),true,(186239/500000)⟩⟩, .regular ⟨.polynomial 40,[14, 11, 6],⟨areaIndex (1,5,9),true,(53659/125000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 561, 553],⟨areaIndex (2,3,4),true,(83701/250000)⟩⟩, .regular ⟨.polynomial 41,[505, 17, 552],⟨areaIndex (2,5,8),false,(166299/250000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 561, 58],⟨areaIndex (2,4,5),true,(93343/250000)⟩⟩, .regular ⟨.polynomial 17,[36],⟨areaIndex (3,4,5),false,(135511/500000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,5),false,(166299/250000)⟩⟩, .regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,4),false,(156657/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(156657/250000)⟩, ⟨areaIndex (2,4,5),false,(166299/250000)⟩, ⟨areaIndex (3,4,5),false,(135511/500000)⟩,
   ⟨areaIndex (2,4,5),true,(93343/250000)⟩, ⟨areaIndex (2,5,8),false,(166299/250000)⟩, ⟨areaIndex (2,3,4),true,(83701/250000)⟩,
   ⟨areaIndex (1,5,9),true,(53659/125000)⟩, ⟨areaIndex (1,4,5),true,(186239/500000)⟩, ⟨areaIndex (0,4,9),true,(346429/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(21191/62500)⟩, ⟨areaIndex (0,1,9),true,(188269/500000)⟩, ⟨areaIndex (0,1,4),true,(335107/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[545, 573, 26, 51, 35, 577, 31],⟨areaIndex (2,7,9),true,(41257/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, true⟩,[544, 19, 584, 52, 12, 9],⟨areaIndex (0,4,7),true,(114207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[545, 20, 585, 53, 591, 9, 554],⟨areaIndex (4,5,7),true,(168327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[543, 2, 586, 599, 12, 42, 559],⟨areaIndex (3,5,7),true,(178761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[544, 3, 587, 600, 594, 26, 558],⟨areaIndex (3,7,8),true,(100873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[545, 4, 588, 601, 22, 35, 552],⟨areaIndex (5,7,8),true,(36423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[545, 565, 21, 596, 589, 53, 33],⟨areaIndex (7,8,9),true,(6021/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[545, 564, 24, 597, 17, 30, 13],⟨areaIndex (1,8,9),true,(82757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[543, 4, 29, 24, 543],⟨areaIndex (1,5,7),false,(222103/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[543, 6, 30, 582, 55, 576, 39],⟨areaIndex (2,7,8),true,(121299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[52, 4, 62, 31, 554, 54],⟨areaIndex (0,5,7),false,(555067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[53, 5, 63, 32, 593, 50, 33],⟨areaIndex (2,3,7),true,(38557/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(38557/200000)⟩, ⟨areaIndex (0,5,7),false,(555067/1000000)⟩, ⟨areaIndex (2,7,8),true,(121299/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(222103/500000)⟩, ⟨areaIndex (1,8,9),true,(82757/500000)⟩, ⟨areaIndex (7,8,9),true,(6021/50000)⟩,
   ⟨areaIndex (5,7,8),true,(36423/250000)⟩, ⟨areaIndex (3,7,8),true,(100873/1000000)⟩, ⟨areaIndex (3,5,7),true,(178761/500000)⟩,
   ⟨areaIndex (4,5,7),true,(168327/1000000)⟩, ⟨areaIndex (0,4,7),true,(114207/1000000)⟩, ⟨areaIndex (2,7,9),true,(41257/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[12, 571, 579, 34, 591, 28, 585],⟨areaIndex (1,7,8),true,(21433/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[523, 9, 578, 1, 613, 25, 612],⟨areaIndex (0,1,7),true,(31987/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[524, 10, 579, 2, 524],⟨areaIndex (2,3,7),false,(228239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[525, 11, 580, 3, 20, 16],⟨areaIndex (2,4,7),false,(300453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 13, 581, 30, 16, 18],⟨areaIndex (3,4,7),false,(239553/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[18, 14, 582, 31, 527, 578],⟨areaIndex (3,5,7),false,(307187/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[22, 12, 8, 583, 586, 574, 572],⟨areaIndex (3,7,9),true,(126917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 570, 14, 578, 587, 50, 18],⟨areaIndex (2,8,9),true,(80149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[2, 14, 15, 577, 558, 9],⟨areaIndex (0,5,8),false,(343211/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 15, 16, 578, 61, 37],⟨areaIndex (1,3,8),true,(72947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[4, 16, 17, 579, 557, 13],⟨areaIndex (1,5,8),false,(93119/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[552, 570, 577, 580, 43, 609, 606],⟨areaIndex (0,7,8),true,(19159/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(19159/200000)⟩, ⟨areaIndex (1,5,8),false,(93119/125000)⟩, ⟨areaIndex (1,3,8),true,(72947/500000)⟩,
   ⟨areaIndex (0,5,8),false,(343211/500000)⟩, ⟨areaIndex (2,8,9),true,(80149/500000)⟩, ⟨areaIndex (3,7,9),true,(126917/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(307187/500000)⟩, ⟨areaIndex (3,4,7),false,(239553/500000)⟩, ⟨areaIndex (2,4,7),false,(300453/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(228239/500000)⟩, ⟨areaIndex (0,1,7),true,(31987/250000)⟩, ⟨areaIndex (1,7,8),true,(21433/200000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 19,[11, 19],⟨areaIndex (1,3,5),true,(89361/125000)⟩⟩, .regular ⟨.polynomial 20,[15, 20],⟨areaIndex (2,3,5),true,(364511/500000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 24, 599],⟨areaIndex (0,1,4),true,(67031/200000)⟩⟩, .regular ⟨.polynomial 43,[623, 25, 41],⟨areaIndex (0,2,4),true,(79821/250000)⟩⟩,
   .regular ⟨.polynomial 21,[624, 4, 18],⟨areaIndex (0,2,8),true,(155047/500000)⟩⟩, .regular ⟨.polynomial 22,[625, 612, 28],⟨areaIndex (0,2,9),true,(87757/250000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 602, 589],⟨areaIndex (1,3,4),true,(165947/500000)⟩⟩, .regular ⟨.polynomial 44,[603, 23, 580],⟨areaIndex (1,4,9),true,(175757/500000)⟩⟩,
   .regular ⟨.polynomial 24,[46, 597, 29],⟨areaIndex (2,4,5),true,(93351/250000)⟩⟩, .regular ⟨.polynomial 25,[600, 13, 582],⟨areaIndex (2,4,9),true,(173149/500000)⟩⟩,
   .regular ⟨.polynomial 26,[599, 24, 28],⟨areaIndex (2,5,8),true,(359991/1000000)⟩⟩, .regular ⟨.polynomial 27,[600, 34, 48],⟨areaIndex (2,5,9),true,(42051/100000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(42051/100000)⟩, ⟨areaIndex (2,5,8),true,(359991/1000000)⟩, ⟨areaIndex (2,4,9),true,(173149/500000)⟩,
   ⟨areaIndex (2,4,5),true,(93351/250000)⟩, ⟨areaIndex (1,4,9),true,(175757/500000)⟩, ⟨areaIndex (1,3,4),true,(165947/500000)⟩,
   ⟨areaIndex (0,2,9),true,(87757/250000)⟩, ⟨areaIndex (0,2,8),true,(155047/500000)⟩, ⟨areaIndex (0,2,4),true,(79821/250000)⟩,
   ⟨areaIndex (0,1,4),true,(67031/200000)⟩, ⟨areaIndex (2,3,5),true,(364511/500000)⟩, ⟨areaIndex (1,3,5),true,(89361/125000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 28,[595, 31, 587],⟨areaIndex (3,4,7),true,(286873/1000000)⟩⟩, .regular ⟨.polynomial 29,[588, 586, 30],⟨areaIndex (4,7,9),true,(15321/50000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 621, 24, 46, 581],⟨areaIndex (0,4,7),true,(114223/1000000)⟩⟩, .regular ⟨.polynomial 51,[639, 14, 638, 621, 585],⟨areaIndex (1,2,5),true,(3727/40000)⟩⟩,
   .regular ⟨.polynomial 45,[640, 8, 13, 617, 583],⟨areaIndex (1,2,4),true,(4831/50000)⟩⟩, .regular ⟨.polynomial 53,[16, 36, 57, 598, 23],⟨areaIndex (1,3,8),true,(145901/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 37, 30, 599, 24],⟨areaIndex (2,3,8),true,(148879/1000000)⟩⟩, .regular ⟨.polynomial 32,[642, 17, 52, 3, 578],⟨areaIndex (0,2,5),true,(100377/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[0, 600, 53, 8, 554],⟨areaIndex (0,5,9),true,(23509/125000)⟩⟩, .regular ⟨.polynomial 52,[624, 41, 61, 610, 30],⟨areaIndex (1,5,7),true,(111231/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[20, 629, 602, 642, 614, 632, 576],⟨areaIndex (0,3,7),true,(3671/31250)⟩⟩, .regular ⟨.polynomial 6,[603, 18, 11, 637, 615, 64, 557],⟨areaIndex (0,8,9),true,(77099/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(77099/500000)⟩, ⟨areaIndex (0,3,7),true,(3671/31250)⟩, ⟨areaIndex (1,5,7),true,(111231/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(23509/125000)⟩, ⟨areaIndex (0,2,5),true,(100377/1000000)⟩, ⟨areaIndex (2,3,8),true,(148879/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(145901/1000000)⟩, ⟨areaIndex (1,2,4),true,(4831/50000)⟩, ⟨areaIndex (1,2,5),true,(3727/40000)⟩,
   ⟨areaIndex (0,4,7),true,(114223/1000000)⟩, ⟨areaIndex (4,7,9),true,(15321/50000)⟩, ⟨areaIndex (3,4,7),true,(286873/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 33,[600, 627, 12, 621, 14, 2, 49],⟨areaIndex (1,7,9),true,(155703/1000000)⟩⟩, .regular ⟨.polynomial 46,[58, 616, 606, 21, 639, 16, 49],⟨areaIndex (0,5,8),true,(38281/250000)⟩⟩,
   .regular ⟨.polynomial 8,[19, 615, 13, 10, 623, 24, 51],⟨areaIndex (1,3,7),true,(188507/1000000)⟩⟩, .regular ⟨.polynomial 48,[23, 608, 618, 60, 22, 612, 561],⟨areaIndex (0,4,8),true,(99299/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 48, 625, 26, 631, 613, 587],⟨areaIndex (2,4,7),true,(112093/1000000)⟩⟩, .regular ⟨.polynomial 55,[596, 37, 630, 14, 23, 626, 15],⟨areaIndex (0,1,2),false,(506861/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[29, 637, 63, 5, 653, 35, 600],⟨areaIndex (5,7,9),true,(32511/200000)⟩⟩, .regular ⟨.polynomial 11,[41, 8, 4],⟨areaIndex (0,1,3),true,(433927/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[602, 42, 5],⟨areaIndex (0,3,7),false,(244957/500000)⟩⟩, .regular ⟨.polynomial 36,[43, 18, 630],⟨areaIndex (0,1,4),true,(335171/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[44, 641, 9],⟨areaIndex (0,1,9),true,(376651/1000000)⟩⟩, .regular ⟨.polynomial 12,[655, 12, 47],⟨areaIndex (0,2,3),true,(403257/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(403257/1000000)⟩, ⟨areaIndex (0,1,9),true,(376651/1000000)⟩, ⟨areaIndex (0,1,4),true,(335171/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(244957/500000)⟩, ⟨areaIndex (0,1,3),true,(433927/1000000)⟩, ⟨areaIndex (5,7,9),true,(32511/200000)⟩,
   ⟨areaIndex (0,1,2),false,(506861/1000000)⟩, ⟨areaIndex (2,4,7),true,(112093/1000000)⟩, ⟨areaIndex (0,4,8),true,(99299/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(188507/1000000)⟩, ⟨areaIndex (0,5,8),true,(38281/250000)⟩, ⟨areaIndex (1,7,9),true,(155703/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 56,[656, 21, 7],⟨areaIndex (0,2,4),true,(79829/250000)⟩⟩, .regular ⟨.polynomial 49,[651, 11, 618],⟨areaIndex (0,3,5),true,(84781/250000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 14, 611],⟨areaIndex (0,4,9),true,(346497/1000000)⟩⟩, .regular ⟨.polynomial 57,[21, 635, 622],⟨areaIndex (1,3,4),true,(331901/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[637, 18, 61],⟨areaIndex (1,4,5),true,(186279/500000)⟩⟩, .regular ⟨.polynomial 14,[22, 632, 624],⟨areaIndex (2,3,4),true,(334879/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 631, 63],⟨areaIndex (2,4,5),true,(18671/50000)⟩⟩, .regular ⟨.polynomial 16,[632, 66, 12],⟨areaIndex (2,5,9),true,(420583/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[42],⟨areaIndex (3,4,5),false,(135489/500000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,5),false,(665121/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (2,3,4),false,(31329/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[616, 644, 32, 57, 41, 648, 37],⟨areaIndex (2,7,9),true,(165049/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(165049/1000000)⟩, ⟨areaIndex (2,3,4),false,(31329/50000)⟩, ⟨areaIndex (2,4,5),false,(665121/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(135489/500000)⟩, ⟨areaIndex (2,5,9),true,(420583/1000000)⟩, ⟨areaIndex (2,4,5),true,(18671/50000)⟩,
   ⟨areaIndex (2,3,4),true,(334879/1000000)⟩, ⟨areaIndex (1,4,5),true,(186279/500000)⟩, ⟨areaIndex (1,3,4),true,(331901/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(346497/1000000)⟩, ⟨areaIndex (0,3,5),true,(84781/250000)⟩, ⟨areaIndex (0,2,4),true,(79829/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,0,2, true⟩,[615, 23, 655, 58, 672, 612],⟨areaIndex (0,2,7),false,(9951/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[616, 24, 656, 59, 662, 8, 625],⟨areaIndex (4,5,7),true,(168343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[614, 2, 657, 670, 12, 48, 630],⟨areaIndex (3,5,7),true,(357547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[615, 3, 658, 671, 665, 32, 629],⟨areaIndex (3,7,8),true,(100883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[616, 4, 659, 672, 26, 41, 623],⟨areaIndex (5,7,8),true,(36431/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[54, 0, 64, 31, 621, 56],⟨areaIndex (0,5,7),false,(554957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[55, 1, 65, 32, 660, 52, 35],⟨areaIndex (2,3,7),true,(96419/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 638, 646, 36, 8],⟨areaIndex (2,3,8),false,(22029/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[590, 5, 645, 1, 680, 24, 679],⟨areaIndex (0,1,7),true,(127957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[591, 6, 646, 2, 591],⟨areaIndex (2,3,7),false,(456453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[592, 7, 647, 3, 16, 12],⟨areaIndex (2,4,7),false,(300389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 9, 648, 30, 12, 14],⟨areaIndex (3,4,7),false,(1497/3125)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(1497/3125)⟩, ⟨areaIndex (2,4,7),false,(300389/1000000)⟩, ⟨areaIndex (2,3,7),false,(456453/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(127957/1000000)⟩, ⟨areaIndex (2,3,8),false,(22029/50000)⟩, ⟨areaIndex (2,3,7),true,(96419/500000)⟩,
   ⟨areaIndex (0,5,7),false,(554957/1000000)⟩, ⟨areaIndex (5,7,8),true,(36431/250000)⟩, ⟨areaIndex (3,7,8),true,(100883/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(357547/1000000)⟩, ⟨areaIndex (4,5,7),true,(168343/1000000)⟩, ⟨areaIndex (0,2,7),false,(9951/25000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 10, 649, 31, 594, 645],⟨areaIndex (3,5,7),false,(614319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[15, 11, 650, 32, 15],⟨areaIndex (4,5,7),false,(115007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[617, 635, 66, 653, 56, 623],⟨areaIndex (0,8,9),false,(316949/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 638, 11, 646, 655, 53, 15],⟨areaIndex (2,8,9),true,(16033/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,4, true⟩,[4, 639, 12, 647, 4],⟨areaIndex (3,4,8),false,(285157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[5, 640, 13, 648, 650, 4],⟨areaIndex (3,5,8),false,(346099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[6, 641, 14, 649, 21, 4],⟨areaIndex (4,5,8),false,(326447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[6, 14, 15, 648, 629, 13],⟨areaIndex (0,5,8),false,(343187/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[7, 15, 16, 649, 21, 25, 39],⟨areaIndex (2,4,8),false,(43817/125000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(43817/125000)⟩, ⟨areaIndex (0,5,8),false,(343187/500000)⟩, ⟨areaIndex (4,5,8),false,(326447/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(346099/1000000)⟩, ⟨areaIndex (3,4,8),false,(285157/1000000)⟩, ⟨areaIndex (2,8,9),true,(16033/100000)⟩,
   ⟨areaIndex (0,8,9),false,(316949/500000)⟩, ⟨areaIndex (4,5,7),false,(115007/250000)⟩, ⟨areaIndex (3,5,7),false,(614319/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(506861/1000000)⟩, ⟨areaIndex (0,1,3),true,(433927/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(403184066903/500000000000)⟩, ⟨areaIndex (0,1,4),true,(335171/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(127957/1000000)⟩, ⟨areaIndex (0,1,9),true,(376651/1000000)⟩, ⟨areaIndex (0,1,9),false,(8261710037/12500000000)⟩,
   ⟨areaIndex (0,2,3),true,(403257/1000000)⟩, ⟨areaIndex (0,2,4),true,(79829/250000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,7),false,(9951/25000)⟩, ⟨areaIndex (0,2,8),true,(155047/500000)⟩,
   ⟨areaIndex (0,2,9),false,(41197501/62500000)⟩, ⟨areaIndex (0,3,5),true,(84781/250000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(3671/31250)⟩, ⟨areaIndex (0,3,7),false,(244957/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(99299/1000000)⟩, ⟨areaIndex (0,4,9),true,(346497/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,7),false,(554957/1000000)⟩, ⟨areaIndex (0,5,8),true,(38281/250000)⟩,
   ⟨areaIndex (0,5,8),false,(343187/500000)⟩, ⟨areaIndex (0,5,9),true,(23509/125000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(19159/200000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(77099/500000)⟩,
   ⟨areaIndex (0,8,9),false,(316949/500000)⟩, ⟨areaIndex (1,2,5),true,(3727/40000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(331901/1000000)⟩, ⟨areaIndex (1,3,7),true,(188507/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(186279/500000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(175757/500000)⟩,
   ⟨areaIndex (1,5,7),true,(111231/1000000)⟩, ⟨areaIndex (1,7,9),true,(155703/1000000)⟩, ⟨areaIndex (2,3,4),true,(334879/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(31329/50000)⟩, ⟨areaIndex (2,3,5),true,(364511/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(96419/500000)⟩, ⟨areaIndex (2,3,7),false,(456453/1000000)⟩, ⟨areaIndex (2,3,8),false,(22029/50000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(18671/50000)⟩, ⟨areaIndex (2,4,5),false,(665121/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(300389/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(43817/125000)⟩,
   ⟨areaIndex (2,4,9),true,(173149/500000)⟩, ⟨areaIndex (2,4,9),false,(39869875549/50000000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(420583/1000000)⟩, ⟨areaIndex (2,5,9),false,(21791221/25000000)⟩, ⟨areaIndex (2,8,9),true,(16033/100000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(135489/500000)⟩, ⟨areaIndex (3,4,7),true,(286873/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(285157/1000000)⟩, ⟨areaIndex (3,5,7),true,(357547/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(614319/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(346099/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,7,8),true,(100883/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(168343/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(326447/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,9),false,(420033815283/500000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(15321/50000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(32511/200000)⟩,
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
  have hsub : exported.all (state51.contains) = true := by decide +kernel
  intro e he
  exact hb52 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppppmStage2
