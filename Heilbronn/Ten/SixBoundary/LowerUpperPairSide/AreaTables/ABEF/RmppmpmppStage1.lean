module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(13619/20000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((438913/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(175777/250000)), ((212863/1000000),(353507/500000)), ((45827/200000),(907/1000)), ((178569/500000),(442847/500000)), ((71/100),(1)), ((119863/1000000),(148479/250000))]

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
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(39308140019/50000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(81071669/125000000)⟩, ⟨areaIndex (0,2,8),false,(99764906411/125000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(67175094137/100000000000)⟩, ⟨areaIndex (0,1,8),false,(92298916451/125000000000)⟩,
   ⟨areaIndex (0,1,4),false,(394251867/500000000)⟩, ⟨areaIndex (0,1,3),false,(16285743497/20000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (39308140019/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (81071669/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (99764906411/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (67175094137/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (92298916451/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (394251867/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (16285743497/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 3 1 4 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 4 2 3 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 5 1 3 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 7 1 2 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,1,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,5,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,5,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,2,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,2,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,3,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,3,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,4,9) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 4 7 0 1 2 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,4,5) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 4 3 5 7 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (3,5,7,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,3,4) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,4,5) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 47, 19],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 47, 19],⟨areaIndex (0,4,8),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[67, 53, 66, 59, 14],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 3,[59, 50, 57, 54, 11],⟨areaIndex (0,4,7),true,(114959/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[65, 28, 57, 37, 13],⟨areaIndex (2,3,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 5,[65, 23, 56, 36, 5],⟨areaIndex (0,4,8),true,(57551/500000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 31, 44, 35, 8],⟨areaIndex (1,5,7),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 7,[61, 26, 54, 34, 6],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 8,[66, 26, 54, 39, 6],⟨areaIndex (2,8,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 9,[6, 39, 60, 49, 12],⟨areaIndex (0,2,9),true,(1628/15625)⟩⟩,
   .regular ⟨.polynomial 10,[47, 64, 3, 66, 46, 65, 26],⟨areaIndex (4,5,7),true,(23961/250000)⟩⟩, .regular ⟨.polynomial 11,[44, 47, 36, 55, 40, 50, 15],⟨areaIndex (2,3,7),true,(33019/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(33019/250000)⟩, ⟨areaIndex (4,5,7),true,(23961/250000)⟩, ⟨areaIndex (0,2,9),true,(1628/15625)⟩,
   ⟨areaIndex (2,8,9),true,(51063/500000)⟩, ⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (1,5,7),true,(93731/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(57551/500000)⟩, ⟨areaIndex (2,3,8),true,(25703/250000)⟩, ⟨areaIndex (0,4,7),true,(114959/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (0,4,8),false,(508137/1000000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[51, 41, 39, 55, 48, 45, 13],⟨areaIndex (1,3,7),true,(33019/250000)⟩⟩, .regular ⟨.polynomial 13,[58, 2, 46, 49, 56, 40, 18],⟨areaIndex (2,4,7),true,(100389/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[76, 68, 1],⟨areaIndex (0,1,3),true,(79519/250000)⟩⟩, .regular ⟨.polynomial 15,[77, 11, 51],⟨areaIndex (0,1,4),true,(300959/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[75, 70, 4],⟨areaIndex (0,2,3),true,(79519/250000)⟩⟩, .regular ⟨.polynomial 17,[76, 13, 3],⟨areaIndex (0,2,4),true,(77087/250000)⟩⟩,
   .regular ⟨.polynomial 18,[71, 12, 44],⟨areaIndex (0,3,4),true,(150551/500000)⟩⟩, .regular ⟨.polynomial 19,[73, 66, 11],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 20,[56, 13, 9],⟨areaIndex (1,4,5),true,(11303/40000)⟩⟩, .regular ⟨.polynomial 21,[16, 52, 47],⟨areaIndex (2,3,4),true,(72203/250000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 51, 11],⟨areaIndex (2,4,5),true,(289233/1000000)⟩⟩, .regular ⟨.polynomial 23,[54, 14, 41],⟨areaIndex (2,4,9),true,(144063/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(144063/500000)⟩, ⟨areaIndex (2,4,5),true,(289233/1000000)⟩, ⟨areaIndex (2,3,4),true,(72203/250000)⟩,
   ⟨areaIndex (1,4,5),true,(11303/40000)⟩, ⟨areaIndex (0,3,9),true,(144063/500000)⟩, ⟨areaIndex (0,3,4),true,(150551/500000)⟩,
   ⟨areaIndex (0,2,4),true,(77087/250000)⟩, ⟨areaIndex (0,2,3),true,(79519/250000)⟩, ⟨areaIndex (0,1,4),true,(300959/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(79519/250000)⟩, ⟨areaIndex (2,4,7),true,(100389/1000000)⟩, ⟨areaIndex (1,3,7),true,(33019/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 24,[58],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(177797/250000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(710767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[43, 64, 24, 90, 86, 69, 59],⟨areaIndex (2,7,8),true,(114937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[44, 65, 25, 91, 19, 69, 5],⟨areaIndex (2,7,9),true,(58667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[44, 64, 78, 92, 82, 9, 51],⟨areaIndex (4,5,7),true,(29219/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[42, 2, 79, 90, 11, 63, 53],⟨areaIndex (3,7,9),true,(1211/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[41, 56, 81, 85, 17, 70],⟨areaIndex (1,3,8),true,(106941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[42, 57, 82, 86, 16, 66],⟨areaIndex (2,3,8),true,(106941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[42, 2, 81, 88, 15, 85],⟨areaIndex (0,4,7),true,(117571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[42, 53, 81, 29, 50, 48],⟨areaIndex (0,1,8),false,(344959/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(344959/500000)⟩, ⟨areaIndex (0,4,7),true,(117571/1000000)⟩, ⟨areaIndex (2,3,8),true,(106941/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(106941/1000000)⟩, ⟨areaIndex (3,7,9),true,(1211/10000)⟩, ⟨areaIndex (4,5,7),true,(29219/250000)⟩,
   ⟨areaIndex (2,7,9),true,(58667/500000)⟩, ⟨areaIndex (2,7,8),true,(114937/1000000)⟩, ⟨areaIndex (2,3,4),false,(710767/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(177797/250000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[42, 62, 71, 3, 76, 68, 12],⟨areaIndex (2,8,9),true,(116333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[41, 6, 30, 73, 82, 15, 70],⟨areaIndex (2,3,7),true,(8861/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 64, 69, 4, 80, 25, 74],⟨areaIndex (1,7,8),true,(1533/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[14, 64, 68, 1, 17, 12],⟨areaIndex (2,4,7),false,(194943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[15, 65, 69, 2, 12, 14],⟨areaIndex (3,4,7),false,(1397/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[16, 66, 70, 3, 16],⟨areaIndex (3,5,7),false,(31839/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[15, 11, 71, 28, 107, 26, 105],⟨areaIndex (0,1,7),true,(60097/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[43, 61, 6, 74, 55, 53],⟨areaIndex (0,2,8),false,(749727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[44, 62, 7, 75, 26, 95],⟨areaIndex (0,4,8),true,(118573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 65, 68, 71, 100, 97, 95],⟨areaIndex (0,5,8),true,(24791/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[5, 66, 69, 72, 78, 22, 16],⟨areaIndex (2,8,9),true,(32381/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 64, 70, 71, 85, 34],⟨areaIndex (1,3,8),true,(60323/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(60323/500000)⟩, ⟨areaIndex (2,8,9),true,(32381/250000)⟩, ⟨areaIndex (0,5,8),true,(24791/200000)⟩,
   ⟨areaIndex (0,4,8),true,(118573/1000000)⟩, ⟨areaIndex (0,2,8),false,(749727/1000000)⟩, ⟨areaIndex (0,1,7),true,(60097/500000)⟩,
   ⟨areaIndex (3,5,7),false,(31839/50000)⟩, ⟨areaIndex (3,4,7),false,(1397/2500)⟩, ⟨areaIndex (2,4,7),false,(194943/500000)⟩,
   ⟨areaIndex (1,7,8),true,(1533/15625)⟩, ⟨areaIndex (2,3,7),true,(8861/50000)⟩, ⟨areaIndex (2,8,9),true,(116333/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[9, 71],⟨areaIndex (1,3,5),true,(348981/500000)⟩⟩, .regular ⟨.polynomial 27,[20, 72],⟨areaIndex (2,3,5),true,(714787/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 15, 86],⟨areaIndex (0,1,4),true,(66153/200000)⟩⟩, .regular ⟨.polynomial 29,[110, 16, 37],⟨areaIndex (0,2,4),true,(3887/12500)⟩⟩,
   .regular ⟨.polynomial 30,[111, 100, 23],⟨areaIndex (0,2,8),true,(300937/1000000)⟩⟩, .regular ⟨.polynomial 31,[106, 8, 79],⟨areaIndex (0,3,4),true,(304573/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[107, 8, 78],⟨areaIndex (0,3,5),true,(61991/200000)⟩⟩, .regular ⟨.polynomial 33,[109, 102, 23],⟨areaIndex (0,3,9),true,(3071/10000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 91, 82],⟨areaIndex (1,3,4),true,(153323/500000)⟩⟩, .regular ⟨.polynomial 35,[88, 10, 75],⟨areaIndex (2,4,9),true,(78881/250000)⟩⟩,
   .regular ⟨.polynomial 2,[123, 109, 7, 48, 70],⟨areaIndex (0,1,9),true,(7019/62500)⟩⟩, .regular ⟨.polynomial 3,[5, 106, 113, 110, 67],⟨areaIndex (0,4,7),true,(117981/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(117981/1000000)⟩, ⟨areaIndex (0,1,9),true,(7019/62500)⟩, ⟨areaIndex (2,4,9),true,(78881/250000)⟩,
   ⟨areaIndex (1,3,4),true,(153323/500000)⟩, ⟨areaIndex (0,3,9),true,(3071/10000)⟩, ⟨areaIndex (0,3,5),true,(61991/200000)⟩,
   ⟨areaIndex (0,3,4),true,(304573/1000000)⟩, ⟨areaIndex (0,2,8),true,(300937/1000000)⟩, ⟨areaIndex (0,2,4),true,(3887/12500)⟩,
   ⟨areaIndex (0,1,4),true,(66153/200000)⟩, ⟨areaIndex (2,3,5),true,(714787/1000000)⟩, ⟨areaIndex (1,3,5),true,(348981/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[10, 83, 22, 84, 18],⟨areaIndex (2,3,8),true,(5211/40000)⟩⟩, .regular ⟨.polynomial 5,[9, 79, 112, 92, 61],⟨areaIndex (0,4,8),true,(59441/500000)⟩⟩,
   .regular ⟨.polynomial 6,[105, 87, 13, 91, 37],⟨areaIndex (1,5,7),true,(100173/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 5, 114, 103, 66],⟨areaIndex (0,2,9),true,(6987/62500)⟩⟩,
   .regular ⟨.polynomial 12,[7, 93, 91, 107, 100, 14, 37],⟨areaIndex (1,3,7),true,(170053/1000000)⟩⟩, .regular ⟨.polynomial 37,[130, 84, 105, 5, 1, 101, 25],⟨areaIndex (0,1,9),true,(60679/500000)⟩⟩,
   .regular ⟨.polynomial 13,[111, 35, 16, 102, 109, 93, 71],⟨areaIndex (2,4,7),true,(104317/1000000)⟩⟩, .regular ⟨.polynomial 15,[24, 7, 103],⟨areaIndex (0,1,4),true,(13247/40000)⟩⟩,
   .regular ⟨.polynomial 17,[127, 8, 1],⟨areaIndex (0,2,4),true,(157649/500000)⟩⟩, .regular ⟨.polynomial 18,[122, 7, 95],⟨areaIndex (0,3,4),true,(152441/500000)⟩⟩,
   .regular ⟨.polynomial 20,[106, 7, 39],⟨areaIndex (1,4,5),true,(310049/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 102, 97],⟨areaIndex (2,3,4),true,(12651/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(12651/40000)⟩, ⟨areaIndex (1,4,5),true,(310049/1000000)⟩, ⟨areaIndex (0,3,4),true,(152441/500000)⟩,
   ⟨areaIndex (0,2,4),true,(157649/500000)⟩, ⟨areaIndex (0,1,4),true,(13247/40000)⟩, ⟨areaIndex (2,4,7),true,(104317/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(60679/500000)⟩, ⟨areaIndex (1,3,7),true,(170053/1000000)⟩, ⟨areaIndex (0,2,9),true,(6987/62500)⟩,
   ⟨areaIndex (1,5,7),true,(100173/1000000)⟩, ⟨areaIndex (0,4,8),true,(59441/500000)⟩, ⟨areaIndex (2,3,8),true,(5211/40000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[5, 101, 41],⟨areaIndex (2,4,5),true,(314193/1000000)⟩⟩, .regular ⟨.polynomial 24,[23],⟨areaIndex (3,4,5),false,(285213/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,5),false,(27349/40000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(685807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[91, 112, 16, 33, 23, 117, 107],⟨areaIndex (2,7,8),true,(4701/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[92, 113, 17, 34, 13, 117, 19],⟨areaIndex (2,7,9),true,(8071/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[42, 39, 126, 35, 130, 7, 99],⟨areaIndex (4,5,7),true,(122257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[35, 2, 127, 138, 23, 111, 101],⟨areaIndex (3,7,9),true,(126561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[88, 0, 127, 134, 10, 131],⟨areaIndex (0,4,7),true,(118017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[88, 99, 127, 19, 96, 94],⟨areaIndex (0,1,8),false,(689417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[86, 3, 19, 118, 127, 10, 32],⟨areaIndex (2,3,7),true,(45991/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 109, 114, 22, 125, 18, 119],⟨areaIndex (1,7,8),true,(12931/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(12931/125000)⟩, ⟨areaIndex (2,3,7),true,(45991/250000)⟩, ⟨areaIndex (0,1,8),false,(689417/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(118017/1000000)⟩, ⟨areaIndex (3,7,9),true,(126561/1000000)⟩, ⟨areaIndex (4,5,7),true,(122257/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(8071/62500)⟩, ⟨areaIndex (2,7,8),true,(4701/40000)⟩, ⟨areaIndex (2,3,4),false,(685807/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(27349/40000)⟩, ⟨areaIndex (3,4,5),false,(285213/1000000)⟩, ⟨areaIndex (2,4,5),true,(314193/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[59, 109, 113, 1, 12, 9],⟨areaIndex (2,4,7),false,(370871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[60, 110, 114, 2, 60],⟨areaIndex (3,5,7),false,(157509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[11, 7, 115, 19, 151, 18, 149],⟨areaIndex (0,1,7),true,(31349/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 8, 116, 20, 11, 13],⟨areaIndex (3,4,7),false,(106281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[88, 106, 41, 119, 19, 139],⟨areaIndex (0,4,8),true,(29849/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 109, 112, 115, 34, 141, 139],⟨areaIndex (0,5,8),true,(16371/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 110, 113, 116, 122, 32, 12],⟨areaIndex (2,8,9),true,(138267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 108, 114, 115, 42, 26],⟨areaIndex (1,3,8),true,(2002/15625)⟩⟩,
   .regular ⟨.polynomial 26,[8, 115],⟨areaIndex (1,3,5),true,(351649/500000)⟩⟩, .regular ⟨.polynomial 27,[16, 116],⟨areaIndex (2,3,5),true,(5739/8000)⟩⟩,
   .regular ⟨.polynomial 29,[153, 13, 27],⟨areaIndex (0,2,4),true,(157667/500000)⟩⟩, .regular ⟨.polynomial 30,[154, 143, 18],⟨areaIndex (0,2,8),true,(12141/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(12141/40000)⟩, ⟨areaIndex (0,2,4),true,(157667/500000)⟩, ⟨areaIndex (2,3,5),true,(5739/8000)⟩,
   ⟨areaIndex (1,3,5),true,(351649/500000)⟩, ⟨areaIndex (1,3,8),true,(2002/15625)⟩, ⟨areaIndex (2,8,9),true,(138267/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(16371/125000)⟩, ⟨areaIndex (0,4,8),true,(29849/250000)⟩, ⟨areaIndex (3,4,7),false,(106281/200000)⟩,
   ⟨areaIndex (0,1,7),true,(31349/250000)⟩, ⟨areaIndex (3,5,7),false,(157509/250000)⟩, ⟨areaIndex (2,4,7),false,(370871/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[149, 7, 122],⟨areaIndex (0,3,4),true,(76349/250000)⟩⟩, .regular ⟨.polynomial 32,[150, 7, 121],⟨areaIndex (0,3,5),true,(39621/125000)⟩⟩,
   .regular ⟨.polynomial 33,[152, 145, 18],⟨areaIndex (0,3,9),true,(312561/1000000)⟩⟩, .regular ⟨.polynomial 34,[7, 134, 125],⟨areaIndex (1,3,4),true,(19633/62500)⟩⟩,
   .regular ⟨.polynomial 38,[33, 129, 21],⟨areaIndex (2,4,5),true,(159787/500000)⟩⟩, .regular ⟨.polynomial 35,[132, 10, 119],⟨areaIndex (2,4,9),true,(324267/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 149, 156, 153, 110],⟨areaIndex (0,4,7),true,(59039/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 126, 20, 127, 17],⟨areaIndex (2,3,8),true,(133047/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 122, 155, 135, 104],⟨areaIndex (0,4,8),true,(597/5000)⟩⟩, .regular ⟨.polynomial 6,[148, 130, 12, 134, 80],⟨areaIndex (1,5,7),true,(1259/12500)⟩⟩,
   .regular ⟨.polynomial 9,[40, 4, 157, 146, 109],⟨areaIndex (0,2,9),true,(116173/1000000)⟩⟩, .regular ⟨.polynomial 39,[132, 138, 130, 6, 131, 40, 31],⟨areaIndex (5,7,8),true,(23829/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(23829/250000)⟩, ⟨areaIndex (0,2,9),true,(116173/1000000)⟩, ⟨areaIndex (1,5,7),true,(1259/12500)⟩,
   ⟨areaIndex (0,4,8),true,(597/5000)⟩, ⟨areaIndex (2,3,8),true,(133047/1000000)⟩, ⟨areaIndex (0,4,7),true,(59039/500000)⟩,
   ⟨areaIndex (2,4,9),true,(324267/1000000)⟩, ⟨areaIndex (2,4,5),true,(159787/500000)⟩, ⟨areaIndex (1,3,4),true,(19633/62500)⟩,
   ⟨areaIndex (0,3,9),true,(312561/1000000)⟩, ⟨areaIndex (0,3,5),true,(39621/125000)⟩, ⟨areaIndex (0,3,4),true,(76349/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 12,[8, 137, 135, 151, 144, 14, 33],⟨areaIndex (1,3,7),true,(89127/500000)⟩⟩, .regular ⟨.polynomial 37,[174, 128, 149, 6, 2, 145, 24],⟨areaIndex (0,1,9),true,(128703/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[155, 31, 16, 146, 153, 137, 115],⟨areaIndex (2,4,7),true,(21013/200000)⟩⟩, .regular ⟨.polynomial 15,[24, 8, 147],⟨areaIndex (0,1,4),true,(168237/500000)⟩⟩,
   .regular ⟨.polynomial 17,[171, 9, 1],⟨areaIndex (0,2,4),true,(316143/1000000)⟩⟩, .regular ⟨.polynomial 20,[149, 7, 34],⟨areaIndex (1,4,5),true,(315977/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 145, 140],⟨areaIndex (2,3,4),true,(319047/1000000)⟩⟩, .regular ⟨.polynomial 22,[4, 144, 36],⟨areaIndex (2,4,5),true,(160161/500000)⟩⟩,
   .regular ⟨.polynomial 40,[140, 139, 8],⟨areaIndex (3,5,7),true,(70329/250000)⟩⟩, .regular ⟨.polynomial 24,[23],⟨areaIndex (3,4,5),false,(2261/8000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,5),false,(680953/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(339839/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(339839/500000)⟩, ⟨areaIndex (2,4,5),false,(680953/1000000)⟩, ⟨areaIndex (3,4,5),false,(2261/8000)⟩,
   ⟨areaIndex (3,5,7),true,(70329/250000)⟩, ⟨areaIndex (2,4,5),true,(160161/500000)⟩, ⟨areaIndex (2,3,4),true,(319047/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(315977/1000000)⟩, ⟨areaIndex (0,2,4),true,(316143/1000000)⟩, ⟨areaIndex (0,1,4),true,(168237/500000)⟩,
   ⟨areaIndex (2,4,7),true,(21013/200000)⟩, ⟨areaIndex (0,1,9),true,(128703/1000000)⟩, ⟨areaIndex (1,3,7),true,(89127/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[135, 156, 17, 33, 24, 161, 151],⟨areaIndex (2,7,8),true,(11783/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[136, 157, 18, 34, 14, 161, 19],⟨areaIndex (2,7,9),true,(132511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[40, 38, 170, 35, 174, 8, 143],⟨areaIndex (4,5,7),true,(61539/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[79, 2, 171, 182, 24, 155, 145],⟨areaIndex (3,7,9),true,(127507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[131, 142, 170, 19, 139, 137],⟨areaIndex (0,1,8),false,(172337/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[129, 2, 19, 161, 170, 10, 31],⟨areaIndex (2,3,7),true,(46173/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 152, 157, 22, 168, 17, 162],⟨areaIndex (1,7,8),true,(20933/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[102, 10, 156, 1, 102],⟨areaIndex (3,5,7),false,(157327/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[9, 5, 157, 17, 193, 16, 191],⟨areaIndex (0,1,7),true,(31563/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 6, 158, 18, 9, 11],⟨areaIndex (3,4,7),false,(525591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[130, 148, 39, 161, 17, 181],⟨areaIndex (0,4,8),true,(23899/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 151, 154, 157, 33, 183, 181],⟨areaIndex (0,5,8),true,(132629/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(132629/1000000)⟩, ⟨areaIndex (0,4,8),true,(23899/200000)⟩, ⟨areaIndex (3,4,7),false,(525591/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(31563/250000)⟩, ⟨areaIndex (3,5,7),false,(157327/250000)⟩, ⟨areaIndex (1,7,8),true,(20933/200000)⟩,
   ⟨areaIndex (2,3,7),true,(46173/250000)⟩, ⟨areaIndex (0,1,8),false,(172337/250000)⟩, ⟨areaIndex (3,7,9),true,(127507/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(61539/500000)⟩, ⟨areaIndex (2,7,9),true,(132511/1000000)⟩, ⟨areaIndex (2,7,8),true,(11783/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 152, 155, 158, 164, 30, 10],⟨areaIndex (2,8,9),true,(8807/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 25, 156, 157, 40, 24],⟨areaIndex (1,3,8),true,(32569/250000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 157],⟨areaIndex (1,3,5),true,(140903/200000)⟩⟩, .regular ⟨.polynomial 27,[14, 158],⟨areaIndex (2,3,5),true,(8971/12500)⟩⟩,
   .regular ⟨.polynomial 30,[195, 184, 15],⟨areaIndex (0,2,8),true,(30383/100000)⟩⟩, .regular ⟨.polynomial 31,[190, 6, 163],⟨areaIndex (0,3,4),true,(61099/200000)⟩⟩,
   .regular ⟨.polynomial 32,[191, 6, 162],⟨areaIndex (0,3,5),true,(318629/1000000)⟩⟩, .regular ⟨.polynomial 33,[193, 186, 15],⟨areaIndex (0,3,9),true,(313507/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 175, 166],⟨areaIndex (1,3,4),true,(79069/250000)⟩⟩, .regular ⟨.polynomial 38,[30, 170, 18],⟨areaIndex (2,4,5),true,(321143/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[173, 9, 160],⟨areaIndex (2,4,9),true,(5108/15625)⟩⟩, .regular ⟨.polynomial 3,[5, 190, 197, 194, 151],⟨areaIndex (0,4,7),true,(11809/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(11809/100000)⟩, ⟨areaIndex (2,4,9),true,(5108/15625)⟩, ⟨areaIndex (2,4,5),true,(321143/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(79069/250000)⟩, ⟨areaIndex (0,3,9),true,(313507/1000000)⟩, ⟨areaIndex (0,3,5),true,(318629/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(61099/200000)⟩, ⟨areaIndex (0,2,8),true,(30383/100000)⟩, ⟨areaIndex (2,3,5),true,(8971/12500)⟩,
   ⟨areaIndex (1,3,5),true,(140903/200000)⟩, ⟨areaIndex (1,3,8),true,(32569/250000)⟩, ⟨areaIndex (2,8,9),true,(8807/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 36,[8, 167, 18, 168, 16],⟨areaIndex (2,3,8),true,(133353/1000000)⟩⟩, .regular ⟨.polynomial 6,[188, 28, 10, 174, 120],⟨areaIndex (1,5,7),true,(101083/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[36, 3, 197, 186, 149],⟨areaIndex (0,2,9),true,(119217/1000000)⟩⟩, .regular ⟨.polynomial 39,[30, 178, 170, 5, 171, 36, 27],⟨areaIndex (5,7,8),true,(9681/100000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 177, 175, 191, 184, 12, 29],⟨areaIndex (1,3,7),true,(89657/500000)⟩⟩, .regular ⟨.polynomial 13,[194, 26, 13, 185, 192, 176, 154],⟨areaIndex (2,4,7),true,(105171/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[21, 6, 186],⟨areaIndex (0,1,4),true,(168671/500000)⟩⟩, .regular ⟨.polynomial 17,[210, 7, 1],⟨areaIndex (0,2,4),true,(316261/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[188, 6, 29],⟨areaIndex (1,4,5),true,(317161/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 184, 179],⟨areaIndex (2,3,4),true,(319353/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 183, 31],⟨areaIndex (2,4,5),true,(321249/1000000)⟩⟩, .regular ⟨.polynomial 40,[179, 178, 7],⟨areaIndex (3,5,7),true,(28281/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(28281/100000)⟩, ⟨areaIndex (2,4,5),true,(321249/1000000)⟩, ⟨areaIndex (2,3,4),true,(319353/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(317161/1000000)⟩, ⟨areaIndex (0,2,4),true,(316261/1000000)⟩, ⟨areaIndex (0,1,4),true,(168671/500000)⟩,
   ⟨areaIndex (2,4,7),true,(105171/1000000)⟩, ⟨areaIndex (1,3,7),true,(89657/500000)⟩, ⟨areaIndex (5,7,8),true,(9681/100000)⟩,
   ⟨areaIndex (0,2,9),true,(119217/1000000)⟩, ⟨areaIndex (1,5,7),true,(101083/1000000)⟩, ⟨areaIndex (2,3,8),true,(133353/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 24,[20],⟨areaIndex (3,4,5),false,(3529/12500)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,5),false,(680647/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(678751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[174, 195, 15, 30, 22, 200, 190],⟨areaIndex (2,7,8),true,(58933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[175, 196, 16, 31, 13, 200, 17],⟨areaIndex (2,7,9),true,(26709/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[36, 34, 209, 32, 213, 8, 182],⟨areaIndex (4,5,7),true,(123241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[118, 2, 210, 221, 22, 194, 184],⟨areaIndex (3,7,9),true,(63833/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[170, 181, 209, 32, 178, 176],⟨areaIndex (0,1,8),false,(137867/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[168, 2, 18, 200, 209, 10, 28],⟨areaIndex (2,3,7),true,(184853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 191, 196, 20, 207, 16, 201],⟨areaIndex (1,7,8),true,(52413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[141, 10, 195, 1, 141],⟨areaIndex (3,5,7),false,(629147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[9, 5, 196, 17, 232, 16, 230],⟨areaIndex (0,1,7),true,(25277/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(25277/200000)⟩, ⟨areaIndex (3,5,7),false,(629147/1000000)⟩, ⟨areaIndex (1,7,8),true,(52413/500000)⟩,
   ⟨areaIndex (2,3,7),true,(184853/1000000)⟩, ⟨areaIndex (0,1,8),false,(137867/200000)⟩, ⟨areaIndex (3,7,9),true,(63833/500000)⟩,
   ⟨areaIndex (4,5,7),true,(123241/1000000)⟩, ⟨areaIndex (2,7,9),true,(26709/200000)⟩, ⟨areaIndex (2,7,8),true,(58933/500000)⟩,
   ⟨areaIndex (2,3,4),false,(678751/1000000)⟩, ⟨areaIndex (2,4,5),false,(680647/1000000)⟩, ⟨areaIndex (3,4,5),false,(3529/12500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 6, 197, 18, 9, 11],⟨areaIndex (3,4,7),false,(131189/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[169, 187, 36, 200, 17, 220],⟨areaIndex (0,4,8),true,(119509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 190, 193, 196, 31, 222, 220],⟨areaIndex (0,5,8),true,(132987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 191, 194, 197, 203, 28, 10],⟨areaIndex (2,8,9),true,(3541/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 24, 195, 196, 37, 23],⟨areaIndex (1,3,8),true,(65323/500000)⟩⟩, .regular ⟨.polynomial 26,[7, 196],⟨areaIndex (1,3,5),true,(176169/250000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 197],⟨areaIndex (2,3,5),true,(179429/250000)⟩⟩, .regular ⟨.polynomial 30,[234, 223, 15],⟨areaIndex (0,2,8),true,(151933/500000)⟩⟩,
   .regular ⟨.polynomial 31,[229, 6, 202],⟨areaIndex (0,3,4),true,(305509/1000000)⟩⟩, .regular ⟨.polynomial 32,[230, 6, 201],⟨areaIndex (0,3,5),true,(318987/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[232, 225, 15],⟨areaIndex (0,3,9),true,(156833/500000)⟩⟩, .regular ⟨.polynomial 34,[6, 214, 205],⟨areaIndex (1,3,4),true,(158323/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(158323/500000)⟩, ⟨areaIndex (0,3,9),true,(156833/500000)⟩, ⟨areaIndex (0,3,5),true,(318987/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(305509/1000000)⟩, ⟨areaIndex (0,2,8),true,(151933/500000)⟩, ⟨areaIndex (2,3,5),true,(179429/250000)⟩,
   ⟨areaIndex (1,3,5),true,(176169/250000)⟩, ⟨areaIndex (1,3,8),true,(65323/500000)⟩, ⟨areaIndex (2,8,9),true,(3541/25000)⟩,
   ⟨areaIndex (0,5,8),true,(132987/1000000)⟩, ⟨areaIndex (0,4,8),true,(119509/1000000)⟩, ⟨areaIndex (3,4,7),false,(131189/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[30, 209, 18],⟨areaIndex (2,4,5),true,(80353/250000)⟩⟩, .regular ⟨.polynomial 3,[4, 228, 235, 232, 189],⟨areaIndex (0,4,7),true,(118091/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 205, 17, 206, 15],⟨areaIndex (2,3,8),true,(133417/1000000)⟩⟩, .regular ⟨.polynomial 6,[226, 27, 9, 212, 158],⟨areaIndex (1,5,7),true,(25313/250000)⟩⟩,
   .regular ⟨.polynomial 39,[28, 215, 207, 3, 208, 34, 25],⟨areaIndex (5,7,8),true,(48599/500000)⟩⟩, .regular ⟨.polynomial 12,[5, 214, 212, 228, 221, 10, 27],⟨areaIndex (1,3,7),true,(3589/20000)⟩⟩,
   .regular ⟨.polynomial 13,[231, 24, 11, 222, 229, 213, 191],⟨areaIndex (2,4,7),true,(105189/1000000)⟩⟩, .regular ⟨.polynomial 15,[19, 5, 223],⟨areaIndex (0,1,4),true,(84369/250000)⟩⟩,
   .regular ⟨.polynomial 17,[247, 6, 1],⟨areaIndex (0,2,4),true,(7907/25000)⟩⟩, .regular ⟨.polynomial 20,[225, 5, 27],⟨areaIndex (1,4,5),true,(317493/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 221, 216],⟨areaIndex (2,3,4),true,(319417/1000000)⟩⟩, .regular ⟨.polynomial 22,[4, 220, 29],⟨areaIndex (2,4,5),true,(32143/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(32143/100000)⟩, ⟨areaIndex (2,3,4),true,(319417/1000000)⟩, ⟨areaIndex (1,4,5),true,(317493/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(7907/25000)⟩, ⟨areaIndex (0,1,4),true,(84369/250000)⟩, ⟨areaIndex (2,4,7),true,(105189/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(3589/20000)⟩, ⟨areaIndex (5,7,8),true,(48599/500000)⟩, ⟨areaIndex (1,5,7),true,(25313/250000)⟩,
   ⟨areaIndex (2,3,8),true,(133417/1000000)⟩, ⟨areaIndex (0,4,7),true,(118091/1000000)⟩, ⟨areaIndex (2,4,5),true,(80353/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 40,[216, 215, 7],⟨areaIndex (3,5,7),true,(141599/500000)⟩⟩, .regular ⟨.polynomial 24,[18],⟨areaIndex (3,4,5),false,(70571/250000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,5),false,(680583/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(67857/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[211, 232, 14, 28, 20, 237, 227],⟨areaIndex (2,7,8),true,(11787/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[33, 31, 245, 29, 249, 7, 218],⟨areaIndex (4,5,7),true,(61643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[154, 1, 246, 257, 19, 230, 220],⟨areaIndex (3,7,9),true,(31923/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[206, 217, 245, 29, 214, 212],⟨areaIndex (0,1,8),false,(689333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[204, 2, 16, 236, 245, 9, 25],⟨areaIndex (2,3,7),true,(184907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 227, 232, 18, 243, 15, 237],⟨areaIndex (1,7,8),true,(6553/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[177, 9, 231, 1, 177],⟨areaIndex (3,5,7),false,(629093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[8, 5, 232, 16, 268, 15, 266],⟨areaIndex (0,1,7),true,(126407/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(126407/1000000)⟩, ⟨areaIndex (3,5,7),false,(629093/1000000)⟩, ⟨areaIndex (1,7,8),true,(6553/62500)⟩,
   ⟨areaIndex (2,3,7),true,(184907/1000000)⟩, ⟨areaIndex (0,1,8),false,(689333/1000000)⟩, ⟨areaIndex (3,7,9),true,(31923/250000)⟩,
   ⟨areaIndex (4,5,7),true,(61643/500000)⟩, ⟨areaIndex (2,7,8),true,(11787/100000)⟩, ⟨areaIndex (2,3,4),false,(67857/100000)⟩,
   ⟨areaIndex (2,4,5),false,(680583/1000000)⟩, ⟨areaIndex (3,4,5),false,(70571/250000)⟩, ⟨areaIndex (3,5,7),true,(141599/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 6, 233, 17, 8, 10],⟨areaIndex (3,4,7),false,(524597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[205, 223, 33, 236, 16, 256],⟨areaIndex (0,4,8),true,(14939/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 226, 229, 232, 28, 258, 256],⟨areaIndex (0,5,8),true,(66531/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[4, 22, 230, 231, 33, 21],⟨areaIndex (1,3,8),true,(65351/500000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 231],⟨areaIndex (1,3,5),true,(352349/500000)⟩⟩, .regular ⟨.polynomial 27,[12, 232],⟨areaIndex (2,3,5),true,(17943/25000)⟩⟩,
   .regular ⟨.polynomial 30,[269, 258, 13],⟨areaIndex (0,2,8),true,(30387/100000)⟩⟩, .regular ⟨.polynomial 31,[264, 5, 237],⟨areaIndex (0,3,4),true,(38189/125000)⟩⟩,
   .regular ⟨.polynomial 32,[265, 5, 236],⟨areaIndex (0,3,5),true,(159531/500000)⟩⟩, .regular ⟨.polynomial 33,[267, 260, 14],⟨areaIndex (0,3,9),true,(78423/250000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 249, 240],⟨areaIndex (1,3,4),true,(158351/500000)⟩⟩, .regular ⟨.polynomial 38,[28, 244, 17],⟨areaIndex (2,4,5),true,(12859/40000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(12859/40000)⟩, ⟨areaIndex (1,3,4),true,(158351/500000)⟩, ⟨areaIndex (0,3,9),true,(78423/250000)⟩,
   ⟨areaIndex (0,3,5),true,(159531/500000)⟩, ⟨areaIndex (0,3,4),true,(38189/125000)⟩, ⟨areaIndex (0,2,8),true,(30387/100000)⟩,
   ⟨areaIndex (2,3,5),true,(17943/25000)⟩, ⟨areaIndex (1,3,5),true,(352349/500000)⟩, ⟨areaIndex (1,3,8),true,(65351/500000)⟩,
   ⟨areaIndex (0,5,8),true,(66531/500000)⟩, ⟨areaIndex (0,4,8),true,(14939/125000)⟩, ⟨areaIndex (3,4,7),false,(524597/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 3,[4, 263, 270, 267, 224],⟨areaIndex (0,4,7),true,(29523/250000)⟩⟩, .regular ⟨.polynomial 36,[7, 240, 16, 241, 14],⟨areaIndex (2,3,8),true,(133437/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[261, 25, 9, 247, 193],⟨areaIndex (1,5,7),true,(50647/500000)⟩⟩, .regular ⟨.polynomial 39,[26, 250, 242, 3, 243, 32, 23],⟨areaIndex (5,7,8),true,(12161/125000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 249, 247, 263, 256, 10, 25],⟨areaIndex (1,3,7),true,(7179/40000)⟩⟩, .regular ⟨.polynomial 13,[266, 23, 11, 257, 264, 248, 226],⟨areaIndex (2,4,7),true,(52597/500000)⟩⟩,
   .regular ⟨.polynomial 15,[18, 5, 258],⟨areaIndex (0,1,4),true,(337499/1000000)⟩⟩, .regular ⟨.polynomial 20,[259, 4, 25],⟨areaIndex (1,4,5),true,(15879/50000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 255, 250],⟨areaIndex (2,3,4),true,(319437/1000000)⟩⟩, .regular ⟨.polynomial 22,[3, 254, 27],⟨areaIndex (2,4,5),true,(8037/25000)⟩⟩,
   .regular ⟨.polynomial 40,[250, 249, 6],⟨areaIndex (3,5,7),true,(35411/125000)⟩⟩, .regular ⟨.polynomial 24,[17],⟨areaIndex (3,4,5),false,(7057/25000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(7057/25000)⟩, ⟨areaIndex (3,5,7),true,(35411/125000)⟩, ⟨areaIndex (2,4,5),true,(8037/25000)⟩,
   ⟨areaIndex (2,3,4),true,(319437/1000000)⟩, ⟨areaIndex (1,4,5),true,(15879/50000)⟩, ⟨areaIndex (0,1,4),true,(337499/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(52597/500000)⟩, ⟨areaIndex (1,3,7),true,(7179/40000)⟩, ⟨areaIndex (5,7,8),true,(12161/125000)⟩,
   ⟨areaIndex (1,5,7),true,(50647/500000)⟩, ⟨areaIndex (2,3,8),true,(133437/1000000)⟩, ⟨areaIndex (0,4,7),true,(29523/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,5),false,(680563/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(16963/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[245, 266, 13, 26, 19, 271, 261],⟨areaIndex (2,7,8),true,(117871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[31, 29, 279, 27, 283, 7, 252],⟨areaIndex (4,5,7),true,(61649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[188, 1, 280, 291, 18, 264, 254],⟨areaIndex (3,7,9),true,(7981/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[237, 1, 14, 269, 278, 8, 23],⟨areaIndex (2,3,7),true,(184921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[4, 260, 265, 16, 276, 13, 270],⟨areaIndex (1,7,8),true,(26213/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[210, 8, 264, 1, 210],⟨areaIndex (3,5,7),false,(629079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[7, 4, 265, 14, 301, 13, 299],⟨areaIndex (0,1,7),true,(126411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 5, 266, 15, 7, 9],⟨areaIndex (3,4,7),false,(524553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 258, 261, 264, 25, 290, 288],⟨areaIndex (0,5,8),true,(133079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 19, 262, 263, 30, 18],⟨areaIndex (1,3,8),true,(130711/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(130711/1000000)⟩, ⟨areaIndex (0,5,8),true,(133079/1000000)⟩, ⟨areaIndex (3,4,7),false,(524553/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(126411/1000000)⟩, ⟨areaIndex (3,5,7),false,(629079/1000000)⟩, ⟨areaIndex (1,7,8),true,(26213/250000)⟩,
   ⟨areaIndex (2,3,7),true,(184921/1000000)⟩, ⟨areaIndex (3,7,9),true,(7981/62500)⟩, ⟨areaIndex (4,5,7),true,(61649/500000)⟩,
   ⟨areaIndex (2,7,8),true,(117871/1000000)⟩, ⟨areaIndex (2,3,4),false,(16963/25000)⟩, ⟨areaIndex (2,4,5),false,(680563/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 20, 263, 264, 30, 6],⟨areaIndex (2,3,8),true,(66721/500000)⟩⟩, .regular ⟨.polynomial 26,[6, 264],⟨areaIndex (1,3,5),true,(352351/500000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 265],⟨areaIndex (2,3,5),true,(717721/1000000)⟩⟩, .regular ⟨.polynomial 32,[296, 4, 267],⟨areaIndex (0,3,5),true,(319079/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[298, 291, 11],⟨areaIndex (0,3,9),true,(9803/31250)⟩⟩, .regular ⟨.polynomial 34,[5, 280, 271],⟨areaIndex (1,3,4),true,(316711/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 277, 272],⟨areaIndex (2,3,4),true,(159721/500000)⟩⟩, .regular ⟨.polynomial 38,[25, 276, 15],⟨areaIndex (2,4,5),true,(80373/250000)⟩⟩,
   .regular ⟨.polynomial 6,[291, 21, 6, 277, 223],⟨areaIndex (1,5,7),true,(12663/125000)⟩⟩, .regular ⟨.polynomial 39,[22, 280, 272, 1, 273, 27, 19],⟨areaIndex (5,7,8),true,(97311/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 279, 277, 293, 286, 7, 21],⟨areaIndex (1,3,7),true,(89741/500000)⟩⟩, .regular ⟨.polynomial 13,[296, 19, 8, 287, 294, 278, 256],⟨areaIndex (2,4,7),true,(21039/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(21039/200000)⟩, ⟨areaIndex (1,3,7),true,(89741/500000)⟩, ⟨areaIndex (5,7,8),true,(97311/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(12663/125000)⟩, ⟨areaIndex (2,4,5),true,(80373/250000)⟩, ⟨areaIndex (2,3,4),true,(159721/500000)⟩,
   ⟨areaIndex (1,3,4),true,(316711/1000000)⟩, ⟨areaIndex (0,3,9),true,(9803/31250)⟩, ⟨areaIndex (0,3,5),true,(319079/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(717721/1000000)⟩, ⟨areaIndex (1,3,5),true,(352351/500000)⟩, ⟨areaIndex (2,3,8),true,(66721/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 20,[288, 3, 20],⟨areaIndex (1,4,5),true,(158801/500000)⟩⟩, .regular ⟨.polynomial 22,[1, 282, 21],⟨areaIndex (2,4,5),true,(321493/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[278, 277, 4],⟨areaIndex (3,5,7),true,(283311/1000000)⟩⟩, .regular ⟨.polynomial 24,[12],⟨areaIndex (3,4,5),false,(282279/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (2,4,5),false,(340279/500000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(678507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[58, 23, 306, 21, 310, 5, 279],⟨areaIndex (4,5,7),true,(123301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[215, 28, 307, 318, 14, 291, 281],⟨areaIndex (3,7,9),true,(127697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[264, 1, 11, 296, 305, 13, 17],⟨areaIndex (2,3,7),true,(46231/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[3, 287, 292, 20, 303, 10, 297],⟨areaIndex (1,7,8),true,(104853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[237, 7, 291, 1, 305, 20],⟨areaIndex (1,5,7),true,(50653/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[238, 8, 292, 2, 238],⟨areaIndex (3,5,7),false,(157269/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(157269/250000)⟩, ⟨areaIndex (1,5,7),true,(50653/500000)⟩, ⟨areaIndex (1,7,8),true,(104853/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(46231/250000)⟩, ⟨areaIndex (3,7,9),true,(127697/1000000)⟩, ⟨areaIndex (4,5,7),true,(123301/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(678507/1000000)⟩, ⟨areaIndex (2,4,5),false,(340279/500000)⟩, ⟨areaIndex (3,4,5),false,(282279/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(283311/1000000)⟩, ⟨areaIndex (2,4,5),true,(321493/1000000)⟩, ⟨areaIndex (1,4,5),true,(158801/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 5, 293, 12, 6, 8],⟨areaIndex (3,4,7),false,(262271/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 285, 288, 291, 21, 317, 315],⟨areaIndex (0,5,8),true,(133083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 16, 289, 290, 23, 5],⟨areaIndex (2,3,8),true,(133443/1000000)⟩⟩, .regular ⟨.polynomial 32,[320, 1, 291],⟨areaIndex (0,3,5),true,(319083/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[322, 315, 8],⟨areaIndex (0,3,9),true,(313697/1000000)⟩⟩, .regular ⟨.polynomial 42,[305, 6, 10],⟨areaIndex (1,4,5),true,(317607/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 301, 296],⟨areaIndex (2,3,4),true,(319443/1000000)⟩⟩, .regular ⟨.polynomial 38,[19, 300, 12],⟨areaIndex (2,4,5),true,(40187/125000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 303, 295, 0, 296, 20, 14],⟨areaIndex (5,7,8),true,(24329/250000)⟩⟩, .regular ⟨.polynomial 13,[318, 14, 30, 309, 316, 300, 278],⟨areaIndex (2,4,7),true,(26299/250000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 303, 15],⟨areaIndex (2,4,5),true,(321497/1000000)⟩⟩, .regular ⟨.polynomial 40,[299, 298, 2],⟨areaIndex (3,5,7),true,(70829/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(70829/250000)⟩, ⟨areaIndex (2,4,5),true,(321497/1000000)⟩, ⟨areaIndex (2,4,7),true,(26299/250000)⟩,
   ⟨areaIndex (5,7,8),true,(24329/250000)⟩, ⟨areaIndex (2,4,5),true,(40187/125000)⟩, ⟨areaIndex (2,3,4),true,(319443/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(317607/1000000)⟩, ⟨areaIndex (0,3,9),true,(313697/1000000)⟩, ⟨areaIndex (0,3,5),true,(319083/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(133443/1000000)⟩, ⟨areaIndex (0,5,8),true,(133083/1000000)⟩, ⟨areaIndex (3,4,7),false,(262271/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(680557/1000000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(678503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[78, 16, 326, 41, 330, 8, 299],⟨areaIndex (4,5,7),true,(61651/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[2, 0, 308, 5, 1, 23],⟨areaIndex (3,4,7),false,(262269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 300, 303, 306, 12, 332, 330],⟨areaIndex (0,5,8),true,(33271/250000)⟩⟩, .regular ⟨.polynomial 32,[334, 0, 305],⟨areaIndex (0,3,5),true,(79771/250000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 311, 3],⟨areaIndex (2,4,5),true,(160749/500000)⟩⟩, .regular ⟨.polynomial 39,[7, 314, 306, 0, 307, 9, 5],⟨areaIndex (5,7,8),true,(48659/500000)⟩⟩,
   .regular ⟨.polynomial 40,[308, 307, 0],⟨areaIndex (3,5,7),true,(141659/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(141659/500000)⟩, ⟨areaIndex (5,7,8),true,(48659/500000)⟩, ⟨areaIndex (2,4,5),true,(160749/500000)⟩,
   ⟨areaIndex (0,3,5),true,(79771/250000)⟩, ⟨areaIndex (0,5,8),true,(33271/250000)⟩, ⟨areaIndex (3,4,7),false,(262269/500000)⟩,
   ⟨areaIndex (4,5,7),true,(61651/500000)⟩, ⟨areaIndex (2,3,4),false,(678503/1000000)⟩, ⟨areaIndex (2,4,5),false,(680557/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(79771/250000)⟩, ⟨areaIndex (0,3,9),true,(313697/1000000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(141659/500000)⟩]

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
  have hsub : exported.all (state23.contains) = true := by decide +kernel
  intro e he
  exact hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmppStage1
