module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmppmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(62609/100000)), ((21139/200000),(141273/250000)), ((76939/200000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(141273/250000)), ((493773/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(371201/500000)), ((119863/1000000),(136549/250000)), ((81623/200000),(907/1000)), ((166853/500000),(434523/500000)), ((830739/1000000),(1)), ((119863/1000000),(321871/500000))]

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
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(17938013743/25000000000)⟩, ⟨areaIndex (3,5,9),false,(802878273/1000000000)⟩, ⟨areaIndex (2,5,9),false,(86294932869/100000000000)⟩,
   ⟨areaIndex (2,3,5),false,(192844673/200000000)⟩, ⟨areaIndex (1,5,9),false,(96234531069/100000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(160412899301/250000000000)⟩,
   ⟨areaIndex (0,1,9),false,(39754062749/62500000000)⟩, ⟨areaIndex (0,1,8),false,(22036128811/31250000000)⟩, ⟨areaIndex (0,1,4),false,(141273/250000)⟩,
   ⟨areaIndex (0,1,3),false,(19620749843/25000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(150323307753/500000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (17938013743/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (802878273/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (86294932869/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (192844673/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (96234531069/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (160412899301/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (39754062749/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (22036128811/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (141273/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (19620749843/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (150323307753/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,3,4,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,4,7,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 3 1 4 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 5 1 3 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 7 2 3 5 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 8 2 3 5 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 9 1 4 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 9 2 4 5 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 4 0 3 5 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 8 2 3 5 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 5 1 3 7 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 4 8 0 1 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 4 9 0 1 3 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 9 0 1 3 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,1,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,3,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,4,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,4,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,4,5,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,5,7,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,4,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (4,5,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (4,7,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def terms40 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-1),[(1,4,9),(0,1,9)]), ((20164/15625),[(1,4,9)]), ((-20164/15625),[(0,4,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (0,1,3) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,1,8) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,1,9) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,2,8) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,2,9) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,3,5) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (1,5,8) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (2,4,5) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (2,4,9) 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (2,5,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (4,5,9) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 0 7 1 4 5 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 3 7 1 4 8 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,4,8,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (2,3,4,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def terms68 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation69 : Relation := .fan (1,5,9) 7

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 0 8 1 3 5 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 7 8 1 2 3 5

def clause71 : Clause := [(relation71.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   clause68_holds S hs,
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 46, 28],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[7, 47, 26],⟨areaIndex (1,5,8),false,(804171/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 45, 21],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 3,[6, 41, 28],⟨areaIndex (2,5,8),false,(48639/62500)⟩⟩,
   .regular ⟨.polynomial 4,[72, 62, 69, 64, 19],⟨areaIndex (0,5,9),true,(55101/500000)⟩⟩, .regular ⟨.polynomial 5,[76, 52, 73, 57, 20],⟨areaIndex (1,2,5),true,(93257/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 51, 55, 54, 11],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 7,[53, 49, 52, 50, 14],⟨areaIndex (1,8,9),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[52, 0, 50, 48, 7],⟨areaIndex (1,7,9),true,(104407/1000000)⟩⟩, .regular ⟨.polynomial 9,[79, 37, 68, 57, 19],⟨areaIndex (1,3,8),true,(106603/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[74, 34, 70, 47, 13],⟨areaIndex (0,3,9),true,(53819/500000)⟩⟩, .regular ⟨.polynomial 11,[4, 35, 58, 48, 14],⟨areaIndex (1,3,9),true,(48107/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(48107/500000)⟩, ⟨areaIndex (0,3,9),true,(53819/500000)⟩, ⟨areaIndex (1,3,8),true,(106603/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(104407/1000000)⟩, ⟨areaIndex (1,8,9),true,(101183/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(93257/1000000)⟩, ⟨areaIndex (0,5,9),true,(55101/500000)⟩, ⟨areaIndex (2,5,8),false,(48639/62500)⟩,
   ⟨areaIndex (1,8,9),false,(104461/200000)⟩, ⟨areaIndex (1,5,8),false,(804171/1000000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[81, 32, 69, 54, 20],⟨areaIndex (1,4,5),true,(26709/250000)⟩⟩, .regular ⟨.polynomial 13,[61, 32, 56, 40, 18],⟨areaIndex (3,4,8),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 40, 61, 47, 17],⟨areaIndex (1,5,7),true,(587/6250)⟩⟩, .regular ⟨.polynomial 15,[58, 32, 56, 34, 12],⟨areaIndex (4,5,8),true,(19871/200000)⟩⟩,
   .regular ⟨.polynomial 16,[59, 5, 35, 86, 58, 75, 26],⟨areaIndex (1,8,9),true,(141981/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 85, 60, 77, 7, 74, 24],⟨areaIndex (0,5,8),true,(13581/125000)⟩⟩,
   .regular ⟨.polynomial 18,[57, 71, 42, 81, 55, 73, 20],⟨areaIndex (0,3,7),true,(57441/500000)⟩⟩, .regular ⟨.polynomial 19,[43, 81, 51, 78, 56, 1, 22],⟨areaIndex (0,8,9),true,(59059/500000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 0, 60, 76, 63, 73, 32],⟨areaIndex (4,7,8),true,(102021/1000000)⟩⟩, .regular ⟨.polynomial 21,[57, 74, 54, 77, 56, 16, 32],⟨areaIndex (4,5,7),true,(19997/200000)⟩⟩,
   .regular ⟨.polynomial 22,[82, 65, 47, 91, 81, 9, 29],⟨areaIndex (0,5,8),true,(54571/500000)⟩⟩, .regular ⟨.polynomial 23,[62, 63, 49, 73, 56, 13, 21],⟨areaIndex (2,3,7),true,(31213/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(31213/250000)⟩, ⟨areaIndex (0,5,8),true,(54571/500000)⟩, ⟨areaIndex (4,5,7),true,(19997/200000)⟩,
   ⟨areaIndex (4,7,8),true,(102021/1000000)⟩, ⟨areaIndex (0,8,9),true,(59059/500000)⟩, ⟨areaIndex (0,3,7),true,(57441/500000)⟩,
   ⟨areaIndex (0,5,8),true,(13581/125000)⟩, ⟨areaIndex (1,8,9),true,(141981/1000000)⟩, ⟨areaIndex (4,5,8),true,(19871/200000)⟩,
   ⟨areaIndex (1,5,7),true,(587/6250)⟩, ⟨areaIndex (3,4,8),true,(101183/1000000)⟩, ⟨areaIndex (1,4,5),true,(26709/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[47, 18, 64, 63, 14, 57, 20],⟨areaIndex (1,3,7),true,(53409/500000)⟩⟩, .regular ⟨.polynomial 25,[95, 9, 85, 68, 93, 11, 31],⟨areaIndex (0,4,8),true,(7257/62500)⟩⟩,
   .regular ⟨.polynomial 26,[96, 45, 85, 68, 92, 53, 34],⟨areaIndex (1,3,8),true,(132293/1000000)⟩⟩, .regular ⟨.polynomial 27,[74, 80, 87, 18, 95, 49, 42],⟨areaIndex (5,7,9),true,(32593/250000)⟩⟩,
   .regular ⟨.polynomial 28,[95, 81, 19],⟨areaIndex (0,1,9),true,(290407/1000000)⟩⟩, .regular ⟨.polynomial 29,[92, 10, 5],⟨areaIndex (0,2,3),true,(166367/500000)⟩⟩,
   .regular ⟨.polynomial 30,[89, 7, 55],⟨areaIndex (0,3,5),true,(147571/500000)⟩⟩, .regular ⟨.polynomial 31,[37, 4, 56],⟨areaIndex (1,5,8),false,(382439/500000)⟩⟩,
   .regular ⟨.polynomial 32,[76, 72, 11],⟨areaIndex (1,4,8),true,(288021/1000000)⟩⟩, .regular ⟨.polynomial 33,[38, 16, 52],⟨areaIndex (1,4,8),false,(164831/250000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 39, 53],⟨areaIndex (1,8,9),false,(128321/250000)⟩⟩, .regular ⟨.polynomial 34,[20, 75, 53],⟨areaIndex (1,5,8),true,(3499/12500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(3499/12500)⟩, ⟨areaIndex (1,8,9),false,(128321/250000)⟩, ⟨areaIndex (1,4,8),false,(164831/250000)⟩,
   ⟨areaIndex (1,4,8),true,(288021/1000000)⟩, ⟨areaIndex (1,5,8),false,(382439/500000)⟩, ⟨areaIndex (0,3,5),true,(147571/500000)⟩,
   ⟨areaIndex (0,2,3),true,(166367/500000)⟩, ⟨areaIndex (0,1,9),true,(290407/1000000)⟩, ⟨areaIndex (5,7,9),true,(32593/250000)⟩,
   ⟨areaIndex (1,3,8),true,(132293/1000000)⟩, ⟨areaIndex (0,4,8),true,(7257/62500)⟩, ⟨areaIndex (1,3,7),true,(53409/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[71, 69, 14],⟨areaIndex (2,4,5),true,(57197/200000)⟩⟩, .regular ⟨.polynomial 36,[70, 67, 9],⟨areaIndex (2,5,9),true,(79093/250000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 61, 17],⟨areaIndex (3,4,7),true,(74051/250000)⟩⟩, .regular ⟨.polynomial 38,[23, 58, 56],⟨areaIndex (4,5,9),true,(57071/200000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 59, 56],⟨areaIndex (4,7,9),true,(288021/1000000)⟩⟩, .regular ⟨.polynomial 40,[34],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[71],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 41,[82],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 42,[7],⟨areaIndex (2,3,4),false,(142803/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[60, 20, 26, 112, 106, 94, 82],⟨areaIndex (2,7,9),true,(23663/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[59, 86, 100, 113, 35, 34, 67],⟨areaIndex (3,7,9),true,(47677/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[59, 38, 100, 114, 16, 94, 71],⟨areaIndex (3,5,7),true,(342327/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(342327/1000000)⟩, ⟨areaIndex (3,7,9),true,(47677/500000)⟩, ⟨areaIndex (2,7,9),true,(23663/200000)⟩,
   ⟨areaIndex (2,3,4),false,(142803/200000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (4,7,9),true,(288021/1000000)⟩, ⟨areaIndex (4,5,9),true,(57071/200000)⟩,
   ⟨areaIndex (3,4,7),true,(74051/250000)⟩, ⟨areaIndex (2,5,9),true,(79093/250000)⟩, ⟨areaIndex (2,4,5),true,(57197/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[60, 39, 101, 115, 107, 21, 69],⟨areaIndex (3,7,8),true,(19749/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[61, 40, 102, 116, 26, 13, 66],⟨areaIndex (5,7,8),true,(122979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[61, 4, 103, 113, 107, 13, 10],⟨areaIndex (4,5,7),true,(2977/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[61, 37, 25, 110, 22, 39, 93],⟨areaIndex (1,8,9),true,(23107/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[62, 38, 26, 111, 105, 5, 11],⟨areaIndex (7,8,9),true,(1792/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[62, 78, 30, 112, 23, 92],⟨areaIndex (2,3,8),true,(10849/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[63, 79, 31, 113, 115, 91, 16],⟨areaIndex (2,8,9),true,(2129/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[62, 16, 99, 30, 123, 24, 112],⟨areaIndex (0,5,7),true,(114021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[63, 42, 23, 29, 124, 25, 113],⟨areaIndex (0,5,8),true,(79051/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[63, 82, 21, 30, 15, 14],⟨areaIndex (2,5,8),false,(86391/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[24, 37, 98, 102, 106, 31],⟨areaIndex (1,3,7),true,(116551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[25, 38, 99, 103, 101, 7],⟨areaIndex (1,7,9),true,(24793/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(24793/200000)⟩, ⟨areaIndex (1,3,7),true,(116551/1000000)⟩, ⟨areaIndex (2,5,8),false,(86391/125000)⟩,
   ⟨areaIndex (0,5,8),true,(79051/500000)⟩, ⟨areaIndex (0,5,7),true,(114021/1000000)⟩, ⟨areaIndex (2,8,9),true,(2129/15625)⟩,
   ⟨areaIndex (2,3,8),true,(10849/100000)⟩, ⟨areaIndex (7,8,9),true,(1792/15625)⟩, ⟨areaIndex (1,8,9),true,(23107/125000)⟩,
   ⟨areaIndex (4,5,7),true,(2977/20000)⟩, ⟨areaIndex (5,7,8),true,(122979/1000000)⟩, ⟨areaIndex (3,7,8),true,(19749/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[65, 79, 8, 27, 74, 72],⟨areaIndex (0,1,8),false,(2221/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[66, 80, 9, 28, 109, 88],⟨areaIndex (3,4,8),true,(102121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[67, 81, 10, 29, 49, 22],⟨areaIndex (4,5,8),true,(103011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[31, 13, 103, 48, 56, 102, 9],⟨areaIndex (2,3,7),true,(174159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[32, 14, 104, 49, 113, 26, 9],⟨areaIndex (2,7,9),true,(12547/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[22, 17, 98, 1, 23, 112],⟨areaIndex (1,5,7),true,(109349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[23, 18, 99, 2, 21, 22],⟨areaIndex (3,4,7),false,(281229/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[24, 19, 100, 3, 24],⟨areaIndex (3,5,7),false,(639841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 18, 99, 101, 139, 136, 134],⟨areaIndex (0,1,7),true,(29507/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 19, 100, 102, 106, 93, 90],⟨areaIndex (3,7,9),true,(29507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 49, 21, 8, 118, 11],⟨areaIndex (1,3,8),true,(142999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[4, 50, 22, 9, 59, 113, 11],⟨areaIndex (1,8,9),true,(206199/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(206199/1000000)⟩, ⟨areaIndex (1,3,8),true,(142999/1000000)⟩, ⟨areaIndex (3,7,9),true,(29507/250000)⟩,
   ⟨areaIndex (0,1,7),true,(29507/250000)⟩, ⟨areaIndex (3,5,7),false,(639841/1000000)⟩, ⟨areaIndex (3,4,7),false,(281229/500000)⟩,
   ⟨areaIndex (1,5,7),true,(109349/1000000)⟩, ⟨areaIndex (2,7,9),true,(12547/100000)⟩, ⟨areaIndex (2,3,7),true,(174159/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(103011/1000000)⟩, ⟨areaIndex (3,4,8),true,(102121/1000000)⟩, ⟨areaIndex (0,1,8),false,(2221/4000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[73, 89, 93, 97, 53, 16, 125],⟨areaIndex (0,7,8),true,(97969/1000000)⟩⟩, .support 43 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [115, 85] ⟨areaIndex (0,4,9),true,(175969/500000)⟩,
   .regular ⟨.polynomial 44,[114, 25],⟨areaIndex (1,3,4),true,(139719/200000)⟩⟩, .regular ⟨.polynomial 45,[115, 26],⟨areaIndex (1,3,5),true,(139719/200000)⟩⟩,
   .regular ⟨.polynomial 46,[116, 23],⟨areaIndex (1,4,9),true,(357269/500000)⟩⟩, .regular ⟨.polynomial 47,[108, 28],⟨areaIndex (2,3,5),true,(139719/200000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 59, 19],⟨areaIndex (0,1,3),true,(349461/1000000)⟩⟩, .regular ⟨.polynomial 49,[10, 6, 119],⟨areaIndex (0,1,8),true,(308997/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 133, 20],⟨areaIndex (0,1,9),true,(334993/1000000)⟩⟩, .regular ⟨.polynomial 51,[144, 8, 112],⟨areaIndex (0,2,8),true,(283969/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[145, 135, 17],⟨areaIndex (0,2,9),true,(31147/100000)⟩⟩, .regular ⟨.polynomial 53,[142, 26, 108],⟨areaIndex (0,3,5),true,(172051/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(172051/500000)⟩, ⟨areaIndex (0,2,9),true,(31147/100000)⟩, ⟨areaIndex (0,2,8),true,(283969/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(334993/1000000)⟩, ⟨areaIndex (0,1,8),true,(308997/1000000)⟩, ⟨areaIndex (0,1,3),true,(349461/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(139719/200000)⟩, ⟨areaIndex (1,4,9),true,(357269/500000)⟩, ⟨areaIndex (1,3,5),true,(139719/200000)⟩,
   ⟨areaIndex (1,3,4),true,(139719/200000)⟩, ⟨areaIndex (0,4,9),true,(175969/500000)⟩, ⟨areaIndex (0,7,8),true,(97969/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 2,[89, 12, 103],⟨areaIndex (1,4,8),false,(297553/500000)⟩⟩, .regular ⟨.polynomial 54,[19, 125, 35],⟨areaIndex (1,5,8),true,(20333/62500)⟩⟩,
   .regular ⟨.polynomial 55,[121, 119, 35],⟨areaIndex (2,4,5),true,(6697/20000)⟩⟩, .regular ⟨.polynomial 56,[121, 32, 106],⟨areaIndex (2,4,9),true,(20141/62500)⟩⟩,
   .regular ⟨.polynomial 57,[121, 23, 60],⟨areaIndex (2,5,9),true,(174421/500000)⟩⟩, .regular ⟨.polynomial 58,[26, 108, 106],⟨areaIndex (4,5,9),true,(289011/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[158, 13, 9, 77, 94],⟨areaIndex (0,1,4),true,(106241/1000000)⟩⟩, .regular ⟨.polynomial 6,[142, 79, 140, 16, 96],⟨areaIndex (1,2,3),true,(12833/125000)⟩⟩,
   .regular ⟨.polynomial 60,[17, 132, 21, 136, 7],⟨areaIndex (1,3,7),true,(131519/1000000)⟩⟩, .regular ⟨.polynomial 8,[137, 21, 16, 133, 8],⟨areaIndex (1,7,9),true,(143887/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[2, 121, 19, 131, 49],⟨areaIndex (1,3,9),true,(104363/1000000)⟩⟩, .regular ⟨.polynomial 62,[20, 46, 2, 33, 28],⟨areaIndex (1,3,8),true,(36631/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(36631/250000)⟩, ⟨areaIndex (1,3,9),true,(104363/1000000)⟩, ⟨areaIndex (1,7,9),true,(143887/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(131519/1000000)⟩, ⟨areaIndex (1,2,3),true,(12833/125000)⟩, ⟨areaIndex (0,1,4),true,(106241/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(289011/1000000)⟩, ⟨areaIndex (2,5,9),true,(174421/500000)⟩, ⟨areaIndex (2,4,9),true,(20141/62500)⟩,
   ⟨areaIndex (2,4,5),true,(6697/20000)⟩, ⟨areaIndex (1,5,8),true,(20333/62500)⟩, ⟨areaIndex (1,4,8),false,(297553/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 63,[18, 47, 32, 121, 28],⟨areaIndex (2,3,8),true,(66563/500000)⟩⟩, .regular ⟨.polynomial 12,[6, 7, 154, 20, 105],⟨areaIndex (1,4,5),true,(27597/250000)⟩⟩,
   .regular ⟨.polynomial 13,[23, 117, 65, 125, 103],⟨areaIndex (3,4,8),true,(102599/1000000)⟩⟩, .regular ⟨.polynomial 14,[57, 51, 23, 132, 56],⟨areaIndex (1,5,7),true,(5491/50000)⟩⟩,
   .regular ⟨.polynomial 15,[67, 117, 14, 119, 65],⟨areaIndex (4,5,8),true,(11113/100000)⟩⟩, .regular ⟨.polynomial 64,[3, 154, 11, 32, 24, 45, 105],⟨areaIndex (0,4,7),true,(65387/500000)⟩⟩,
   .regular ⟨.polynomial 18,[24, 155, 126, 165, 139, 46, 104],⟨areaIndex (0,3,7),true,(117643/1000000)⟩⟩, .regular ⟨.polynomial 19,[127, 21, 14, 162, 140, 46, 60],⟨areaIndex (0,8,9),true,(13933/100000)⟩⟩,
   .regular ⟨.polynomial 20,[148, 0, 144, 30, 71, 157, 116],⟨areaIndex (4,7,8),true,(5697/50000)⟩⟩, .regular ⟨.polynomial 65,[72, 35, 124, 12, 28, 56, 38],⟨areaIndex (1,8,9),true,(207629/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[27, 5, 22, 73, 174, 7, 112],⟨areaIndex (0,4,8),true,(2979/20000)⟩⟩, .regular ⟨.polynomial 27,[31, 160, 23, 13, 175, 37, 122],⟨areaIndex (5,7,9),true,(159853/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(159853/1000000)⟩, ⟨areaIndex (0,4,8),true,(2979/20000)⟩, ⟨areaIndex (1,8,9),true,(207629/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(5697/50000)⟩, ⟨areaIndex (0,8,9),true,(13933/100000)⟩, ⟨areaIndex (0,3,7),true,(117643/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(65387/500000)⟩, ⟨areaIndex (4,5,8),true,(11113/100000)⟩, ⟨areaIndex (1,5,7),true,(5491/50000)⟩,
   ⟨areaIndex (3,4,8),true,(102599/1000000)⟩, ⟨areaIndex (1,4,5),true,(27597/250000)⟩, ⟨areaIndex (2,3,8),true,(66563/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 66,[1, 4, 127],⟨areaIndex (0,4,9),true,(2383/6250)⟩⟩, .regular ⟨.polynomial 31,[115, 13, 134],⟨areaIndex (1,5,8),false,(750647/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[154, 150, 5],⟨areaIndex (1,4,8),true,(14997/50000)⟩⟩, .regular ⟨.polynomial 33,[116, 5, 130],⟨areaIndex (1,4,8),false,(148419/250000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 117, 131],⟨areaIndex (1,8,9),false,(100273/200000)⟩⟩, .regular ⟨.polynomial 34,[13, 153, 63],⟨areaIndex (1,5,8),true,(325799/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[17, 148, 15],⟨areaIndex (2,3,4),true,(13149/40000)⟩⟩, .regular ⟨.polynomial 37,[16, 66, 10],⟨areaIndex (3,4,7),true,(78821/250000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 135, 133],⟨areaIndex (4,5,9),true,(29713/100000)⟩⟩, .regular ⟨.polynomial 39,[12, 136, 64],⟨areaIndex (4,7,9),true,(80407/250000)⟩⟩,
   .support 68 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [38, 6] ⟨areaIndex (0,1,4),true,(129677/1000000)⟩, .regular ⟨.polynomial 40,[27],⟨areaIndex (1,2,5),true,(12833/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(12833/125000)⟩, ⟨areaIndex (0,1,4),true,(129677/1000000)⟩, ⟨areaIndex (4,7,9),true,(80407/250000)⟩,
   ⟨areaIndex (4,5,9),true,(29713/100000)⟩, ⟨areaIndex (3,4,7),true,(78821/250000)⟩, ⟨areaIndex (2,3,4),true,(13149/40000)⟩,
   ⟨areaIndex (1,5,8),true,(325799/1000000)⟩, ⟨areaIndex (1,8,9),false,(100273/200000)⟩, ⟨areaIndex (1,4,8),false,(148419/250000)⟩,
   ⟨areaIndex (1,4,8),true,(14997/50000)⟩, ⟨areaIndex (1,5,8),false,(750647/1000000)⟩, ⟨areaIndex (0,4,9),true,(2383/6250)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[42],⟨areaIndex (3,4,5),false,(60281/200000)⟩⟩, .regular ⟨.polynomial 42,[6],⟨areaIndex (2,4,5),false,(26851/40000)⟩⟩,
   .regular ⟨.polynomial 42,[35],⟨areaIndex (2,3,4),false,(13303/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[62, 163, 50, 54, 40, 172, 68],⟨areaIndex (2,7,9),true,(69393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[136, 30, 177, 55, 40, 48, 148],⟨areaIndex (3,5,7),true,(88769/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[137, 31, 178, 56, 184, 29, 146],⟨areaIndex (3,7,8),true,(4033/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[138, 32, 179, 57, 69, 12, 143],⟨areaIndex (5,7,8),true,(35441/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[138, 3, 180, 190, 184, 40, 10],⟨areaIndex (4,5,7),true,(157639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[138, 29, 21, 187, 181, 58, 10],⟨areaIndex (7,8,9),true,(3061/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[136, 13, 173, 36, 197, 45, 186],⟨areaIndex (0,5,7),true,(14889/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[137, 31, 19, 34, 198, 46, 187],⟨areaIndex (0,5,8),true,(2769/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[137, 156, 17, 35, 11, 88],⟨areaIndex (2,5,8),false,(677953/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(677953/1000000)⟩, ⟨areaIndex (0,5,8),true,(2769/15625)⟩, ⟨areaIndex (0,5,7),true,(14889/125000)⟩,
   ⟨areaIndex (7,8,9),true,(3061/25000)⟩, ⟨areaIndex (4,5,7),true,(157639/1000000)⟩, ⟨areaIndex (5,7,8),true,(35441/250000)⟩,
   ⟨areaIndex (3,7,8),true,(4033/40000)⟩, ⟨areaIndex (3,5,7),true,(88769/250000)⟩, ⟨areaIndex (2,7,9),true,(69393/500000)⟩,
   ⟨areaIndex (2,3,4),false,(13303/20000)⟩, ⟨areaIndex (2,4,5),false,(26851/40000)⟩, ⟨areaIndex (3,4,5),false,(60281/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[20, 27, 172, 176, 57, 36],⟨areaIndex (1,3,7),true,(33097/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[21, 28, 173, 177, 56, 27],⟨areaIndex (1,7,9),true,(72229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[139, 153, 28, 23, 148, 146],⟨areaIndex (0,1,8),false,(553443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[140, 154, 29, 24, 60, 162],⟨areaIndex (3,4,8),true,(103839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[141, 155, 30, 25, 38, 19],⟨areaIndex (4,5,8),true,(111133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[27, 10, 177, 37, 45, 59, 40],⟨areaIndex (2,3,7),true,(22619/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[95, 13, 171, 0, 18, 62],⟨areaIndex (1,5,7),true,(55911/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[96, 14, 172, 1, 96],⟨areaIndex (3,5,7),false,(79131/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[18, 12, 173, 175, 17, 19],⟨areaIndex (3,4,7),false,(104521/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[19, 13, 174, 176, 178, 168, 165],⟨areaIndex (3,7,9),true,(7423/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 15, 173, 175, 213, 210, 62],⟨areaIndex (0,1,7),true,(122629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 38, 17, 7, 68, 10],⟨areaIndex (1,3,8),true,(161083/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(161083/1000000)⟩, ⟨areaIndex (0,1,7),true,(122629/1000000)⟩, ⟨areaIndex (3,7,9),true,(7423/62500)⟩,
   ⟨areaIndex (3,4,7),false,(104521/200000)⟩, ⟨areaIndex (3,5,7),false,(79131/125000)⟩, ⟨areaIndex (1,5,7),true,(55911/500000)⟩,
   ⟨areaIndex (2,3,7),true,(22619/125000)⟩, ⟨areaIndex (4,5,8),true,(111133/1000000)⟩, ⟨areaIndex (3,4,8),true,(103839/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(553443/1000000)⟩, ⟨areaIndex (1,7,9),true,(72229/500000)⟩, ⟨areaIndex (1,3,7),true,(33097/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[3, 39, 18, 8, 49, 67, 10],⟨areaIndex (1,8,9),true,(230049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[4, 40, 19, 9, 182, 57, 21],⟨areaIndex (2,8,9),true,(146327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[146, 163, 165, 9, 44, 16, 199],⟨areaIndex (0,7,8),true,(633/6250)⟩⟩, .regular ⟨.polynomial 44,[187, 21],⟨areaIndex (1,3,4),true,(28027/40000)⟩⟩,
   .regular ⟨.polynomial 45,[188, 22],⟨areaIndex (1,3,5),true,(28027/40000)⟩⟩, .regular ⟨.polynomial 46,[189, 20],⟨areaIndex (1,4,9),true,(72229/100000)⟩⟩,
   .regular ⟨.polynomial 47,[181, 24],⟨areaIndex (2,3,5),true,(28027/40000)⟩⟩, .regular ⟨.polynomial 48,[8, 48, 18],⟨areaIndex (0,1,3),true,(18633/50000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 5, 192],⟨areaIndex (0,1,8),true,(316909/1000000)⟩⟩, .regular ⟨.polynomial 52,[216, 206, 29],⟨areaIndex (0,2,9),true,(162393/500000)⟩⟩,
   .regular ⟨.polynomial 53,[213, 23, 179],⟨areaIndex (0,3,5),true,(22701/62500)⟩⟩, .regular ⟨.polynomial 2,[160, 10, 174],⟨areaIndex (1,4,8),false,(71407/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(71407/125000)⟩, ⟨areaIndex (0,3,5),true,(22701/62500)⟩, ⟨areaIndex (0,2,9),true,(162393/500000)⟩,
   ⟨areaIndex (0,1,8),true,(316909/1000000)⟩, ⟨areaIndex (0,1,3),true,(18633/50000)⟩, ⟨areaIndex (2,3,5),true,(28027/40000)⟩,
   ⟨areaIndex (1,4,9),true,(72229/100000)⟩, ⟨areaIndex (1,3,5),true,(28027/40000)⟩, ⟨areaIndex (1,3,4),true,(28027/40000)⟩,
   ⟨areaIndex (0,7,8),true,(633/6250)⟩, ⟨areaIndex (2,8,9),true,(146327/1000000)⟩, ⟨areaIndex (1,8,9),true,(230049/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 54,[17, 196, 29],⟨areaIndex (1,5,8),true,(173293/500000)⟩⟩, .regular ⟨.polynomial 69,[18, 23, 49],⟨areaIndex (1,5,9),true,(416133/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[193, 191, 30],⟨areaIndex (2,4,5),true,(343639/1000000)⟩⟩, .regular ⟨.polynomial 56,[193, 13, 178],⟨areaIndex (2,4,9),true,(332327/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[23, 179, 177],⟨areaIndex (4,5,9),true,(297133/1000000)⟩⟩, .regular ⟨.polynomial 6,[212, 66, 210, 13, 166],⟨areaIndex (1,2,3),true,(52711/500000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 202, 18, 206, 6],⟨areaIndex (1,3,7),true,(140293/1000000)⟩⟩, .regular ⟨.polynomial 8,[207, 18, 13, 203, 7],⟨areaIndex (1,7,9),true,(155039/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[2, 191, 16, 201, 41],⟨areaIndex (1,3,9),true,(56353/500000)⟩⟩, .regular ⟨.polynomial 62,[17, 39, 2, 29, 24],⟨areaIndex (1,3,8),true,(32611/200000)⟩⟩,
   .regular ⟨.polynomial 63,[15, 40, 28, 191, 26],⟨areaIndex (2,3,8),true,(138179/1000000)⟩⟩, .regular ⟨.polynomial 12,[48, 6, 224, 17, 175],⟨areaIndex (1,4,5),true,(120099/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(120099/1000000)⟩, ⟨areaIndex (2,3,8),true,(138179/1000000)⟩, ⟨areaIndex (1,3,8),true,(32611/200000)⟩,
   ⟨areaIndex (1,3,9),true,(56353/500000)⟩, ⟨areaIndex (1,7,9),true,(155039/1000000)⟩, ⟨areaIndex (1,3,7),true,(140293/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(52711/500000)⟩, ⟨areaIndex (4,5,9),true,(297133/1000000)⟩, ⟨areaIndex (2,4,9),true,(332327/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(343639/1000000)⟩, ⟨areaIndex (1,5,9),true,(416133/1000000)⟩, ⟨areaIndex (1,5,8),true,(173293/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 13,[20, 187, 57, 195, 173],⟨areaIndex (3,4,8),true,(20811/200000)⟩⟩, .regular ⟨.polynomial 14,[49, 44, 20, 202, 126],⟨areaIndex (1,5,7),true,(22407/200000)⟩⟩,
   .regular ⟨.polynomial 15,[59, 187, 13, 189, 57],⟨areaIndex (4,5,8),true,(59963/500000)⟩⟩, .regular ⟨.polynomial 64,[3, 224, 10, 28, 21, 41, 175],⟨areaIndex (0,4,7),true,(34717/250000)⟩⟩,
   .regular ⟨.polynomial 18,[21, 225, 196, 235, 209, 42, 174],⟨areaIndex (0,3,7),true,(7401/62500)⟩⟩, .regular ⟨.polynomial 70,[197, 20, 15, 232, 8, 42, 179],⟨areaIndex (0,8,9),true,(148551/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[218, 0, 214, 65, 63, 227, 186],⟨areaIndex (4,7,8),true,(60661/500000)⟩⟩, .regular ⟨.polynomial 65,[64, 33, 194, 12, 25, 49, 34],⟨areaIndex (1,8,9),true,(1453/6250)⟩⟩,
   .regular ⟨.polynomial 25,[24, 5, 21, 65, 244, 7, 182],⟨areaIndex (0,4,8),true,(41233/250000)⟩⟩, .regular ⟨.polynomial 27,[28, 230, 22, 13, 245, 35, 192],⟨areaIndex (5,7,9),true,(42213/250000)⟩⟩,
   .regular ⟨.polynomial 66,[1, 4, 197],⟨areaIndex (0,4,9),true,(406483/1000000)⟩⟩, .regular ⟨.polynomial 31,[185, 13, 204],⟨areaIndex (1,5,8),false,(183529/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(183529/250000)⟩, ⟨areaIndex (0,4,9),true,(406483/1000000)⟩, ⟨areaIndex (5,7,9),true,(42213/250000)⟩,
   ⟨areaIndex (0,4,8),true,(41233/250000)⟩, ⟨areaIndex (1,8,9),true,(1453/6250)⟩, ⟨areaIndex (4,7,8),true,(60661/500000)⟩,
   ⟨areaIndex (0,8,9),true,(148551/1000000)⟩, ⟨areaIndex (0,3,7),true,(7401/62500)⟩, ⟨areaIndex (0,4,7),true,(34717/250000)⟩,
   ⟨areaIndex (4,5,8),true,(59963/500000)⟩, ⟨areaIndex (1,5,7),true,(22407/200000)⟩, ⟨areaIndex (3,4,8),true,(20811/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 32,[224, 220, 5],⟨areaIndex (1,4,8),true,(153661/500000)⟩⟩, .regular ⟨.polynomial 33,[186, 5, 200],⟨areaIndex (1,4,8),false,(22753/40000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 187, 201],⟨areaIndex (1,8,9),false,(493983/1000000)⟩⟩, .regular ⟨.polynomial 34,[13, 223, 56],⟨areaIndex (1,5,8),true,(346799/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[17, 218, 15],⟨areaIndex (2,3,4),true,(167617/500000)⟩⟩, .regular ⟨.polynomial 37,[16, 59, 10],⟨areaIndex (3,4,7),true,(163101/500000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 205, 203],⟨areaIndex (4,5,9),true,(152963/500000)⟩⟩, .regular ⟨.polynomial 39,[12, 206, 58],⟨areaIndex (4,7,9),true,(168381/500000)⟩⟩,
   .support 68 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 6] ⟨areaIndex (0,1,4),true,(17587/125000)⟩, .regular ⟨.polynomial 40,[27],⟨areaIndex (1,2,5),true,(52711/500000)⟩⟩,
   .regular ⟨.polynomial 41,[39],⟨areaIndex (3,4,5),false,(11973/40000)⟩⟩, .regular ⟨.polynomial 42,[6],⟨areaIndex (2,4,5),false,(332383/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(332383/500000)⟩, ⟨areaIndex (3,4,5),false,(11973/40000)⟩, ⟨areaIndex (1,2,5),true,(52711/500000)⟩,
   ⟨areaIndex (0,1,4),true,(17587/125000)⟩, ⟨areaIndex (4,7,9),true,(168381/500000)⟩, ⟨areaIndex (4,5,9),true,(152963/500000)⟩,
   ⟨areaIndex (3,4,7),true,(163101/500000)⟩, ⟨areaIndex (2,3,4),true,(167617/500000)⟩, ⟨areaIndex (1,5,8),true,(346799/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(493983/1000000)⟩, ⟨areaIndex (1,4,8),false,(22753/40000)⟩, ⟨areaIndex (1,4,8),true,(153661/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 42,[33],⟨areaIndex (2,3,4),false,(656361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[58, 233, 46, 50, 39, 242, 47],⟨areaIndex (2,7,9),true,(28753/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[206, 30, 247, 51, 39, 45, 218],⟨areaIndex (3,5,7),true,(361181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[207, 31, 248, 52, 254, 29, 216],⟨areaIndex (3,7,8),true,(51621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[208, 32, 249, 53, 65, 12, 213],⟨areaIndex (5,7,8),true,(30127/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[208, 3, 250, 260, 254, 38, 10],⟨areaIndex (4,5,7),true,(40047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[208, 29, 21, 257, 251, 56, 10],⟨areaIndex (7,8,9),true,(124713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[206, 13, 243, 36, 267, 44, 256],⟨areaIndex (0,5,7),true,(1211/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[207, 31, 19, 34, 268, 45, 257],⟨areaIndex (0,5,8),true,(185857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[207, 226, 17, 35, 11, 158],⟨areaIndex (2,5,8),false,(82819/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[20, 27, 242, 246, 54, 36],⟨areaIndex (1,3,7),true,(28243/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[21, 28, 243, 247, 53, 27],⟨areaIndex (1,7,9),true,(1561/10000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(1561/10000)⟩, ⟨areaIndex (1,3,7),true,(28243/200000)⟩, ⟨areaIndex (2,5,8),false,(82819/125000)⟩,
   ⟨areaIndex (0,5,8),true,(185857/1000000)⟩, ⟨areaIndex (0,5,7),true,(1211/10000)⟩, ⟨areaIndex (7,8,9),true,(124713/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(40047/250000)⟩, ⟨areaIndex (5,7,8),true,(30127/200000)⟩, ⟨areaIndex (3,7,8),true,(51621/500000)⟩,
   ⟨areaIndex (3,5,7),true,(361181/1000000)⟩, ⟨areaIndex (2,7,9),true,(28753/200000)⟩, ⟨areaIndex (2,3,4),false,(656361/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[209, 223, 28, 23, 218, 216],⟨areaIndex (0,1,8),false,(55147/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[210, 224, 29, 24, 57, 232],⟨areaIndex (3,4,8),true,(52411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[26, 9, 246, 36, 44, 55, 39],⟨areaIndex (2,3,7),true,(185829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[27, 10, 247, 37, 42, 231, 228],⟨areaIndex (3,7,9),true,(60303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[165, 13, 241, 1, 18, 59],⟨areaIndex (1,5,7),true,(3557/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[166, 14, 242, 2, 166],⟨areaIndex (3,5,7),false,(628171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[18, 12, 243, 245, 17, 19],⟨areaIndex (3,4,7),false,(128647/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 14, 242, 244, 282, 279, 58],⟨areaIndex (0,1,7),true,(124429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 37, 16, 6, 64, 9],⟨areaIndex (1,3,8),true,(84671/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 38, 17, 7, 48, 63, 9],⟨areaIndex (1,8,9),true,(121923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 39, 18, 8, 251, 54, 20],⟨areaIndex (2,8,9),true,(151357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[215, 232, 234, 44, 43, 15, 268],⟨areaIndex (0,7,8),true,(102587/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(102587/1000000)⟩, ⟨areaIndex (2,8,9),true,(151357/1000000)⟩, ⟨areaIndex (1,8,9),true,(121923/500000)⟩,
   ⟨areaIndex (1,3,8),true,(84671/500000)⟩, ⟨areaIndex (0,1,7),true,(124429/1000000)⟩, ⟨areaIndex (3,4,7),false,(128647/250000)⟩,
   ⟨areaIndex (3,5,7),false,(628171/1000000)⟩, ⟨areaIndex (1,5,7),true,(3557/31250)⟩, ⟨areaIndex (3,7,9),true,(60303/500000)⟩,
   ⟨areaIndex (2,3,7),true,(185829/1000000)⟩, ⟨areaIndex (3,4,8),true,(52411/500000)⟩, ⟨areaIndex (0,1,8),false,(55147/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 44,[256, 20],⟨areaIndex (1,3,4),true,(175773/250000)⟩⟩, .regular ⟨.polynomial 45,[257, 21],⟨areaIndex (1,3,5),true,(175773/250000)⟩⟩,
   .regular ⟨.polynomial 46,[258, 19],⟨areaIndex (1,4,9),true,(724563/1000000)⟩⟩, .regular ⟨.polynomial 47,[250, 23],⟨areaIndex (2,3,5),true,(175773/250000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 47, 17],⟨areaIndex (0,1,3),true,(19203/50000)⟩⟩, .regular ⟨.polynomial 49,[9, 5, 261],⟨areaIndex (0,1,8),true,(20001/62500)⟩⟩,
   .regular ⟨.polynomial 52,[285, 275, 28],⟨areaIndex (0,2,9),true,(65953/200000)⟩⟩, .regular ⟨.polynomial 53,[282, 22, 248],⟨areaIndex (0,3,5),true,(371857/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[229, 10, 243],⟨areaIndex (1,4,8),false,(557459/1000000)⟩⟩, .regular ⟨.polynomial 54,[16, 265, 28],⟨areaIndex (1,5,8),true,(357459/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[17, 22, 48],⟨areaIndex (1,5,9),true,(54847/125000)⟩⟩, .regular ⟨.polynomial 55,[262, 260, 29],⟨areaIndex (2,4,5),true,(86547/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(86547/250000)⟩, ⟨areaIndex (1,5,9),true,(54847/125000)⟩, ⟨areaIndex (1,5,8),true,(357459/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(557459/1000000)⟩, ⟨areaIndex (0,3,5),true,(371857/1000000)⟩, ⟨areaIndex (0,2,9),true,(65953/200000)⟩,
   ⟨areaIndex (0,1,8),true,(20001/62500)⟩, ⟨areaIndex (0,1,3),true,(19203/50000)⟩, ⟨areaIndex (2,3,5),true,(175773/250000)⟩,
   ⟨areaIndex (1,4,9),true,(724563/1000000)⟩, ⟨areaIndex (1,3,5),true,(175773/250000)⟩, ⟨areaIndex (1,3,4),true,(175773/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 6,[279, 63, 277, 11, 233],⟨areaIndex (1,2,3),true,(27069/250000)⟩⟩, .regular ⟨.polynomial 60,[12, 269, 16, 273, 4],⟨areaIndex (1,3,7),true,(72773/500000)⟩⟩,
   .regular ⟨.polynomial 8,[274, 16, 11, 270, 5],⟨areaIndex (1,7,9),true,(80779/500000)⟩⟩, .regular ⟨.polynomial 61,[2, 258, 14, 268, 38],⟨areaIndex (1,3,9),true,(57481/500000)⟩⟩,
   .regular ⟨.polynomial 62,[15, 36, 2, 26, 21],⟨areaIndex (1,3,8),true,(170709/1000000)⟩⟩, .regular ⟨.polynomial 63,[13, 37, 26, 258, 23],⟨areaIndex (2,3,8),true,(143067/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[45, 47, 291, 15, 242],⟨areaIndex (1,4,5),true,(25093/200000)⟩⟩, .regular ⟨.polynomial 13,[18, 254, 54, 262, 240],⟨areaIndex (3,4,8),true,(52537/500000)⟩⟩,
   .regular ⟨.polynomial 14,[46, 41, 18, 269, 193],⟨areaIndex (1,5,7),true,(14259/125000)⟩⟩, .regular ⟨.polynomial 15,[56, 254, 11, 256, 54],⟨areaIndex (4,5,8),true,(25031/200000)⟩⟩,
   .regular ⟨.polynomial 64,[3, 291, 51, 26, 19, 38, 242],⟨areaIndex (0,4,7),true,(71429/500000)⟩⟩, .regular ⟨.polynomial 18,[19, 292, 263, 302, 276, 39, 241],⟨areaIndex (0,3,7),true,(11889/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(11889/100000)⟩, ⟨areaIndex (0,4,7),true,(71429/500000)⟩, ⟨areaIndex (4,5,8),true,(25031/200000)⟩,
   ⟨areaIndex (1,5,7),true,(14259/125000)⟩, ⟨areaIndex (3,4,8),true,(52537/500000)⟩, ⟨areaIndex (1,4,5),true,(25093/200000)⟩,
   ⟨areaIndex (2,3,8),true,(143067/1000000)⟩, ⟨areaIndex (1,3,8),true,(170709/1000000)⟩, ⟨areaIndex (1,3,9),true,(57481/500000)⟩,
   ⟨areaIndex (1,7,9),true,(80779/500000)⟩, ⟨areaIndex (1,3,7),true,(72773/500000)⟩, ⟨areaIndex (1,2,3),true,(27069/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 70,[264, 18, 13, 299, 8, 39, 246],⟨areaIndex (0,8,9),true,(478/3125)⟩⟩, .regular ⟨.polynomial 20,[285, 0, 281, 62, 60, 294, 253],⟨areaIndex (4,7,8),true,(12673/100000)⟩⟩,
   .regular ⟨.polynomial 25,[21, 4, 18, 61, 310, 6, 248],⟨areaIndex (0,4,8),true,(173827/1000000)⟩⟩, .regular ⟨.polynomial 71,[14, 46, 23, 283, 53, 47, 249],⟨areaIndex (2,7,8),true,(187/2000)⟩⟩,
   .regular ⟨.polynomial 27,[26, 297, 20, 13, 312, 36, 259],⟨areaIndex (5,7,9),true,(21769/125000)⟩⟩, .regular ⟨.polynomial 66,[2, 4, 264],⟨areaIndex (0,4,9),true,(419787/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[252, 13, 271],⟨areaIndex (1,5,8),false,(363231/500000)⟩⟩, .regular ⟨.polynomial 32,[291, 287, 5],⟨areaIndex (1,4,8),true,(31273/100000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 253, 267],⟨areaIndex (1,8,9),false,(19543/40000)⟩⟩, .regular ⟨.polynomial 34,[12, 289, 52],⟨areaIndex (1,5,8),true,(357707/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[16, 284, 14],⟨areaIndex (2,3,4),true,(341141/1000000)⟩⟩, .regular ⟨.polynomial 36,[284, 57, 6],⟨areaIndex (2,5,9),true,(410917/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(410917/1000000)⟩, ⟨areaIndex (2,3,4),true,(341141/1000000)⟩, ⟨areaIndex (1,5,8),true,(357707/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(19543/40000)⟩, ⟨areaIndex (1,4,8),true,(31273/100000)⟩, ⟨areaIndex (1,5,8),false,(363231/500000)⟩,
   ⟨areaIndex (0,4,9),true,(419787/1000000)⟩, ⟨areaIndex (5,7,9),true,(21769/125000)⟩, ⟨areaIndex (2,7,8),true,(187/2000)⟩,
   ⟨areaIndex (0,4,8),true,(173827/1000000)⟩, ⟨areaIndex (4,7,8),true,(12673/100000)⟩, ⟨areaIndex (0,8,9),true,(478/3125)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 37,[16, 56, 10],⟨areaIndex (3,4,7),true,(167523/500000)⟩⟩, .regular ⟨.polynomial 38,[15, 272, 270],⟨areaIndex (4,5,9),true,(62231/200000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 273, 55],⟨areaIndex (4,7,9),true,(344443/1000000)⟩⟩, .support 68 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [33, 30] ⟨areaIndex (0,1,4),true,(145631/1000000)⟩,
   .regular ⟨.polynomial 40,[27],⟨areaIndex (1,2,5),true,(27069/250000)⟩⟩, .regular ⟨.polynomial 41,[37],⟨areaIndex (3,4,5),false,(74227/250000)⟩⟩,
   .regular ⟨.polynomial 42,[7],⟨areaIndex (2,4,5),false,(658859/1000000)⟩⟩, .regular ⟨.polynomial 42,[31],⟨areaIndex (2,3,4),false,(163453/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[55, 300, 44, 48, 37, 309, 45],⟨areaIndex (2,7,9),true,(29219/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[273, 30, 314, 49, 37, 43, 285],⟨areaIndex (3,5,7),true,(22787/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[274, 31, 315, 50, 321, 29, 283],⟨areaIndex (3,7,8),true,(104361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[275, 32, 316, 51, 62, 13, 280],⟨areaIndex (5,7,8),true,(19411/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(19411/125000)⟩, ⟨areaIndex (3,7,8),true,(104361/1000000)⟩, ⟨areaIndex (3,5,7),true,(22787/62500)⟩,
   ⟨areaIndex (2,7,9),true,(29219/200000)⟩, ⟨areaIndex (2,3,4),false,(163453/250000)⟩, ⟨areaIndex (2,4,5),false,(658859/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(74227/250000)⟩, ⟨areaIndex (1,2,5),true,(27069/250000)⟩, ⟨areaIndex (0,1,4),true,(145631/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(344443/1000000)⟩, ⟨areaIndex (4,5,9),true,(62231/200000)⟩, ⟨areaIndex (3,4,7),true,(167523/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[275, 3, 317, 327, 321, 36, 10],⟨areaIndex (4,5,7),true,(32263/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[275, 29, 22, 324, 318, 57, 10],⟨areaIndex (7,8,9),true,(126201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[273, 13, 310, 36, 334, 42, 323],⟨areaIndex (0,5,7),true,(60999/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[274, 31, 19, 34, 335, 43, 324],⟨areaIndex (0,5,8),true,(190513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[274, 293, 18, 35, 11, 225],⟨areaIndex (2,5,8),false,(81909/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[44, 27, 309, 313, 52, 36],⟨areaIndex (1,3,7),true,(72887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[275, 289, 56, 22, 284, 282],⟨areaIndex (0,1,8),false,(68821/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[276, 290, 57, 23, 54, 298],⟨areaIndex (3,4,8),true,(26409/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[25, 8, 312, 35, 43, 52, 38],⟨areaIndex (2,3,7),true,(94943/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[26, 9, 313, 36, 41, 297, 294],⟨areaIndex (3,7,9),true,(24301/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[231, 12, 307, 1, 17, 56],⟨areaIndex (1,5,7),true,(3613/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[232, 13, 308, 2, 232],⟨areaIndex (3,5,7),false,(312057/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(312057/500000)⟩, ⟨areaIndex (1,5,7),true,(3613/31250)⟩, ⟨areaIndex (3,7,9),true,(24301/200000)⟩,
   ⟨areaIndex (2,3,7),true,(94943/500000)⟩, ⟨areaIndex (3,4,8),true,(26409/250000)⟩, ⟨areaIndex (0,1,8),false,(68821/125000)⟩,
   ⟨areaIndex (1,3,7),true,(72887/500000)⟩, ⟨areaIndex (2,5,8),false,(81909/125000)⟩, ⟨areaIndex (0,5,8),true,(190513/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(60999/500000)⟩, ⟨areaIndex (7,8,9),true,(126201/1000000)⟩, ⟨areaIndex (4,5,7),true,(32263/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 11, 309, 311, 16, 18],⟨areaIndex (3,4,7),false,(511147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 13, 33, 310, 348, 345, 55],⟨areaIndex (0,1,7),true,(125219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 36, 15, 6, 61, 8],⟨areaIndex (1,3,8),true,(43419/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 37, 16, 7, 47, 60, 48],⟨areaIndex (1,8,9),true,(124527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 16, 17, 305, 317, 28, 19],⟨areaIndex (2,8,9),true,(19259/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[281, 298, 300, 43, 42, 14, 334],⟨areaIndex (0,7,8),true,(5161/50000)⟩⟩,
   .regular ⟨.polynomial 44,[322, 19],⟨areaIndex (1,3,4),true,(704211/1000000)⟩⟩, .regular ⟨.polynomial 45,[323, 20],⟨areaIndex (1,3,5),true,(704211/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[324, 18],⟨areaIndex (1,4,9),true,(726051/1000000)⟩⟩, .regular ⟨.polynomial 47,[41, 22],⟨areaIndex (2,3,5),true,(704711/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 46, 16],⟨areaIndex (0,1,3),true,(389883/1000000)⟩⟩, .regular ⟨.polynomial 49,[9, 5, 327],⟨areaIndex (0,1,8),true,(321439/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(321439/1000000)⟩, ⟨areaIndex (0,1,3),true,(389883/1000000)⟩, ⟨areaIndex (2,3,5),true,(704711/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(726051/1000000)⟩, ⟨areaIndex (1,3,5),true,(704211/1000000)⟩, ⟨areaIndex (1,3,4),true,(704211/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(5161/50000)⟩, ⟨areaIndex (2,8,9),true,(19259/125000)⟩, ⟨areaIndex (1,8,9),true,(124527/500000)⟩,
   ⟨areaIndex (1,3,8),true,(43419/250000)⟩, ⟨areaIndex (0,1,7),true,(125219/1000000)⟩, ⟨areaIndex (3,4,7),false,(511147/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 52,[351, 341, 27],⟨areaIndex (0,2,9),true,(66419/200000)⟩⟩, .regular ⟨.polynomial 53,[348, 21, 314],⟨areaIndex (0,3,5),true,(376513/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[295, 10, 309],⟨areaIndex (1,4,8),false,(552251/1000000)⟩⟩, .regular ⟨.polynomial 54,[16, 331, 27],⟨areaIndex (1,5,8),true,(5686/15625)⟩⟩,
   .regular ⟨.polynomial 69,[17, 61, 47],⟨areaIndex (1,5,9),true,(225663/500000)⟩⟩, .regular ⟨.polynomial 55,[328, 326, 28],⟨areaIndex (2,4,5),true,(69463/200000)⟩⟩,
   .regular ⟨.polynomial 6,[345, 62, 343, 11, 299],⟨areaIndex (1,2,3),true,(109097/1000000)⟩⟩, .regular ⟨.polynomial 60,[12, 335, 16, 339, 4],⟨areaIndex (1,3,7),true,(147837/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[340, 16, 11, 336, 5],⟨areaIndex (1,7,9),true,(164209/1000000)⟩⟩, .regular ⟨.polynomial 61,[2, 324, 14, 334, 37],⟨areaIndex (1,3,9),true,(115687/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[15, 35, 2, 26, 21],⟨areaIndex (1,3,8),true,(174331/1000000)⟩⟩, .regular ⟨.polynomial 63,[13, 36, 26, 324, 23],⟨areaIndex (2,3,8),true,(146133/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(146133/1000000)⟩, ⟨areaIndex (1,3,8),true,(174331/1000000)⟩, ⟨areaIndex (1,3,9),true,(115687/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(164209/1000000)⟩, ⟨areaIndex (1,3,7),true,(147837/1000000)⟩, ⟨areaIndex (1,2,3),true,(109097/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(69463/200000)⟩, ⟨areaIndex (1,5,9),true,(225663/500000)⟩, ⟨areaIndex (1,5,8),true,(5686/15625)⟩,
   ⟨areaIndex (1,4,8),false,(552251/1000000)⟩, ⟨areaIndex (0,3,5),true,(376513/1000000)⟩, ⟨areaIndex (0,2,9),true,(66419/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 12,[44, 46, 357, 15, 308],⟨areaIndex (1,4,5),true,(128203/1000000)⟩⟩, .regular ⟨.polynomial 13,[18, 320, 53, 328, 306],⟨areaIndex (3,4,8),true,(105753/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 40, 18, 335, 259],⟨areaIndex (1,5,7),true,(115731/1000000)⟩⟩, .regular ⟨.polynomial 15,[55, 320, 11, 322, 54],⟨areaIndex (4,5,8),true,(32199/250000)⟩⟩,
   .regular ⟨.polynomial 64,[3, 357, 50, 26, 19, 37, 308],⟨areaIndex (0,4,7),true,(144919/1000000)⟩⟩, .regular ⟨.polynomial 18,[19, 358, 329, 368, 342, 38, 307],⟨areaIndex (0,3,7),true,(59581/500000)⟩⟩,
   .regular ⟨.polynomial 70,[330, 18, 13, 365, 8, 38, 312],⟨areaIndex (0,8,9),true,(7761/50000)⟩⟩, .regular ⟨.polynomial 20,[351, 0, 347, 61, 59, 360, 319],⟨areaIndex (4,7,8),true,(129797/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[60, 34, 327, 12, 23, 45, 31],⟨areaIndex (1,8,9),true,(9979/40000)⟩⟩, .regular ⟨.polynomial 25,[22, 5, 19, 61, 377, 7, 315],⟨areaIndex (0,4,8),true,(89781/500000)⟩⟩,
   .regular ⟨.polynomial 71,[15, 46, 24, 350, 53, 47, 316],⟨areaIndex (2,7,8),true,(9471/100000)⟩⟩, .regular ⟨.polynomial 27,[27, 364, 21, 14, 379, 37, 326],⟨areaIndex (5,7,9),true,(88311/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(88311/500000)⟩, ⟨areaIndex (2,7,8),true,(9471/100000)⟩, ⟨areaIndex (0,4,8),true,(89781/500000)⟩,
   ⟨areaIndex (1,8,9),true,(9979/40000)⟩, ⟨areaIndex (4,7,8),true,(129797/1000000)⟩, ⟨areaIndex (0,8,9),true,(7761/50000)⟩,
   ⟨areaIndex (0,3,7),true,(59581/500000)⟩, ⟨areaIndex (0,4,7),true,(144919/1000000)⟩, ⟨areaIndex (4,5,8),true,(32199/250000)⟩,
   ⟨areaIndex (1,5,7),true,(115731/1000000)⟩, ⟨areaIndex (3,4,8),true,(105753/1000000)⟩, ⟨areaIndex (1,4,5),true,(128203/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 66,[2, 5, 331],⟨areaIndex (0,4,9),true,(213891/500000)⟩⟩, .regular ⟨.polynomial 31,[319, 14, 338],⟨areaIndex (1,5,8),false,(18071/25000)⟩⟩,
   .regular ⟨.polynomial 32,[358, 354, 6],⟨areaIndex (1,4,8),true,(315797/1000000)⟩⟩, .regular ⟨.polynomial 33,[320, 6, 334],⟨areaIndex (1,4,8),false,(55183/100000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 321, 335],⟨areaIndex (1,8,9),false,(121377/250000)⟩⟩, .regular ⟨.polynomial 34,[14, 357, 53],⟨areaIndex (1,5,8),true,(364019/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[18, 352, 16],⟨areaIndex (2,3,4),true,(172443/500000)⟩⟩, .regular ⟨.polynomial 36,[352, 58, 7],⟨areaIndex (2,5,9),true,(415717/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[18, 57, 12],⟨areaIndex (3,4,7),true,(339911/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 340, 338],⟨areaIndex (4,5,9),true,(78699/250000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 341, 56],⟨areaIndex (4,7,9),true,(174499/500000)⟩⟩, .support 68 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 7] ⟨areaIndex (0,1,4),true,(148047/1000000)⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(148047/1000000)⟩, ⟨areaIndex (4,7,9),true,(174499/500000)⟩, ⟨areaIndex (4,5,9),true,(78699/250000)⟩,
   ⟨areaIndex (3,4,7),true,(339911/1000000)⟩, ⟨areaIndex (2,5,9),true,(415717/1000000)⟩, ⟨areaIndex (2,3,4),true,(172443/500000)⟩,
   ⟨areaIndex (1,5,8),true,(364019/1000000)⟩, ⟨areaIndex (1,8,9),false,(121377/250000)⟩, ⟨areaIndex (1,4,8),false,(55183/100000)⟩,
   ⟨areaIndex (1,4,8),true,(315797/1000000)⟩, ⟨areaIndex (1,5,8),false,(18071/25000)⟩, ⟨areaIndex (0,4,9),true,(213891/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 40,[29],⟨areaIndex (1,2,5),true,(109097/1000000)⟩⟩, .regular ⟨.polynomial 41,[39],⟨areaIndex (3,4,5),false,(295289/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7],⟨areaIndex (2,4,5),false,(327557/500000)⟩⟩, .regular ⟨.polynomial 42,[33],⟨areaIndex (2,3,4),false,(130537/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[57, 368, 46, 50, 39, 377, 47],⟨areaIndex (2,7,9),true,(147277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[341, 32, 382, 51, 39, 45, 353],⟨areaIndex (3,5,7),true,(73269/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[342, 33, 383, 52, 389, 31, 351],⟨areaIndex (3,7,8),true,(104891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[343, 34, 384, 53, 63, 13, 348],⟨areaIndex (5,7,8),true,(789/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[343, 3, 385, 395, 389, 38, 10],⟨areaIndex (4,5,7),true,(81003/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[343, 31, 23, 392, 386, 59, 10],⟨areaIndex (7,8,9),true,(127077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[341, 13, 378, 38, 402, 44, 391],⟨areaIndex (0,5,7),true,(61241/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[342, 33, 20, 36, 403, 45, 392],⟨areaIndex (0,5,8),true,(96557/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(96557/500000)⟩, ⟨areaIndex (0,5,7),true,(61241/500000)⟩, ⟨areaIndex (7,8,9),true,(127077/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(81003/500000)⟩, ⟨areaIndex (5,7,8),true,(789/5000)⟩, ⟨areaIndex (3,7,8),true,(104891/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(73269/200000)⟩, ⟨areaIndex (2,7,9),true,(147277/1000000)⟩, ⟨areaIndex (2,3,4),false,(130537/200000)⟩,
   ⟨areaIndex (2,4,5),false,(327557/500000)⟩, ⟨areaIndex (3,4,5),false,(295289/1000000)⟩, ⟨areaIndex (1,2,5),true,(109097/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[342, 361, 18, 37, 11, 293],⟨areaIndex (2,5,8),false,(651877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[21, 29, 377, 381, 54, 38],⟨areaIndex (1,3,7),true,(7403/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[22, 30, 378, 382, 53, 29],⟨areaIndex (1,7,9),true,(32881/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[344, 358, 30, 24, 353, 351],⟨areaIndex (0,1,8),false,(275061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[345, 359, 31, 25, 57, 367],⟨areaIndex (3,4,8),true,(13259/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[27, 9, 381, 38, 46, 55, 41],⟨areaIndex (2,3,7),true,(191657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[28, 10, 382, 39, 44, 366, 363],⟨areaIndex (3,7,9),true,(121883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[300, 13, 376, 1, 18, 59],⟨areaIndex (1,5,7),true,(7267/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[301, 14, 377, 2, 301],⟨areaIndex (3,5,7),false,(622343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[18, 12, 378, 380, 17, 19],⟨areaIndex (3,4,7),false,(254647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 14, 35, 379, 417, 414, 58],⟨areaIndex (0,1,7),true,(12559/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 39, 16, 6, 64, 9],⟨areaIndex (1,3,8),true,(175871/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(175871/1000000)⟩, ⟨areaIndex (0,1,7),true,(12559/100000)⟩, ⟨areaIndex (3,4,7),false,(254647/500000)⟩,
   ⟨areaIndex (3,5,7),false,(622343/1000000)⟩, ⟨areaIndex (1,5,7),true,(7267/62500)⟩, ⟨areaIndex (3,7,9),true,(121883/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(191657/1000000)⟩, ⟨areaIndex (3,4,8),true,(13259/125000)⟩, ⟨areaIndex (0,1,8),false,(275061/500000)⟩,
   ⟨areaIndex (1,7,9),true,(32881/200000)⟩, ⟨areaIndex (1,3,7),true,(7403/50000)⟩, ⟨areaIndex (2,5,8),false,(651877/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 40, 17, 7, 50, 63, 9],⟨areaIndex (1,8,9),true,(12577/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 17, 18, 374, 386, 29, 20],⟨areaIndex (2,8,9),true,(77751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[350, 367, 369, 46, 45, 15, 403],⟨areaIndex (0,7,8),true,(2071/20000)⟩⟩, .regular ⟨.polynomial 44,[391, 20],⟨areaIndex (1,3,4),true,(704741/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[392, 21],⟨areaIndex (1,3,5),true,(704741/1000000)⟩⟩, .regular ⟨.polynomial 46,[393, 19],⟨areaIndex (1,4,9),true,(726927/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[43, 23],⟨areaIndex (2,3,5),true,(706451/1000000)⟩⟩, .regular ⟨.polynomial 48,[8, 49, 17],⟨areaIndex (0,1,3),true,(98203/250000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 5, 396],⟨areaIndex (0,1,8),true,(16107/50000)⟩⟩, .regular ⟨.polynomial 52,[420, 410, 28],⟨areaIndex (0,2,9),true,(333277/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[417, 22, 383],⟨areaIndex (0,3,5),true,(189557/500000)⟩⟩, .regular ⟨.polynomial 2,[364, 10, 378],⟨areaIndex (1,4,8),false,(109953/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(109953/200000)⟩, ⟨areaIndex (0,3,5),true,(189557/500000)⟩, ⟨areaIndex (0,2,9),true,(333277/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(16107/50000)⟩, ⟨areaIndex (0,1,3),true,(98203/250000)⟩, ⟨areaIndex (2,3,5),true,(706451/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(726927/1000000)⟩, ⟨areaIndex (1,3,5),true,(704741/1000000)⟩, ⟨areaIndex (1,3,4),true,(704741/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(2071/20000)⟩, ⟨areaIndex (2,8,9),true,(77751/500000)⟩, ⟨areaIndex (1,8,9),true,(12577/50000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 54,[16, 400, 28],⟨areaIndex (1,5,8),true,(11471/31250)⟩⟩, .regular ⟨.polynomial 69,[17, 22, 49],⟨areaIndex (1,5,9),true,(457299/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[397, 395, 29],⟨areaIndex (2,4,5),true,(174003/500000)⟩⟩, .regular ⟨.polynomial 6,[414, 65, 412, 11, 368],⟨areaIndex (1,2,3),true,(54689/500000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 404, 16, 408, 4],⟨areaIndex (1,3,7),true,(148967/1000000)⟩⟩, .regular ⟨.polynomial 8,[409, 16, 11, 405, 5],⟨areaIndex (1,7,9),true,(2069/12500)⟩⟩,
   .regular ⟨.polynomial 61,[2, 393, 14, 403, 38],⟨areaIndex (1,3,9),true,(58001/500000)⟩⟩, .regular ⟨.polynomial 62,[15, 36, 2, 26, 21],⟨areaIndex (1,3,8),true,(176169/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[13, 37, 26, 393, 23],⟨areaIndex (2,3,8),true,(147707/1000000)⟩⟩, .regular ⟨.polynomial 12,[45, 47, 426, 15, 377],⟨areaIndex (1,4,5),true,(64881/500000)⟩⟩,
   .regular ⟨.polynomial 13,[18, 389, 55, 397, 375],⟨areaIndex (3,4,8),true,(106127/1000000)⟩⟩, .regular ⟨.polynomial 14,[46, 41, 18, 404, 328],⟨areaIndex (1,5,7),true,(58163/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(58163/500000)⟩, ⟨areaIndex (3,4,8),true,(106127/1000000)⟩, ⟨areaIndex (1,4,5),true,(64881/500000)⟩,
   ⟨areaIndex (2,3,8),true,(147707/1000000)⟩, ⟨areaIndex (1,3,8),true,(176169/1000000)⟩, ⟨areaIndex (1,3,9),true,(58001/500000)⟩,
   ⟨areaIndex (1,7,9),true,(2069/12500)⟩, ⟨areaIndex (1,3,7),true,(148967/1000000)⟩, ⟨areaIndex (1,2,3),true,(54689/500000)⟩,
   ⟨areaIndex (2,4,5),true,(174003/500000)⟩, ⟨areaIndex (1,5,9),true,(457299/1000000)⟩, ⟨areaIndex (1,5,8),true,(11471/31250)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 15,[57, 389, 11, 391, 55],⟨areaIndex (4,5,8),true,(32701/250000)⟩⟩, .regular ⟨.polynomial 64,[3, 426, 51, 26, 19, 38, 377],⟨areaIndex (0,4,7),true,(146141/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[19, 427, 398, 437, 411, 39, 376],⟨areaIndex (0,3,7),true,(119401/1000000)⟩⟩, .regular ⟨.polynomial 70,[399, 18, 13, 434, 8, 39, 381],⟨areaIndex (0,8,9),true,(19543/125000)⟩⟩,
   .regular ⟨.polynomial 20,[420, 0, 416, 63, 61, 429, 388],⟨areaIndex (4,7,8),true,(131579/1000000)⟩⟩, .regular ⟨.polynomial 65,[62, 34, 396, 12, 23, 46, 31],⟨areaIndex (1,8,9),true,(252491/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 5, 19, 63, 446, 7, 384],⟨areaIndex (0,4,8),true,(18277/100000)⟩⟩, .regular ⟨.polynomial 71,[15, 47, 24, 419, 54, 48, 385],⟨areaIndex (2,7,8),true,(4767/50000)⟩⟩,
   .regular ⟨.polynomial 27,[27, 433, 21, 14, 448, 37, 395],⟨areaIndex (5,7,9),true,(177907/1000000)⟩⟩, .regular ⟨.polynomial 66,[2, 5, 400],⟨areaIndex (0,4,9),true,(216057/500000)⟩⟩,
   .regular ⟨.polynomial 31,[388, 14, 407],⟨areaIndex (1,5,8),false,(360501/500000)⟩⟩, .regular ⟨.polynomial 32,[427, 423, 6],⟨areaIndex (1,4,8),true,(317579/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(317579/1000000)⟩, ⟨areaIndex (1,5,8),false,(360501/500000)⟩, ⟨areaIndex (0,4,9),true,(216057/500000)⟩,
   ⟨areaIndex (5,7,9),true,(177907/1000000)⟩, ⟨areaIndex (2,7,8),true,(4767/50000)⟩, ⟨areaIndex (0,4,8),true,(18277/100000)⟩,
   ⟨areaIndex (1,8,9),true,(252491/1000000)⟩, ⟨areaIndex (4,7,8),true,(131579/1000000)⟩, ⟨areaIndex (0,8,9),true,(19543/125000)⟩,
   ⟨areaIndex (0,3,7),true,(119401/1000000)⟩, ⟨areaIndex (0,4,7),true,(146141/1000000)⟩, ⟨areaIndex (4,5,8),true,(32701/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 33,[389, 6, 403],⟨areaIndex (1,4,8),false,(274407/500000)⟩⟩, .regular ⟨.polynomial 33,[1, 390, 404],⟨areaIndex (1,8,9),false,(241863/500000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 426, 54],⟨areaIndex (1,5,8),true,(183563/500000)⟩⟩, .regular ⟨.polynomial 67,[18, 421, 16],⟨areaIndex (2,3,4),true,(173417/500000)⟩⟩,
   .regular ⟨.polynomial 36,[421, 59, 7],⟨areaIndex (2,5,9),true,(52273/125000)⟩⟩, .regular ⟨.polynomial 37,[18, 58, 12],⟨areaIndex (3,4,7),true,(342597/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 409, 407],⟨areaIndex (4,5,9),true,(79201/250000)⟩⟩, .regular ⟨.polynomial 39,[14, 410, 57],⟨areaIndex (4,7,9),true,(43957/125000)⟩⟩,
   .support 68 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 7] ⟨areaIndex (0,1,4),true,(149319/1000000)⟩, .regular ⟨.polynomial 40,[29],⟨areaIndex (1,2,5),true,(54689/500000)⟩⟩,
   .regular ⟨.polynomial 41,[39],⟨areaIndex (3,4,5),false,(293549/1000000)⟩⟩, .regular ⟨.polynomial 42,[7],⟨areaIndex (2,4,5),false,(326583/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(326583/500000)⟩, ⟨areaIndex (3,4,5),false,(293549/1000000)⟩, ⟨areaIndex (1,2,5),true,(54689/500000)⟩,
   ⟨areaIndex (0,1,4),true,(149319/1000000)⟩, ⟨areaIndex (4,7,9),true,(43957/125000)⟩, ⟨areaIndex (4,5,9),true,(79201/250000)⟩,
   ⟨areaIndex (3,4,7),true,(342597/1000000)⟩, ⟨areaIndex (2,5,9),true,(52273/125000)⟩, ⟨areaIndex (2,3,4),true,(173417/500000)⟩,
   ⟨areaIndex (1,5,8),true,(183563/500000)⟩, ⟨areaIndex (1,8,9),false,(241863/500000)⟩, ⟨areaIndex (1,4,8),false,(274407/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 42,[33],⟨areaIndex (2,3,4),false,(325997/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[57, 437, 46, 50, 39, 446, 47],⟨areaIndex (2,7,9),true,(9243/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[410, 32, 451, 51, 39, 45, 422],⟨areaIndex (3,5,7),true,(3673/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[411, 33, 452, 52, 458, 31, 420],⟨areaIndex (3,7,8),true,(2629/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[412, 34, 453, 53, 64, 13, 417],⟨areaIndex (5,7,8),true,(39783/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[412, 3, 454, 464, 458, 38, 10],⟨areaIndex (4,5,7),true,(162397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[412, 31, 23, 461, 455, 59, 10],⟨areaIndex (7,8,9),true,(127557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[410, 13, 447, 38, 471, 44, 460],⟨areaIndex (0,5,7),true,(122753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[411, 33, 20, 36, 472, 45, 461],⟨areaIndex (0,5,8),true,(97301/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[411, 430, 18, 37, 11, 362],⟨areaIndex (2,5,8),false,(650167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[21, 29, 446, 450, 54, 38],⟨areaIndex (1,3,7),true,(5971/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[22, 30, 447, 451, 53, 29],⟨areaIndex (1,7,9),true,(10373/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(10373/62500)⟩, ⟨areaIndex (1,3,7),true,(5971/40000)⟩, ⟨areaIndex (2,5,8),false,(650167/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(97301/500000)⟩, ⟨areaIndex (0,5,7),true,(122753/1000000)⟩, ⟨areaIndex (7,8,9),true,(127557/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(162397/1000000)⟩, ⟨areaIndex (5,7,8),true,(39783/250000)⟩, ⟨areaIndex (3,7,8),true,(2629/25000)⟩,
   ⟨areaIndex (3,5,7),true,(3673/10000)⟩, ⟨areaIndex (2,7,9),true,(9243/62500)⟩, ⟨areaIndex (2,3,4),false,(325997/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[413, 427, 30, 24, 422, 420],⟨areaIndex (0,1,8),false,(274941/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[414, 428, 31, 25, 57, 436],⟨areaIndex (3,4,8),true,(13289/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[27, 9, 450, 38, 46, 55, 41],⟨areaIndex (2,3,7),true,(3009/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[28, 10, 451, 39, 44, 435, 432],⟨areaIndex (3,7,9),true,(30517/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[369, 13, 445, 1, 18, 59],⟨areaIndex (1,5,7),true,(23311/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[370, 14, 446, 2, 370],⟨areaIndex (3,5,7),false,(38839/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[18, 12, 447, 449, 17, 19],⟨areaIndex (3,4,7),false,(813/1600)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 14, 35, 448, 486, 483, 58],⟨areaIndex (0,1,7),true,(7861/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 39, 16, 6, 64, 9],⟨areaIndex (1,3,8),true,(88541/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 40, 17, 7, 50, 63, 9],⟨areaIndex (1,8,9),true,(252891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 17, 18, 443, 455, 29, 20],⟨areaIndex (2,8,9),true,(156243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[419, 436, 438, 46, 45, 15, 472],⟨areaIndex (0,7,8),true,(1621/15625)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(1621/15625)⟩, ⟨areaIndex (2,8,9),true,(156243/1000000)⟩, ⟨areaIndex (1,8,9),true,(252891/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(88541/500000)⟩, ⟨areaIndex (0,1,7),true,(7861/62500)⟩, ⟨areaIndex (3,4,7),false,(813/1600)⟩,
   ⟨areaIndex (3,5,7),false,(38839/62500)⟩, ⟨areaIndex (1,5,7),true,(23311/200000)⟩, ⟨areaIndex (3,7,9),true,(30517/250000)⟩,
   ⟨areaIndex (2,3,7),true,(3009/15625)⟩, ⟨areaIndex (3,4,8),true,(13289/125000)⟩, ⟨areaIndex (0,1,8),false,(274941/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 44,[460, 20],⟨areaIndex (1,3,4),true,(70501/100000)⟩⟩, .regular ⟨.polynomial 45,[461, 21],⟨areaIndex (1,3,5),true,(70501/100000)⟩⟩,
   .regular ⟨.polynomial 46,[462, 19],⟨areaIndex (1,4,9),true,(727407/1000000)⟩⟩, .regular ⟨.polynomial 47,[43, 23],⟨areaIndex (2,3,5),true,(14147/20000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 49, 17],⟨areaIndex (0,1,3),true,(98613/250000)⟩⟩, .regular ⟨.polynomial 49,[9, 5, 465],⟨areaIndex (0,1,8),true,(8063/25000)⟩⟩,
   .regular ⟨.polynomial 52,[489, 479, 28],⟨areaIndex (0,2,9),true,(5217/15625)⟩⟩, .regular ⟨.polynomial 53,[486, 22, 452],⟨areaIndex (0,3,5),true,(190301/500000)⟩⟩,
   .regular ⟨.polynomial 2,[433, 10, 447],⟨areaIndex (1,4,8),false,(274207/500000)⟩⟩, .regular ⟨.polynomial 54,[16, 469, 28],⟨areaIndex (1,5,8),true,(368687/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[17, 22, 49],⟨areaIndex (1,5,9),true,(46043/100000)⟩⟩, .regular ⟨.polynomial 55,[466, 464, 29],⟨areaIndex (2,4,5),true,(348397/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(348397/1000000)⟩, ⟨areaIndex (1,5,9),true,(46043/100000)⟩, ⟨areaIndex (1,5,8),true,(368687/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(274207/500000)⟩, ⟨areaIndex (0,3,5),true,(190301/500000)⟩, ⟨areaIndex (0,2,9),true,(5217/15625)⟩,
   ⟨areaIndex (0,1,8),true,(8063/25000)⟩, ⟨areaIndex (0,1,3),true,(98613/250000)⟩, ⟨areaIndex (2,3,5),true,(14147/20000)⟩,
   ⟨areaIndex (1,4,9),true,(727407/1000000)⟩, ⟨areaIndex (1,3,5),true,(70501/100000)⟩, ⟨areaIndex (1,3,4),true,(70501/100000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 6,[483, 65, 481, 11, 437],⟨areaIndex (1,2,3),true,(1711/15625)⟩⟩, .regular ⟨.polynomial 60,[12, 473, 16, 477, 4],⟨areaIndex (1,3,7),true,(29917/200000)⟩⟩,
   .regular ⟨.polynomial 8,[478, 16, 11, 474, 5],⟨areaIndex (1,7,9),true,(83119/500000)⟩⟩, .regular ⟨.polynomial 61,[2, 462, 14, 472, 38],⟨areaIndex (1,3,9),true,(116181/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[15, 36, 2, 26, 21],⟨areaIndex (1,3,8),true,(177203/1000000)⟩⟩, .regular ⟨.polynomial 63,[13, 37, 26, 462, 23],⟨areaIndex (2,3,8),true,(3713/25000)⟩⟩,
   .regular ⟨.polynomial 12,[45, 47, 495, 15, 446],⟨areaIndex (1,4,5),true,(8163/62500)⟩⟩, .regular ⟨.polynomial 13,[18, 458, 55, 466, 444],⟨areaIndex (3,4,8),true,(5317/50000)⟩⟩,
   .regular ⟨.polynomial 14,[46, 41, 18, 473, 397],⟨areaIndex (1,5,7),true,(58291/500000)⟩⟩, .regular ⟨.polynomial 15,[57, 458, 11, 460, 55],⟨areaIndex (4,5,8),true,(131939/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[3, 495, 51, 26, 19, 38, 446],⟨areaIndex (0,4,7),true,(36703/250000)⟩⟩, .regular ⟨.polynomial 18,[19, 496, 467, 506, 480, 39, 445],⟨areaIndex (0,3,7),true,(119527/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(119527/1000000)⟩, ⟨areaIndex (0,4,7),true,(36703/250000)⟩, ⟨areaIndex (4,5,8),true,(131939/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(58291/500000)⟩, ⟨areaIndex (3,4,8),true,(5317/50000)⟩, ⟨areaIndex (1,4,5),true,(8163/62500)⟩,
   ⟨areaIndex (2,3,8),true,(3713/25000)⟩, ⟨areaIndex (1,3,8),true,(177203/1000000)⟩, ⟨areaIndex (1,3,9),true,(116181/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(83119/500000)⟩, ⟨areaIndex (1,3,7),true,(29917/200000)⟩, ⟨areaIndex (1,2,3),true,(1711/15625)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 70,[468, 18, 13, 503, 8, 39, 450],⟨areaIndex (0,8,9),true,(78477/500000)⟩⟩, .regular ⟨.polynomial 20,[489, 0, 485, 63, 61, 498, 457],⟨areaIndex (4,7,8),true,(66281/500000)⟩⟩,
   .regular ⟨.polynomial 65,[62, 34, 465, 12, 23, 46, 31],⟨areaIndex (1,8,9),true,(63553/250000)⟩⟩, .regular ⟨.polynomial 25,[22, 5, 19, 63, 515, 7, 453],⟨areaIndex (0,4,8),true,(184619/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[15, 47, 24, 488, 54, 48, 454],⟨areaIndex (2,7,8),true,(95651/1000000)⟩⟩, .regular ⟨.polynomial 27,[27, 502, 21, 14, 517, 37, 464],⟨areaIndex (5,7,9),true,(178623/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[2, 5, 469],⟨areaIndex (0,4,9),true,(434573/1000000)⟩⟩, .regular ⟨.polynomial 31,[457, 14, 476],⟨areaIndex (1,5,8),false,(22499/31250)⟩⟩,
   .regular ⟨.polynomial 32,[496, 492, 6],⟨areaIndex (1,4,8),true,(159281/500000)⟩⟩, .regular ⟨.polynomial 33,[458, 6, 472],⟨areaIndex (1,4,8),false,(547093/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 459, 473],⟨areaIndex (1,8,9),false,(482743/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 495, 54],⟨areaIndex (1,5,8),true,(184357/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(184357/500000)⟩, ⟨areaIndex (1,8,9),false,(482743/1000000)⟩, ⟨areaIndex (1,4,8),false,(547093/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(159281/500000)⟩, ⟨areaIndex (1,5,8),false,(22499/31250)⟩, ⟨areaIndex (0,4,9),true,(434573/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(178623/1000000)⟩, ⟨areaIndex (2,7,8),true,(95651/1000000)⟩, ⟨areaIndex (0,4,8),true,(184619/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(63553/250000)⟩, ⟨areaIndex (4,7,8),true,(66281/500000)⟩, ⟨areaIndex (0,8,9),true,(78477/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 67,[18, 490, 16],⟨areaIndex (2,3,4),true,(17393/50000)⟩⟩, .regular ⟨.polynomial 36,[490, 59, 7],⟨areaIndex (2,5,9),true,(419511/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[18, 58, 12],⟨areaIndex (3,4,7),true,(172031/500000)⟩⟩, .regular ⟨.polynomial 38,[17, 478, 476],⟨areaIndex (4,5,9),true,(317939/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 479, 57],⟨areaIndex (4,7,9),true,(353119/1000000)⟩⟩, .support 68 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 7] ⟨areaIndex (0,1,4),true,(75019/500000)⟩,
   .regular ⟨.polynomial 40,[29],⟨areaIndex (1,2,5),true,(1711/15625)⟩⟩, .regular ⟨.polynomial 41,[39],⟨areaIndex (3,4,5),false,(5853/20000)⟩⟩,
   .regular ⟨.polynomial 42,[7],⟨areaIndex (2,4,5),false,(32607/50000)⟩⟩, .regular ⟨.polynomial 42,[33],⟨areaIndex (2,3,4),false,(651603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[57, 506, 46, 50, 39, 515, 47],⟨areaIndex (2,7,9),true,(74103/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[479, 32, 520, 51, 39, 45, 491],⟨areaIndex (3,5,7),true,(367841/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(367841/1000000)⟩, ⟨areaIndex (2,7,9),true,(74103/500000)⟩, ⟨areaIndex (2,3,4),false,(651603/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(32607/50000)⟩, ⟨areaIndex (3,4,5),false,(5853/20000)⟩, ⟨areaIndex (1,2,5),true,(1711/15625)⟩,
   ⟨areaIndex (0,1,4),true,(75019/500000)⟩, ⟨areaIndex (4,7,9),true,(353119/1000000)⟩, ⟨areaIndex (4,5,9),true,(317939/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(172031/500000)⟩, ⟨areaIndex (2,5,9),true,(419511/1000000)⟩, ⟨areaIndex (2,3,4),true,(17393/50000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[480, 33, 521, 52, 527, 31, 489],⟨areaIndex (3,7,8),true,(105311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[481, 34, 522, 53, 64, 13, 486],⟨areaIndex (5,7,8),true,(79933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[481, 3, 523, 533, 527, 38, 10],⟨areaIndex (4,5,7),true,(162619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[481, 31, 23, 530, 524, 59, 10],⟨areaIndex (7,8,9),true,(127821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[479, 13, 516, 38, 540, 44, 529],⟨areaIndex (0,5,7),true,(30727/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[480, 33, 20, 36, 541, 45, 530],⟨areaIndex (0,5,8),true,(195447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[480, 499, 18, 37, 11, 431],⟨areaIndex (2,5,8),false,(649209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[21, 29, 515, 519, 54, 38],⟨areaIndex (1,3,7),true,(74983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[22, 30, 516, 520, 53, 29],⟨areaIndex (1,7,9),true,(10429/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[482, 496, 30, 24, 491, 489],⟨areaIndex (0,1,8),false,(274873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[483, 497, 31, 25, 57, 505],⟨areaIndex (3,4,8),true,(53221/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[27, 9, 519, 38, 46, 55, 41],⟨areaIndex (2,3,7),true,(96523/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(96523/500000)⟩, ⟨areaIndex (3,4,8),true,(53221/500000)⟩, ⟨areaIndex (0,1,8),false,(274873/500000)⟩,
   ⟨areaIndex (1,7,9),true,(10429/62500)⟩, ⟨areaIndex (1,3,7),true,(74983/500000)⟩, ⟨areaIndex (2,5,8),false,(649209/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(195447/1000000)⟩, ⟨areaIndex (0,5,7),true,(30727/250000)⟩, ⟨areaIndex (7,8,9),true,(127821/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(162619/1000000)⟩, ⟨areaIndex (5,7,8),true,(79933/500000)⟩, ⟨areaIndex (3,7,8),true,(105311/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[28, 10, 520, 39, 44, 504, 501],⟨areaIndex (3,7,9),true,(122173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[438, 13, 514, 1, 18, 59],⟨areaIndex (1,5,7),true,(58349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[439, 14, 515, 2, 439],⟨areaIndex (3,5,7),false,(310477/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[18, 12, 516, 518, 17, 19],⟨areaIndex (3,4,7),false,(507491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 14, 35, 517, 555, 552, 58],⟨areaIndex (0,1,7),true,(125879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 39, 16, 6, 64, 9],⟨areaIndex (1,3,8),true,(22219/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 16, 17, 511, 523, 28, 19],⟨areaIndex (2,8,9),true,(78321/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[487, 504, 506, 45, 44, 14, 540],⟨areaIndex (0,7,8),true,(103851/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[528, 19],⟨areaIndex (1,3,4),true,(705161/1000000)⟩⟩, .regular ⟨.polynomial 45,[529, 20],⟨areaIndex (1,3,5),true,(705161/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[530, 18],⟨areaIndex (1,4,9),true,(727671/1000000)⟩⟩, .regular ⟨.polynomial 47,[42, 22],⟨areaIndex (2,3,5),true,(176953/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(176953/250000)⟩, ⟨areaIndex (1,4,9),true,(727671/1000000)⟩, ⟨areaIndex (1,3,5),true,(705161/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(705161/1000000)⟩, ⟨areaIndex (0,7,8),true,(103851/1000000)⟩, ⟨areaIndex (2,8,9),true,(78321/500000)⟩,
   ⟨areaIndex (1,3,8),true,(22219/125000)⟩, ⟨areaIndex (0,1,7),true,(125879/1000000)⟩, ⟨areaIndex (3,4,7),false,(507491/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(310477/500000)⟩, ⟨areaIndex (1,5,7),true,(58349/500000)⟩, ⟨areaIndex (3,7,9),true,(122173/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 48,[7, 48, 16],⟨areaIndex (0,1,3),true,(98843/250000)⟩⟩, .regular ⟨.polynomial 49,[8, 5, 533],⟨areaIndex (0,1,8),true,(32273/100000)⟩⟩,
   .regular ⟨.polynomial 52,[557, 547, 27],⟨areaIndex (0,2,9),true,(167103/500000)⟩⟩, .regular ⟨.polynomial 53,[554, 21, 520],⟨areaIndex (0,3,5),true,(381447/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[14, 536, 26],⟨areaIndex (1,5,8),true,(92391/250000)⟩⟩, .regular ⟨.polynomial 69,[15, 20, 47],⟨areaIndex (1,5,9),true,(92437/200000)⟩⟩,
   .regular ⟨.polynomial 55,[533, 531, 27],⟨areaIndex (2,4,5),true,(348619/1000000)⟩⟩, .regular ⟨.polynomial 6,[550, 63, 548, 10, 504],⟨areaIndex (1,2,3),true,(13697/125000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 540, 14, 544, 46],⟨areaIndex (1,3,7),true,(30017/200000)⟩⟩, .regular ⟨.polynomial 8,[545, 54, 10, 541, 47],⟨areaIndex (1,7,9),true,(166909/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[2, 529, 13, 539, 36],⟨areaIndex (1,3,9),true,(116283/1000000)⟩⟩, .regular ⟨.polynomial 62,[14, 34, 2, 24, 19],⟨areaIndex (1,3,8),true,(177809/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(177809/1000000)⟩, ⟨areaIndex (1,3,9),true,(116283/1000000)⟩, ⟨areaIndex (1,7,9),true,(166909/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(30017/200000)⟩, ⟨areaIndex (1,2,3),true,(13697/125000)⟩, ⟨areaIndex (2,4,5),true,(348619/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(92437/200000)⟩, ⟨areaIndex (1,5,8),true,(92391/250000)⟩, ⟨areaIndex (0,3,5),true,(381447/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(167103/500000)⟩, ⟨areaIndex (0,1,8),true,(32273/100000)⟩, ⟨areaIndex (0,1,3),true,(98843/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 63,[12, 35, 24, 529, 21],⟨areaIndex (2,3,8),true,(74477/500000)⟩⟩, .regular ⟨.polynomial 12,[43, 45, 562, 14, 513],⟨areaIndex (1,4,5),true,(131089/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[17, 525, 53, 533, 511],⟨areaIndex (3,4,8),true,(53229/500000)⟩⟩, .regular ⟨.polynomial 14,[44, 39, 17, 540, 464],⟨areaIndex (1,5,7),true,(58357/500000)⟩⟩,
   .regular ⟨.polynomial 15,[55, 525, 11, 527, 53],⟨areaIndex (4,5,8),true,(66283/500000)⟩⟩, .regular ⟨.polynomial 64,[3, 562, 49, 24, 18, 36, 513],⟨areaIndex (0,4,7),true,(18399/125000)⟩⟩,
   .regular ⟨.polynomial 18,[18, 563, 534, 573, 547, 37, 512],⟨areaIndex (0,3,7),true,(59797/500000)⟩⟩, .regular ⟨.polynomial 70,[535, 17, 13, 570, 8, 37, 517],⟨areaIndex (0,8,9),true,(78649/500000)⟩⟩,
   .regular ⟨.polynomial 20,[556, 0, 552, 61, 59, 565, 524],⟨areaIndex (4,7,8),true,(26623/200000)⟩⟩, .regular ⟨.polynomial 65,[60, 32, 532, 12, 22, 44, 29],⟨areaIndex (1,8,9),true,(51039/200000)⟩⟩,
   .regular ⟨.polynomial 25,[21, 5, 18, 61, 582, 7, 520],⟨areaIndex (0,4,8),true,(46413/250000)⟩⟩, .regular ⟨.polynomial 71,[15, 45, 23, 555, 52, 46, 521],⟨areaIndex (2,7,8),true,(95817/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(95817/1000000)⟩, ⟨areaIndex (0,4,8),true,(46413/250000)⟩, ⟨areaIndex (1,8,9),true,(51039/200000)⟩,
   ⟨areaIndex (4,7,8),true,(26623/200000)⟩, ⟨areaIndex (0,8,9),true,(78649/500000)⟩, ⟨areaIndex (0,3,7),true,(59797/500000)⟩,
   ⟨areaIndex (0,4,7),true,(18399/125000)⟩, ⟨areaIndex (4,5,8),true,(66283/500000)⟩, ⟨areaIndex (1,5,7),true,(58357/500000)⟩,
   ⟨areaIndex (3,4,8),true,(53229/500000)⟩, ⟨areaIndex (1,4,5),true,(131089/1000000)⟩, ⟨areaIndex (2,3,8),true,(74477/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 27,[26, 569, 20, 14, 584, 35, 531],⟨areaIndex (5,7,9),true,(89579/500000)⟩⟩, .regular ⟨.polynomial 66,[2, 5, 536],⟨areaIndex (0,4,9),true,(8719/20000)⟩⟩,
   .regular ⟨.polynomial 31,[524, 14, 543],⟨areaIndex (1,5,8),false,(359681/500000)⟩⟩, .regular ⟨.polynomial 32,[563, 559, 6],⟨areaIndex (1,4,8),true,(63823/200000)⟩⟩,
   .regular ⟨.polynomial 33,[525, 6, 539],⟨areaIndex (1,4,8),false,(54611/100000)⟩⟩, .regular ⟨.polynomial 33,[1, 526, 540],⟨areaIndex (1,8,9),false,(48219/100000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 562, 52],⟨areaIndex (1,5,8),true,(18479/50000)⟩⟩, .regular ⟨.polynomial 67,[18, 557, 16],⟨areaIndex (2,3,4),true,(87103/250000)⟩⟩,
   .regular ⟨.polynomial 36,[557, 57, 7],⟨areaIndex (2,5,9),true,(105091/250000)⟩⟩, .regular ⟨.polynomial 37,[18, 56, 12],⟨areaIndex (3,4,7),true,(86221/250000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 545, 543],⟨areaIndex (4,5,9),true,(159283/500000)⟩⟩, .regular ⟨.polynomial 39,[14, 546, 55],⟨areaIndex (4,7,9),true,(22121/62500)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(22121/62500)⟩, ⟨areaIndex (4,5,9),true,(159283/500000)⟩, ⟨areaIndex (3,4,7),true,(86221/250000)⟩,
   ⟨areaIndex (2,5,9),true,(105091/250000)⟩, ⟨areaIndex (2,3,4),true,(87103/250000)⟩, ⟨areaIndex (1,5,8),true,(18479/50000)⟩,
   ⟨areaIndex (1,8,9),false,(48219/100000)⟩, ⟨areaIndex (1,4,8),false,(54611/100000)⟩, ⟨areaIndex (1,4,8),true,(63823/200000)⟩,
   ⟨areaIndex (1,5,8),false,(359681/500000)⟩, ⟨areaIndex (0,4,9),true,(8719/20000)⟩, ⟨areaIndex (5,7,9),true,(89579/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.support 68 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [34, 7] ⟨areaIndex (0,1,4),true,(75223/500000)⟩, .regular ⟨.polynomial 40,[29],⟨areaIndex (1,2,5),true,(13697/125000)⟩⟩,
   .regular ⟨.polynomial 41,[38],⟨areaIndex (3,4,5),false,(73047/250000)⟩⟩, .regular ⟨.polynomial 42,[7],⟨areaIndex (2,4,5),false,(162897/250000)⟩⟩,
   .regular ⟨.polynomial 42,[33],⟨areaIndex (2,3,4),false,(651381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[55, 573, 45, 48, 38, 582, 46],⟨areaIndex (2,7,9),true,(148377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[546, 32, 587, 49, 38, 44, 558],⟨areaIndex (3,5,7),true,(5753/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[547, 33, 588, 50, 594, 31, 556],⟨areaIndex (3,7,8),true,(527/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[548, 34, 589, 51, 62, 13, 553],⟨areaIndex (5,7,8),true,(80161/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[548, 3, 590, 600, 594, 38, 10],⟨areaIndex (4,5,7),true,(81371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[548, 31, 23, 597, 591, 57, 10],⟨areaIndex (7,8,9),true,(3999/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[546, 13, 583, 38, 607, 43, 596],⟨areaIndex (0,5,7),true,(24599/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(24599/200000)⟩, ⟨areaIndex (7,8,9),true,(3999/31250)⟩, ⟨areaIndex (4,5,7),true,(81371/500000)⟩,
   ⟨areaIndex (5,7,8),true,(80161/500000)⟩, ⟨areaIndex (3,7,8),true,(527/5000)⟩, ⟨areaIndex (3,5,7),true,(5753/15625)⟩,
   ⟨areaIndex (2,7,9),true,(148377/1000000)⟩, ⟨areaIndex (2,3,4),false,(651381/1000000)⟩, ⟨areaIndex (2,4,5),false,(162897/250000)⟩,
   ⟨areaIndex (3,4,5),false,(73047/250000)⟩, ⟨areaIndex (1,2,5),true,(13697/125000)⟩, ⟨areaIndex (0,1,4),true,(75223/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[547, 33, 20, 36, 608, 44, 597],⟨areaIndex (0,5,8),true,(97963/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[547, 566, 18, 37, 11, 498],⟨areaIndex (2,5,8),false,(648647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[21, 29, 582, 586, 53, 38],⟨areaIndex (1,3,7),true,(30073/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[22, 30, 583, 587, 52, 29],⟨areaIndex (1,7,9),true,(167377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[549, 563, 30, 24, 558, 556],⟨areaIndex (0,1,8),false,(137417/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[550, 564, 31, 25, 56, 572],⟨areaIndex (3,4,8),true,(21303/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[27, 9, 586, 38, 46, 54, 41],⟨areaIndex (2,3,7),true,(38661/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[28, 10, 587, 39, 44, 571, 568],⟨areaIndex (3,7,9),true,(24447/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[505, 13, 581, 1, 18, 58],⟨areaIndex (1,5,7),true,(58393/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[506, 14, 582, 2, 506],⟨areaIndex (3,5,7),false,(124139/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[18, 12, 583, 585, 17, 19],⟨areaIndex (3,4,7),false,(63393/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 14, 35, 584, 622, 619, 57],⟨areaIndex (0,1,7),true,(125937/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(125937/1000000)⟩, ⟨areaIndex (3,4,7),false,(63393/125000)⟩, ⟨areaIndex (3,5,7),false,(124139/200000)⟩,
   ⟨areaIndex (1,5,7),true,(58393/500000)⟩, ⟨areaIndex (3,7,9),true,(24447/200000)⟩, ⟨areaIndex (2,3,7),true,(38661/200000)⟩,
   ⟨areaIndex (3,4,8),true,(21303/200000)⟩, ⟨areaIndex (0,1,8),false,(137417/250000)⟩, ⟨areaIndex (1,7,9),true,(167377/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(30073/200000)⟩, ⟨areaIndex (2,5,8),false,(648647/1000000)⟩, ⟨areaIndex (0,5,8),true,(97963/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 39, 16, 6, 63, 9],⟨areaIndex (1,3,8),true,(35627/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 16, 17, 578, 590, 28, 19],⟨areaIndex (2,8,9),true,(78443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[554, 571, 573, 45, 44, 14, 607],⟨areaIndex (0,7,8),true,(103911/1000000)⟩⟩, .regular ⟨.polynomial 44,[595, 19],⟨areaIndex (1,3,4),true,(2821/4000)⟩⟩,
   .regular ⟨.polynomial 45,[596, 20],⟨areaIndex (1,3,5),true,(2821/4000)⟩⟩, .regular ⟨.polynomial 46,[597, 18],⟨areaIndex (1,4,9),true,(363909/500000)⟩⟩,
   .regular ⟨.polynomial 47,[42, 22],⟨areaIndex (2,3,5),true,(708067/1000000)⟩⟩, .regular ⟨.polynomial 48,[7, 48, 16],⟨areaIndex (0,1,3),true,(49487/125000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 5, 600],⟨areaIndex (0,1,8),true,(10089/31250)⟩⟩, .regular ⟨.polynomial 52,[624, 614, 27],⟨areaIndex (0,2,9),true,(334377/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[621, 21, 587],⟨areaIndex (0,3,5),true,(190963/500000)⟩⟩, .regular ⟨.polynomial 54,[14, 603, 26],⟨areaIndex (1,5,8),true,(92527/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(92527/250000)⟩, ⟨areaIndex (0,3,5),true,(190963/500000)⟩, ⟨areaIndex (0,2,9),true,(334377/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(10089/31250)⟩, ⟨areaIndex (0,1,3),true,(49487/125000)⟩, ⟨areaIndex (2,3,5),true,(708067/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(363909/500000)⟩, ⟨areaIndex (1,3,5),true,(2821/4000)⟩, ⟨areaIndex (1,3,4),true,(2821/4000)⟩,
   ⟨areaIndex (0,7,8),true,(103911/1000000)⟩, ⟨areaIndex (2,8,9),true,(78443/500000)⟩, ⟨areaIndex (1,3,8),true,(35627/200000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 69,[15, 20, 47],⟨areaIndex (1,5,9),true,(463321/1000000)⟩⟩, .regular ⟨.polynomial 55,[600, 598, 27],⟨areaIndex (2,4,5),true,(174371/500000)⟩⟩,
   .regular ⟨.polynomial 6,[617, 63, 615, 10, 571],⟨areaIndex (1,2,3),true,(109617/1000000)⟩⟩, .regular ⟨.polynomial 60,[11, 607, 14, 611, 46],⟨areaIndex (1,3,7),true,(37609/250000)⟩⟩,
   .regular ⟨.polynomial 8,[612, 54, 10, 608, 47],⟨areaIndex (1,7,9),true,(83701/500000)⟩⟩, .regular ⟨.polynomial 61,[2, 596, 13, 606, 36],⟨areaIndex (1,3,9),true,(116341/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[14, 34, 2, 24, 19],⟨areaIndex (1,3,8),true,(22271/125000)⟩⟩, .regular ⟨.polynomial 63,[12, 35, 24, 596, 21],⟨areaIndex (2,3,8),true,(149199/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[43, 45, 629, 14, 580],⟨areaIndex (1,4,5),true,(131359/1000000)⟩⟩, .regular ⟨.polynomial 13,[17, 592, 53, 600, 578],⟨areaIndex (3,4,8),true,(4261/40000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 39, 17, 607, 531],⟨areaIndex (1,5,7),true,(23359/200000)⟩⟩, .regular ⟨.polynomial 15,[55, 592, 11, 594, 53],⟨areaIndex (4,5,8),true,(13293/100000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(13293/100000)⟩, ⟨areaIndex (1,5,7),true,(23359/200000)⟩, ⟨areaIndex (3,4,8),true,(4261/40000)⟩,
   ⟨areaIndex (1,4,5),true,(131359/1000000)⟩, ⟨areaIndex (2,3,8),true,(149199/1000000)⟩, ⟨areaIndex (1,3,8),true,(22271/125000)⟩,
   ⟨areaIndex (1,3,9),true,(116341/1000000)⟩, ⟨areaIndex (1,7,9),true,(83701/500000)⟩, ⟨areaIndex (1,3,7),true,(37609/250000)⟩,
   ⟨areaIndex (1,2,3),true,(109617/1000000)⟩, ⟨areaIndex (2,4,5),true,(174371/500000)⟩, ⟨areaIndex (1,5,9),true,(463321/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 64,[3, 629, 49, 24, 18, 36, 580],⟨areaIndex (0,4,7),true,(36851/250000)⟩⟩, .regular ⟨.polynomial 70,[601, 16, 12, 636, 7, 36, 583],⟨areaIndex (0,8,9),true,(31501/200000)⟩⟩,
   .regular ⟨.polynomial 20,[622, 0, 618, 60, 58, 631, 590],⟨areaIndex (4,7,8),true,(33357/250000)⟩⟩, .regular ⟨.polynomial 65,[59, 31, 598, 11, 21, 43, 28],⟨areaIndex (1,8,9),true,(63941/250000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 4, 17, 60, 648, 6, 586],⟨areaIndex (0,4,8),true,(93121/500000)⟩⟩, .regular ⟨.polynomial 71,[14, 44, 22, 621, 51, 45, 587],⟨areaIndex (2,7,8),true,(23979/250000)⟩⟩,
   .regular ⟨.polynomial 27,[25, 635, 19, 13, 650, 34, 597],⟨areaIndex (5,7,9),true,(89759/500000)⟩⟩, .regular ⟨.polynomial 66,[2, 5, 602],⟨areaIndex (0,4,9),true,(436747/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[590, 13, 609],⟨areaIndex (1,5,8),false,(719003/1000000)⟩⟩, .regular ⟨.polynomial 32,[629, 625, 6],⟨areaIndex (1,4,8),true,(79857/250000)⟩⟩,
   .regular ⟨.polynomial 33,[591, 6, 605],⟨areaIndex (1,4,8),false,(545541/1000000)⟩⟩, .regular ⟨.polynomial 34,[12, 627, 50],⟨areaIndex (1,5,8),true,(370117/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(370117/1000000)⟩, ⟨areaIndex (1,4,8),false,(545541/1000000)⟩, ⟨areaIndex (1,4,8),true,(79857/250000)⟩,
   ⟨areaIndex (1,5,8),false,(719003/1000000)⟩, ⟨areaIndex (0,4,9),true,(436747/1000000)⟩, ⟨areaIndex (5,7,9),true,(89759/500000)⟩,
   ⟨areaIndex (2,7,8),true,(23979/250000)⟩, ⟨areaIndex (0,4,8),true,(93121/500000)⟩, ⟨areaIndex (1,8,9),true,(63941/250000)⟩,
   ⟨areaIndex (4,7,8),true,(33357/250000)⟩, ⟨areaIndex (0,8,9),true,(31501/200000)⟩, ⟨areaIndex (0,4,7),true,(36851/250000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 67,[16, 622, 14],⟨areaIndex (2,3,4),true,(87181/250000)⟩⟩, .regular ⟨.polynomial 37,[15, 53, 10],⟨areaIndex (3,4,7),true,(345353/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 609, 607],⟨areaIndex (4,5,9),true,(31893/100000)⟩⟩, .regular ⟨.polynomial 39,[12, 610, 52],⟨areaIndex (4,7,9),true,(88599/250000)⟩⟩,
   .regular ⟨.polynomial 40,[25],⟨areaIndex (1,2,5),true,(109617/1000000)⟩⟩, .regular ⟨.polynomial 41,[34],⟨areaIndex (3,4,5),false,(291933/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[5],⟨areaIndex (2,4,5),false,(162819/250000)⟩⟩, .regular ⟨.polynomial 42,[29],⟨areaIndex (2,3,4),false,(325629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[51, 636, 41, 44, 34, 645, 42],⟨areaIndex (2,7,9),true,(37119/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[609, 28, 650, 45, 34, 40, 621],⟨areaIndex (3,5,7),true,(368411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[610, 29, 651, 46, 657, 27, 619],⟨areaIndex (3,7,8),true,(26363/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[611, 30, 652, 47, 58, 11, 616],⟨areaIndex (5,7,8),true,(80303/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(80303/500000)⟩, ⟨areaIndex (3,7,8),true,(26363/250000)⟩, ⟨areaIndex (3,5,7),true,(368411/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(37119/250000)⟩, ⟨areaIndex (2,3,4),false,(325629/500000)⟩, ⟨areaIndex (2,4,5),false,(162819/250000)⟩,
   ⟨areaIndex (3,4,5),false,(291933/1000000)⟩, ⟨areaIndex (1,2,5),true,(109617/1000000)⟩, ⟨areaIndex (4,7,9),true,(88599/250000)⟩,
   ⟨areaIndex (4,5,9),true,(31893/100000)⟩, ⟨areaIndex (3,4,7),true,(345353/1000000)⟩, ⟨areaIndex (2,3,4),true,(87181/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[611, 3, 653, 663, 657, 34, 9],⟨areaIndex (4,5,7),true,(40703/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[611, 27, 20, 660, 654, 53, 9],⟨areaIndex (7,8,9),true,(128053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[609, 12, 646, 34, 670, 39, 659],⟨areaIndex (0,5,7),true,(24609/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[610, 29, 17, 32, 671, 40, 660],⟨areaIndex (0,5,8),true,(98099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[610, 629, 16, 33, 11, 561],⟨areaIndex (2,5,8),false,(324157/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[18, 26, 645, 649, 49, 34],⟨areaIndex (1,3,7),true,(75299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[19, 27, 646, 650, 48, 26],⟨areaIndex (1,7,9),true,(83837/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[612, 626, 27, 21, 51, 634],⟨areaIndex (3,4,8),true,(106557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[23, 8, 648, 33, 41, 49, 36],⟨areaIndex (2,3,7),true,(193453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[566, 11, 642, 0, 16, 52],⟨areaIndex (1,5,7),true,(58419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[567, 12, 643, 1, 567],⟨areaIndex (3,5,7),false,(620547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 10, 644, 646, 15, 17],⟨areaIndex (3,4,7),false,(506951/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(506951/1000000)⟩, ⟨areaIndex (3,5,7),false,(620547/1000000)⟩, ⟨areaIndex (1,5,7),true,(58419/500000)⟩,
   ⟨areaIndex (2,3,7),true,(193453/1000000)⟩, ⟨areaIndex (3,4,8),true,(106557/1000000)⟩, ⟨areaIndex (1,7,9),true,(83837/500000)⟩,
   ⟨areaIndex (1,3,7),true,(75299/500000)⟩, ⟨areaIndex (2,5,8),false,(324157/500000)⟩, ⟨areaIndex (0,5,8),true,(98099/500000)⟩,
   ⟨areaIndex (0,5,7),true,(24609/200000)⟩, ⟨areaIndex (7,8,9),true,(128053/1000000)⟩, ⟨areaIndex (4,5,7),true,(40703/250000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 12, 30, 645, 683, 680, 51],⟨areaIndex (0,1,7),true,(125971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 34, 14, 5, 57, 7],⟨areaIndex (1,3,8),true,(35671/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[614, 631, 633, 38, 37, 11, 667],⟨areaIndex (0,7,8),true,(20789/200000)⟩⟩, .regular ⟨.polynomial 44,[655, 16],⟨areaIndex (1,3,4),true,(352651/500000)⟩⟩,
   .regular ⟨.polynomial 45,[656, 17],⟨areaIndex (1,3,5),true,(352651/500000)⟩⟩, .regular ⟨.polynomial 46,[657, 15],⟨areaIndex (1,4,9),true,(727903/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[36, 19],⟨areaIndex (2,3,5),true,(354109/500000)⟩⟩, .regular ⟨.polynomial 49,[6, 4, 659],⟨areaIndex (0,1,8),true,(80729/250000)⟩⟩,
   .regular ⟨.polynomial 53,[679, 16, 645],⟨areaIndex (0,3,5),true,(191099/500000)⟩⟩, .regular ⟨.polynomial 69,[11, 14, 38],⟨areaIndex (1,5,9),true,(46403/100000)⟩⟩,
   .regular ⟨.polynomial 6,[673, 52, 671, 6, 627],⟨areaIndex (1,2,3),true,(2741/25000)⟩⟩, .regular ⟨.polynomial 60,[7, 663, 9, 667, 36],⟨areaIndex (1,3,7),true,(150639/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(150639/1000000)⟩, ⟨areaIndex (1,2,3),true,(2741/25000)⟩, ⟨areaIndex (1,5,9),true,(46403/100000)⟩,
   ⟨areaIndex (0,3,5),true,(191099/500000)⟩, ⟨areaIndex (0,1,8),true,(80729/250000)⟩, ⟨areaIndex (2,3,5),true,(354109/500000)⟩,
   ⟨areaIndex (1,4,9),true,(727903/1000000)⟩, ⟨areaIndex (1,3,5),true,(352651/500000)⟩, ⟨areaIndex (1,3,4),true,(352651/500000)⟩,
   ⟨areaIndex (0,7,8),true,(20789/200000)⟩, ⟨areaIndex (1,3,8),true,(35671/200000)⟩, ⟨areaIndex (0,1,7),true,(125971/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 8,[668, 44, 6, 664, 37],⟨areaIndex (1,7,9),true,(20961/125000)⟩⟩, .regular ⟨.polynomial 61,[2, 652, 9, 662, 29],⟨areaIndex (1,3,9),true,(58187/500000)⟩⟩,
   .regular ⟨.polynomial 62,[10, 27, 2, 18, 14],⟨areaIndex (1,3,8),true,(89187/500000)⟩⟩, .regular ⟨.polynomial 63,[8, 28, 18, 652, 16],⟨areaIndex (2,3,8),true,(74671/500000)⟩⟩,
   .regular ⟨.polynomial 14,[35, 30, 11, 661, 585],⟨areaIndex (1,5,7),true,(116843/1000000)⟩⟩, .regular ⟨.polynomial 70,[653, 9, 7, 688, 3, 25, 635],⟨areaIndex (0,8,9),true,(15763/100000)⟩⟩,
   .regular ⟨.polynomial 20,[674, 0, 670, 46, 44, 683, 642],⟨areaIndex (4,7,8),true,(16701/125000)⟩⟩, .regular ⟨.polynomial 31,[637, 4, 656],⟨areaIndex (1,5,8),false,(718797/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[676, 672, 1],⟨areaIndex (1,4,8),true,(39951/125000)⟩⟩, .regular ⟨.polynomial 34,[4, 673, 33],⟨areaIndex (1,5,8),true,(370449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[646, 9, 687, 21, 30, 0, 651],⟨areaIndex (5,7,8),true,(40193/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 0, 675, 6, 12, 16, 7],⟨areaIndex (2,3,7),true,(193539/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(193539/1000000)⟩, ⟨areaIndex (5,7,8),true,(40193/250000)⟩, ⟨areaIndex (1,5,8),true,(370449/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(39951/125000)⟩, ⟨areaIndex (1,5,8),false,(718797/1000000)⟩, ⟨areaIndex (4,7,8),true,(16701/125000)⟩,
   ⟨areaIndex (0,8,9),true,(15763/100000)⟩, ⟨areaIndex (1,5,7),true,(116843/1000000)⟩, ⟨areaIndex (2,3,8),true,(74671/500000)⟩,
   ⟨areaIndex (1,3,8),true,(89187/500000)⟩, ⟨areaIndex (1,3,9),true,(58187/500000)⟩, ⟨areaIndex (1,7,9),true,(20961/125000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(191099/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(352651/500000)⟩, ⟨areaIndex (1,4,8),true,(39951/125000)⟩, ⟨areaIndex (1,4,9),true,(727903/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(193539/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩]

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
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hsub : exported.all (state52.contains) = true := by decide +kernel
  intro e he
  exact hb53 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmpmStage1
