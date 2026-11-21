module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmpppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(332757/500000)), ((21139/200000),(544789/1000000)), ((442483/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((524693/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((273121/1000000),(7533/10000)), ((119863/1000000),(8834/15625)), ((265163/1000000),(907/1000)), ((35959/100000),(44117/50000)), ((159939/200000),(1)), ((119863/1000000),(319687/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(420214562821/500000000000)⟩, ⟨areaIndex (2,4,9),false,(96606311339/125000000000)⟩, ⟨areaIndex (2,3,5),false,(958849081/1000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(32697374719/50000000000)⟩, ⟨areaIndex (0,2,8),false,(397385006301/500000000000)⟩,
   ⟨areaIndex (0,1,9),false,(6627511327/10000000000)⟩, ⟨areaIndex (0,1,3),false,(398536458227/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (420214562821/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (96606311339/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (958849081/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (32697374719/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (397385006301/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (6627511327/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (398536458227/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 7 2 3 5 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 8 2 3 5 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 9 2 4 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 9 1 3 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 1 2 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,1,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,8,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,4,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,5,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,9)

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

def terms22 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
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

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-1),[(1,4,9),(0,1,9)]), ((20164/15625),[(1,4,9)]), ((-20164/15625),[(0,4,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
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
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,9) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,2,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,2,9) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,2,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,3,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,4,5) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,5,8) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (4,7,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 2 4 1 3 5 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 5 0 4 7 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 3 5 0 2 4 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 3 5 1 4 7 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 7 9 0 1 4 5

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,2,4,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,3,4,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,2,4,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (3,5,8,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def terms58 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms59 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation60 : Relation := .fan (3,5,9) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 0 7 2 4 5 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,1,7,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (3,4,7,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def terms67 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation68 : Relation := .fan (2,3,4) 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (2,5,9) 7

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (1,2,7,8)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 1 7 2 3 5 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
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
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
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
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   clause58_holds S hs,
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   clause67_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[65, 55, 63, 57, 10],⟨areaIndex (0,5,9),true,(108509/1000000)⟩⟩, .regular ⟨.polynomial 1,[48, 39, 44, 43, 4],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[64, 21, 59, 35, 4],⟨areaIndex (0,3,9),true,(54121/500000)⟩⟩, .regular ⟨.polynomial 3,[1, 23, 42, 37, 7],⟨areaIndex (2,3,8),true,(205051/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[70, 19, 58, 41, 10],⟨areaIndex (1,4,5),true,(26709/250000)⟩⟩, .regular ⟨.polynomial 5,[52, 17, 42, 35, 6],⟨areaIndex (1,4,8),true,(29271/250000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 26, 47, 33, 8],⟨areaIndex (1,5,8),true,(52739/250000)⟩⟩, .regular ⟨.polynomial 7,[41, 55, 26, 68, 40, 58, 7],⟨areaIndex (0,3,7),true,(117961/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[27, 68, 34, 64, 41, 58, 10],⟨areaIndex (0,8,9),true,(58631/500000)⟩⟩, .regular ⟨.polynomial 9,[41, 57, 37, 61, 40, 8, 16],⟨areaIndex (4,5,7),true,(47393/500000)⟩⟩,
   .regular ⟨.polynomial 10,[32, 53, 4, 43, 49, 39, 15],⟨areaIndex (2,8,9),true,(108887/1000000)⟩⟩, .regular ⟨.polynomial 11,[58, 31, 41, 52, 55, 34, 13],⟨areaIndex (1,4,8),true,(121433/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(121433/1000000)⟩, ⟨areaIndex (2,8,9),true,(108887/1000000)⟩, ⟨areaIndex (4,5,7),true,(47393/500000)⟩,
   ⟨areaIndex (0,8,9),true,(58631/500000)⟩, ⟨areaIndex (0,3,7),true,(117961/1000000)⟩, ⟨areaIndex (1,5,8),true,(52739/250000)⟩,
   ⟨areaIndex (1,4,8),true,(29271/250000)⟩, ⟨areaIndex (1,4,5),true,(26709/250000)⟩, ⟨areaIndex (2,3,8),true,(205051/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(54121/500000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,5,9),true,(108509/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 60, 69, 47, 77, 30, 22],⟨areaIndex (5,7,9),true,(124377/1000000)⟩⟩, .regular ⟨.polynomial 13,[77, 5, 53],⟨areaIndex (0,1,3),true,(303961/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[67, 5, 26],⟨areaIndex (0,4,9),true,(151631/500000)⟩⟩, .regular ⟨.polynomial 15,[20, 3, 37],⟨areaIndex (1,3,8),false,(10623/15625)⟩⟩,
   .regular ⟨.polynomial 16,[4, 19, 28],⟨areaIndex (1,8,9),false,(10623/15625)⟩⟩, .regular ⟨.polynomial 17,[13, 47, 39],⟨areaIndex (2,3,4),true,(391051/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[49, 46, 8],⟨areaIndex (2,4,5),true,(140393/500000)⟩⟩, .regular ⟨.polynomial 19,[49, 8, 31],⟨areaIndex (2,4,9),true,(294887/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[48, 44, 7],⟨areaIndex (2,5,9),true,(310377/1000000)⟩⟩, .regular ⟨.polynomial 21,[79],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 21,[8],⟨areaIndex (0,3,4),false,(696039/1000000)⟩⟩, .regular ⟨.polynomial 22,[65],⟨areaIndex (0,1,4),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(696039/1000000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩,
   ⟨areaIndex (2,5,9),true,(310377/1000000)⟩, ⟨areaIndex (2,4,9),true,(294887/1000000)⟩, ⟨areaIndex (2,4,5),true,(140393/500000)⟩,
   ⟨areaIndex (2,3,4),true,(391051/1000000)⟩, ⟨areaIndex (1,8,9),false,(10623/15625)⟩, ⟨areaIndex (1,3,8),false,(10623/15625)⟩,
   ⟨areaIndex (0,4,9),true,(151631/500000)⟩, ⟨areaIndex (0,1,3),true,(303961/1000000)⟩, ⟨areaIndex (5,7,9),true,(124377/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[39],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(689623/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[24],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 25,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 25,[62],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 26,[11],⟨areaIndex (2,4,5),false,(608949/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[11],⟨areaIndex (2,3,4),false,(359607/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[9, 71, 23, 95, 90, 74, 64],⟨areaIndex (2,7,9),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[41, 67, 80, 96, 88, 71, 49],⟨areaIndex (3,7,8),true,(1191/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[41, 58, 82, 94, 30, 66, 50],⟨areaIndex (3,7,9),true,(94783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[41, 2, 82, 95, 88, 15, 49],⟨areaIndex (4,5,7),true,(146157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[42, 3, 83, 96, 85, 62, 46],⟨areaIndex (5,7,8),true,(119451/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(119451/1000000)⟩, ⟨areaIndex (4,5,7),true,(146157/1000000)⟩, ⟨areaIndex (3,7,9),true,(94783/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(1191/10000)⟩, ⟨areaIndex (2,7,9),true,(116991/1000000)⟩, ⟨areaIndex (2,3,4),false,(359607/500000)⟩,
   ⟨areaIndex (2,4,5),false,(608949/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (4,5,9),false,(689623/1000000)⟩, ⟨areaIndex (2,5,9),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[13, 58, 89, 92, 84, 2, 49],⟨areaIndex (7,8,9),true,(11809/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[42, 59, 25, 76, 102, 94, 91],⟨areaIndex (0,5,8),true,(23651/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[43, 60, 26, 77, 81, 71, 18],⟨areaIndex (2,8,9),true,(155983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[43, 59, 32, 78, 12, 11],⟨areaIndex (2,5,8),false,(69593/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[24, 7, 76, 80, 105, 97, 2],⟨areaIndex (0,5,7),true,(121897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[25, 8, 77, 81, 83, 29],⟨areaIndex (1,4,7),true,(111543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[25, 5, 77, 78, 108, 95, 27],⟨areaIndex (0,4,7),true,(61983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[15, 63, 70, 39, 41, 47],⟨areaIndex (1,3,8),false,(143421/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 9, 72, 75, 13, 15],⟨areaIndex (3,4,7),false,(136567/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 10, 73, 76, 17, 68],⟨areaIndex (3,5,7),false,(615759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 10, 71, 74, 79, 65, 63],⟨areaIndex (3,7,9),true,(124069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[22, 34, 15, 75, 114, 112, 110],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (3,7,9),true,(124069/1000000)⟩, ⟨areaIndex (3,5,7),false,(615759/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(136567/250000)⟩, ⟨areaIndex (1,3,8),false,(143421/250000)⟩, ⟨areaIndex (0,4,7),true,(61983/500000)⟩,
   ⟨areaIndex (1,4,7),true,(111543/1000000)⟩, ⟨areaIndex (0,5,7),true,(121897/1000000)⟩, ⟨areaIndex (2,5,8),false,(69593/125000)⟩,
   ⟨areaIndex (2,8,9),true,(155983/1000000)⟩, ⟨areaIndex (0,5,8),true,(23651/200000)⟩, ⟨areaIndex (7,8,9),true,(11809/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 62, 15, 70, 105, 102, 7],⟨areaIndex (0,5,8),true,(25917/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 63, 16, 71, 91, 7],⟨areaIndex (1,4,8),true,(6857/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[24, 61, 62, 66, 7, 9, 98],⟨areaIndex (0,7,8),true,(6317/62500)⟩⟩, .support 27 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [88, 60] ⟨areaIndex (0,4,9),true,(337587/1000000)⟩,
   .regular ⟨.polynomial 28,[88, 16],⟨areaIndex (1,3,5),true,(719301/1000000)⟩⟩, .regular ⟨.polynomial 29,[78, 20],⟨areaIndex (2,3,5),true,(14379/20000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 102, 89],⟨areaIndex (0,1,9),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 31,[116, 12, 86],⟨areaIndex (0,2,4),true,(154983/500000)⟩⟩,
   .regular ⟨.polynomial 32,[117, 5, 81],⟨areaIndex (0,2,8),true,(8971/31250)⟩⟩, .regular ⟨.polynomial 33,[118, 105, 25],⟨areaIndex (0,2,9),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[114, 9, 78],⟨areaIndex (0,3,5),true,(63117/200000)⟩⟩, .regular ⟨.polynomial 35,[104, 17, 90],⟨areaIndex (1,2,4),true,(297543/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(297543/1000000)⟩, ⟨areaIndex (0,3,5),true,(63117/200000)⟩, ⟨areaIndex (0,2,9),true,(302991/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(8971/31250)⟩, ⟨areaIndex (0,2,4),true,(154983/500000)⟩, ⟨areaIndex (0,1,9),true,(302991/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(14379/20000)⟩, ⟨areaIndex (1,3,5),true,(719301/1000000)⟩, ⟨areaIndex (0,4,9),true,(337587/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(6317/62500)⟩, ⟨areaIndex (1,4,8),true,(6857/50000)⟩, ⟨areaIndex (0,5,8),true,(25917/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[100, 96, 27],⟨areaIndex (1,3,8),true,(3051/10000)⟩⟩, .regular ⟨.polynomial 37,[92, 89, 26],⟨areaIndex (2,4,5),true,(332157/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[92, 23, 74],⟨areaIndex (2,4,9),true,(341983/1000000)⟩⟩, .regular ⟨.polynomial 39,[91, 88, 27],⟨areaIndex (2,5,8),true,(305451/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[78, 76, 27],⟨areaIndex (4,7,9),true,(30409/100000)⟩⟩, .regular ⟨.polynomial 41,[132, 119, 130, 9, 41],⟨areaIndex (0,2,5),true,(12247/100000)⟩⟩,
   .regular ⟨.polynomial 42,[133, 61, 131, 6, 42],⟨areaIndex (1,2,5),true,(122899/1000000)⟩⟩, .regular ⟨.polynomial 43,[109, 103, 107, 17, 23],⟨areaIndex (1,4,7),true,(8421/62500)⟩⟩,
   .regular ⟨.polynomial 44,[1, 101, 111, 14, 43],⟨areaIndex (1,2,3),true,(27147/250000)⟩⟩, .regular ⟨.polynomial 3,[0, 89, 8, 15, 73],⟨areaIndex (2,3,8),true,(14483/62500)⟩⟩,
   .regular ⟨.polynomial 45,[1, 89, 17, 103, 42],⟨areaIndex (1,3,9),true,(26789/250000)⟩⟩, .regular ⟨.polynomial 46,[113, 91, 10, 94, 75],⟨areaIndex (3,4,8),true,(46919/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(46919/500000)⟩, ⟨areaIndex (1,3,9),true,(26789/250000)⟩, ⟨areaIndex (2,3,8),true,(14483/62500)⟩,
   ⟨areaIndex (1,2,3),true,(27147/250000)⟩, ⟨areaIndex (1,4,7),true,(8421/62500)⟩, ⟨areaIndex (1,2,5),true,(122899/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(12247/100000)⟩, ⟨areaIndex (4,7,9),true,(30409/100000)⟩, ⟨areaIndex (2,5,8),true,(305451/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(341983/1000000)⟩, ⟨areaIndex (2,4,5),true,(332157/1000000)⟩, ⟨areaIndex (1,3,8),true,(3051/10000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[11, 91, 1, 92, 76],⟨areaIndex (3,8,9),true,(3001/31250)⟩⟩, .regular ⟨.polynomial 48,[139, 96, 127, 115, 50],⟨areaIndex (1,4,5),true,(106849/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[20, 122, 93, 135, 107, 33, 49],⟨areaIndex (0,3,7),true,(72223/500000)⟩⟩, .regular ⟨.polynomial 49,[22, 105, 95, 15, 14, 13, 44],⟨areaIndex (1,5,8),true,(272391/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 10, 124, 14, 24, 104, 51],⟨areaIndex (0,4,7),true,(138041/1000000)⟩⟩, .regular ⟨.polynomial 51,[21, 97, 107, 18, 20, 100, 49],⟨areaIndex (0,4,8),true,(11697/125000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 98, 92, 25, 114, 101, 32],⟨areaIndex (1,4,8),true,(143033/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 127, 133, 114, 144, 14, 55],⟨areaIndex (5,7,9),true,(153157/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[32, 5, 120],⟨areaIndex (0,1,3),true,(354437/1000000)⟩⟩, .regular ⟨.polynomial 54,[142, 4, 112],⟨areaIndex (0,2,4),true,(324041/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[138, 4, 10],⟨areaIndex (0,3,4),true,(140207/500000)⟩⟩, .regular ⟨.polynomial 56,[128, 15, 114],⟨areaIndex (1,2,4),true,(10023/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(10023/31250)⟩, ⟨areaIndex (0,3,4),true,(140207/500000)⟩, ⟨areaIndex (0,2,4),true,(324041/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(354437/1000000)⟩, ⟨areaIndex (5,7,9),true,(153157/1000000)⟩, ⟨areaIndex (1,4,8),true,(143033/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(11697/125000)⟩, ⟨areaIndex (0,4,7),true,(138041/1000000)⟩, ⟨areaIndex (1,5,8),true,(272391/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(72223/500000)⟩, ⟨areaIndex (1,4,5),true,(106849/1000000)⟩, ⟨areaIndex (3,8,9),true,(3001/31250)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[14, 114, 12],⟨areaIndex (2,3,4),true,(209283/500000)⟩⟩, .regular ⟨.polynomial 20,[113, 53, 5],⟨areaIndex (2,5,9),true,(90787/250000)⟩⟩,
   .regular ⟨.polynomial 57,[106, 13, 97],⟨areaIndex (3,5,9),true,(17627/62500)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (0,1,3),false,(359793/500000)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (0,3,4),false,(645563/1000000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (4,5,9),false,(159213/250000)⟩⟩,
   .support 58 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [6, 60] ⟨areaIndex (1,2,5),true,(25963/200000)⟩, .support 59 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [135, 47] ⟨areaIndex (1,2,3),true,(6127/50000)⟩,
   .regular ⟨.polynomial 25,[38],⟨areaIndex (3,4,5),false,(5621/20000)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (2,4,5),false,(290717/500000)⟩⟩,
   .regular ⟨.polynomial 26,[32],⟨areaIndex (2,3,4),false,(667843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[7, 135, 20, 47, 37, 138, 128],⟨areaIndex (2,7,9),true,(120139/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(120139/1000000)⟩, ⟨areaIndex (2,3,4),false,(667843/1000000)⟩, ⟨areaIndex (2,4,5),false,(290717/500000)⟩,
   ⟨areaIndex (3,4,5),false,(5621/20000)⟩, ⟨areaIndex (1,2,3),true,(6127/50000)⟩, ⟨areaIndex (1,2,5),true,(25963/200000)⟩,
   ⟨areaIndex (4,5,9),false,(159213/250000)⟩, ⟨areaIndex (0,3,4),false,(645563/1000000)⟩, ⟨areaIndex (0,1,3),false,(359793/500000)⟩,
   ⟨areaIndex (3,5,9),true,(17627/62500)⟩, ⟨areaIndex (2,5,9),true,(90787/250000)⟩, ⟨areaIndex (2,3,4),true,(209283/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[105, 131, 144, 48, 152, 35, 23],⟨areaIndex (3,7,8),true,(123297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[104, 1, 145, 158, 151, 35, 112],⟨areaIndex (4,5,7),true,(76731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[105, 2, 146, 159, 49, 34, 109],⟨areaIndex (5,7,8),true,(64967/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 27, 21, 155, 147, 52, 34],⟨areaIndex (7,8,9),true,(127913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[105, 28, 21, 39, 143, 133, 37],⟨areaIndex (2,8,9),true,(88971/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[105, 121, 25, 40, 9, 47],⟨areaIndex (2,3,8),true,(116519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[106, 122, 26, 41, 11, 74],⟨areaIndex (2,5,8),false,(530147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[107, 123, 27, 42, 32, 16],⟨areaIndex (3,8,9),true,(48483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[60, 7, 140, 144, 169, 45, 55],⟨areaIndex (0,5,7),true,(67507/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[61, 8, 141, 145, 147, 26],⟨areaIndex (1,4,7),true,(135691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[78, 126, 42, 4, 14, 110],⟨areaIndex (1,3,8),false,(271309/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 9, 135, 138, 12, 14],⟨areaIndex (3,4,7),false,(99831/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(99831/200000)⟩, ⟨areaIndex (1,3,8),false,(271309/500000)⟩, ⟨areaIndex (1,4,7),true,(135691/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(67507/500000)⟩, ⟨areaIndex (3,8,9),true,(48483/500000)⟩, ⟨areaIndex (2,5,8),false,(530147/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(116519/500000)⟩, ⟨areaIndex (2,8,9),true,(88971/500000)⟩, ⟨areaIndex (7,8,9),true,(127913/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(64967/500000)⟩, ⟨areaIndex (4,5,7),true,(76731/500000)⟩, ⟨areaIndex (3,7,8),true,(123297/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[14, 10, 136, 139, 83, 123],⟨areaIndex (5,7,9),false,(13929/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 10, 134, 137, 142, 22, 5],⟨areaIndex (3,7,9),true,(15857/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[85, 30, 14, 138, 177, 175, 55],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 125, 14, 39, 52, 165, 6],⟨areaIndex (0,5,8),true,(142369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 126, 15, 40, 154, 6],⟨areaIndex (1,4,8),true,(154811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 124, 125, 129, 36, 8, 161],⟨areaIndex (0,7,8),true,(6607/62500)⟩⟩,
   .regular ⟨.polynomial 28,[150, 15],⟨areaIndex (1,3,5),true,(91223/125000)⟩⟩, .regular ⟨.polynomial 29,[140, 18],⟨areaIndex (2,3,5),true,(723147/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[177, 2, 141],⟨areaIndex (0,2,8),true,(4558/15625)⟩⟩, .regular ⟨.polynomial 33,[178, 165, 21],⟨areaIndex (0,2,9),true,(306139/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[174, 6, 138],⟨areaIndex (0,3,5),true,(328369/1000000)⟩⟩, .regular ⟨.polynomial 35,[164, 13, 150],⟨areaIndex (1,2,4),true,(321691/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(321691/1000000)⟩, ⟨areaIndex (0,3,5),true,(328369/1000000)⟩, ⟨areaIndex (0,2,9),true,(306139/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(4558/15625)⟩, ⟨areaIndex (2,3,5),true,(723147/1000000)⟩, ⟨areaIndex (1,3,5),true,(91223/125000)⟩,
   ⟨areaIndex (0,7,8),true,(6607/62500)⟩, ⟨areaIndex (1,4,8),true,(154811/1000000)⟩, ⟨areaIndex (0,5,8),true,(142369/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(60043/500000)⟩, ⟨areaIndex (3,7,9),true,(15857/125000)⟩, ⟨areaIndex (5,7,9),false,(13929/31250)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[160, 156, 23],⟨areaIndex (1,3,8),true,(309297/1000000)⟩⟩, .regular ⟨.polynomial 37,[152, 149, 23],⟨areaIndex (2,4,5),true,(169731/500000)⟩⟩,
   .regular ⟨.polynomial 38,[152, 21, 134],⟨areaIndex (2,4,9),true,(181971/500000)⟩⟩, .regular ⟨.polynomial 39,[151, 148, 24],⟨areaIndex (2,5,8),true,(157967/500000)⟩⟩,
   .regular ⟨.polynomial 60,[144, 20, 135],⟨areaIndex (3,5,9),true,(141483/500000)⟩⟩, .regular ⟨.polynomial 40,[139, 137, 25],⟨areaIndex (4,7,9),true,(313913/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[168, 162, 166, 13, 19],⟨areaIndex (1,4,7),true,(72739/500000)⟩⟩, .regular ⟨.polynomial 61,[35, 148, 169, 160, 32],⟨areaIndex (1,3,9),true,(56853/500000)⟩⟩,
   .regular ⟨.polynomial 3,[36, 148, 7, 12, 132],⟨areaIndex (2,3,8),true,(59349/250000)⟩⟩, .regular ⟨.polynomial 46,[171, 149, 8, 152, 133],⟨areaIndex (3,4,8),true,(11779/125000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 5, 2, 150, 134],⟨areaIndex (3,8,9),true,(99069/1000000)⟩⟩, .regular ⟨.polynomial 48,[197, 154, 185, 173, 42],⟨areaIndex (1,4,5),true,(28801/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(28801/250000)⟩, ⟨areaIndex (3,8,9),true,(99069/1000000)⟩, ⟨areaIndex (3,4,8),true,(11779/125000)⟩,
   ⟨areaIndex (2,3,8),true,(59349/250000)⟩, ⟨areaIndex (1,3,9),true,(56853/500000)⟩, ⟨areaIndex (1,4,7),true,(72739/500000)⟩,
   ⟨areaIndex (4,7,9),true,(313913/1000000)⟩, ⟨areaIndex (3,5,9),true,(141483/500000)⟩, ⟨areaIndex (2,5,8),true,(157967/500000)⟩,
   ⟨areaIndex (2,4,9),true,(181971/500000)⟩, ⟨areaIndex (2,4,5),true,(169731/500000)⟩, ⟨areaIndex (1,3,8),true,(309297/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 62,[174, 146, 5, 2, 24],⟨areaIndex (1,4,8),true,(78383/500000)⟩⟩, .regular ⟨.polynomial 63,[173, 7, 6, 23, 25],⟨areaIndex (1,7,9),true,(47729/500000)⟩⟩,
   .regular ⟨.polynomial 7,[18, 182, 9, 195, 167, 29, 109],⟨areaIndex (0,3,7),true,(147191/1000000)⟩⟩, .regular ⟨.polynomial 64,[13, 183, 150, 196, 12, 30, 110],⟨areaIndex (0,4,7),true,(5917/40000)⟩⟩,
   .regular ⟨.polynomial 49,[21, 166, 156, 16, 15, 14, 41],⟨areaIndex (1,5,8),true,(75909/250000)⟩⟩, .regular ⟨.polynomial 51,[55, 157, 167, 18, 20, 160, 109],⟨areaIndex (0,4,8),true,(48403/500000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 186, 192, 4, 203, 12, 29],⟨areaIndex (0,1,4),true,(109451/1000000)⟩⟩, .regular ⟨.polynomial 53,[7, 187, 193, 5, 204, 13, 115],⟨areaIndex (5,7,9),true,(159429/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[29, 5, 180],⟨areaIndex (0,1,3),true,(360277/1000000)⟩⟩, .regular ⟨.polynomial 65,[30, 189, 7],⟨areaIndex (0,1,9),true,(4821/15625)⟩⟩,
   .regular ⟨.polynomial 54,[203, 6, 173],⟨areaIndex (0,2,4),true,(13357/40000)⟩⟩, .regular ⟨.polynomial 55,[199, 5, 13],⟨areaIndex (0,3,4),true,(142019/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(142019/500000)⟩, ⟨areaIndex (0,2,4),true,(13357/40000)⟩, ⟨areaIndex (0,1,9),true,(4821/15625)⟩,
   ⟨areaIndex (0,1,3),true,(360277/1000000)⟩, ⟨areaIndex (5,7,9),true,(159429/1000000)⟩, ⟨areaIndex (0,1,4),true,(109451/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(48403/500000)⟩, ⟨areaIndex (1,5,8),true,(75909/250000)⟩, ⟨areaIndex (0,4,7),true,(5917/40000)⟩,
   ⟨areaIndex (0,3,7),true,(147191/1000000)⟩, ⟨areaIndex (1,7,9),true,(47729/500000)⟩, ⟨areaIndex (1,4,8),true,(78383/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 56,[189, 17, 175],⟨areaIndex (1,2,4),true,(165739/500000)⟩⟩, .regular ⟨.polynomial 17,[16, 175, 15],⟨areaIndex (2,3,4),true,(106157/250000)⟩⟩,
   .regular ⟨.polynomial 20,[174, 50, 6],⟨areaIndex (2,5,9),true,(46571/125000)⟩⟩, .regular ⟨.polynomial 66,[17, 50, 161],⟨areaIndex (3,4,7),true,(310529/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[168, 17, 159],⟨areaIndex (3,5,9),true,(285069/1000000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (0,1,3),false,(357981/500000)⟩⟩,
   .regular ⟨.polynomial 21,[9],⟨areaIndex (0,3,4),false,(639723/1000000)⟩⟩, .regular ⟨.polynomial 22,[12],⟨areaIndex (1,3,4),false,(890549/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5],⟨areaIndex (4,5,9),false,(78429/125000)⟩⟩, .support 58 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [8, 59] ⟨areaIndex (1,2,5),true,(71539/500000)⟩,
   .support 59 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [198, 47] ⟨areaIndex (1,2,3),true,(131013/1000000)⟩, .regular ⟨.polynomial 25,[39],⟨areaIndex (3,4,5),false,(276853/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(276853/1000000)⟩, ⟨areaIndex (1,2,3),true,(131013/1000000)⟩, ⟨areaIndex (1,2,5),true,(71539/500000)⟩,
   ⟨areaIndex (4,5,9),false,(78429/125000)⟩, ⟨areaIndex (1,3,4),false,(890549/1000000)⟩, ⟨areaIndex (0,3,4),false,(639723/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(357981/500000)⟩, ⟨areaIndex (3,5,9),true,(285069/1000000)⟩, ⟨areaIndex (3,4,7),true,(310529/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(46571/125000)⟩, ⟨areaIndex (2,3,4),true,(106157/250000)⟩, ⟨areaIndex (1,2,4),true,(165739/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[10],⟨areaIndex (2,4,5),false,(143843/250000)⟩⟩, .regular ⟨.polynomial 26,[35],⟨areaIndex (2,3,4),false,(330269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[8, 198, 23, 47, 40, 201, 191],⟨areaIndex (2,7,9),true,(24137/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[168, 25, 207, 48, 215, 38, 28],⟨areaIndex (3,7,8),true,(124451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[167, 1, 208, 221, 214, 38, 175],⟨areaIndex (4,5,7),true,(154501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[168, 2, 209, 222, 49, 37, 172],⟨areaIndex (5,7,8),true,(26763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 32, 24, 218, 210, 52, 36],⟨areaIndex (7,8,9),true,(65119/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 15, 36, 203, 206, 196, 40],⟨areaIndex (2,7,9),true,(60647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[12, 34, 31, 43, 207, 197, 41],⟨areaIndex (2,8,9),true,(1871/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[169, 185, 28, 44, 10, 49],⟨areaIndex (2,3,8),true,(14887/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[170, 186, 29, 45, 12, 138],⟨areaIndex (2,5,8),false,(8204/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[171, 187, 30, 46, 39, 18],⟨areaIndex (3,8,9),true,(3989/40000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(3989/40000)⟩, ⟨areaIndex (2,5,8),false,(8204/15625)⟩, ⟨areaIndex (2,3,8),true,(14887/62500)⟩,
   ⟨areaIndex (2,8,9),true,(1871/10000)⟩, ⟨areaIndex (2,7,9),true,(60647/500000)⟩, ⟨areaIndex (7,8,9),true,(65119/500000)⟩,
   ⟨areaIndex (5,7,8),true,(26763/200000)⟩, ⟨areaIndex (4,5,7),true,(154501/1000000)⟩, ⟨areaIndex (3,7,8),true,(124451/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(24137/200000)⟩, ⟨areaIndex (2,3,4),false,(330269/500000)⟩, ⟨areaIndex (2,4,5),false,(143843/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[61, 8, 204, 208, 233, 49, 56],⟨areaIndex (0,5,7),true,(141801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[62, 9, 205, 209, 211, 36],⟨areaIndex (1,4,7),true,(145813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[142, 190, 46, 4, 15, 174],⟨areaIndex (1,3,8),false,(106061/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 10, 199, 202, 13, 15],⟨areaIndex (3,4,7),false,(122939/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[15, 11, 200, 203, 147, 187],⟨areaIndex (5,7,9),false,(442827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 11, 198, 201, 206, 24, 5],⟨areaIndex (3,7,9),true,(128211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[149, 34, 10, 202, 241, 239, 32],⟨areaIndex (0,1,7),true,(60401/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 189, 15, 45, 56, 229, 6],⟨areaIndex (0,5,8),true,(146863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 190, 16, 46, 218, 6],⟨areaIndex (1,4,8),true,(159189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[24, 188, 189, 193, 41, 8, 225],⟨areaIndex (0,7,8),true,(54187/500000)⟩⟩,
   .regular ⟨.polynomial 28,[214, 16],⟨areaIndex (1,3,5),true,(146733/200000)⟩⟩, .regular ⟨.polynomial 29,[204, 19],⟨areaIndex (2,3,5),true,(724301/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(724301/1000000)⟩, ⟨areaIndex (1,3,5),true,(146733/200000)⟩, ⟨areaIndex (0,7,8),true,(54187/500000)⟩,
   ⟨areaIndex (1,4,8),true,(159189/1000000)⟩, ⟨areaIndex (0,5,8),true,(146863/1000000)⟩, ⟨areaIndex (0,1,7),true,(60401/500000)⟩,
   ⟨areaIndex (3,7,9),true,(128211/1000000)⟩, ⟨areaIndex (5,7,9),false,(442827/1000000)⟩, ⟨areaIndex (3,4,7),false,(122939/250000)⟩,
   ⟨areaIndex (1,3,8),false,(106061/200000)⟩, ⟨areaIndex (1,4,7),true,(145813/1000000)⟩, ⟨areaIndex (0,5,7),true,(141801/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 32,[241, 2, 205],⟨areaIndex (0,2,8),true,(147187/500000)⟩⟩, .regular ⟨.polynomial 34,[237, 5, 201],⟨areaIndex (0,3,5),true,(332863/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[227, 12, 213],⟨areaIndex (1,2,4),true,(331813/1000000)⟩⟩, .regular ⟨.polynomial 36,[223, 219, 23],⟨areaIndex (1,3,8),true,(310451/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[215, 212, 23],⟨areaIndex (2,4,5),true,(340501/1000000)⟩⟩, .regular ⟨.polynomial 38,[215, 20, 197],⟨areaIndex (2,4,9),true,(3731/10000)⟩⟩,
   .regular ⟨.polynomial 39,[214, 211, 24],⟨areaIndex (2,5,8),true,(63963/200000)⟩⟩, .regular ⟨.polynomial 60,[207, 19, 198],⟨areaIndex (3,5,9),true,(11429/40000)⟩⟩,
   .regular ⟨.polynomial 40,[202, 200, 25],⟨areaIndex (4,7,9),true,(158119/500000)⟩⟩, .regular ⟨.polynomial 43,[231, 225, 229, 12, 18],⟨areaIndex (1,4,7),true,(18703/125000)⟩⟩,
   .regular ⟨.polynomial 3,[35, 210, 6, 10, 194],⟨areaIndex (2,3,8),true,(239397/1000000)⟩⟩, .regular ⟨.polynomial 45,[36, 3, 12, 224, 163],⟨areaIndex (1,3,9),true,(58249/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(58249/500000)⟩, ⟨areaIndex (2,3,8),true,(239397/1000000)⟩, ⟨areaIndex (1,4,7),true,(18703/125000)⟩,
   ⟨areaIndex (4,7,9),true,(158119/500000)⟩, ⟨areaIndex (3,5,9),true,(11429/40000)⟩, ⟨areaIndex (2,5,8),true,(63963/200000)⟩,
   ⟨areaIndex (2,4,9),true,(3731/10000)⟩, ⟨areaIndex (2,4,5),true,(340501/1000000)⟩, ⟨areaIndex (1,3,8),true,(310451/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(331813/1000000)⟩, ⟨areaIndex (0,3,5),true,(332863/1000000)⟩, ⟨areaIndex (0,2,8),true,(147187/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 46,[234, 212, 8, 215, 196],⟨areaIndex (3,4,8),true,(94341/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 5, 1, 213, 197],⟨areaIndex (3,8,9),true,(50263/500000)⟩⟩,
   .regular ⟨.polynomial 48,[55, 217, 248, 236, 43],⟨areaIndex (1,4,5),true,(58401/500000)⟩⟩, .regular ⟨.polynomial 62,[237, 209, 5, 2, 23],⟨areaIndex (1,4,8),true,(9997/62500)⟩⟩,
   .regular ⟨.polynomial 63,[236, 7, 6, 22, 24],⟨areaIndex (1,7,9),true,(1544/15625)⟩⟩, .regular ⟨.polynomial 7,[17, 245, 9, 258, 230, 28, 172],⟨areaIndex (0,3,7),true,(148571/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[13, 246, 213, 259, 12, 29, 173],⟨areaIndex (0,4,7),true,(76643/500000)⟩⟩, .regular ⟨.polynomial 49,[20, 229, 219, 16, 15, 14, 41],⟨areaIndex (1,5,8),true,(310047/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[57, 220, 230, 18, 19, 223, 172],⟨areaIndex (0,4,8),true,(98553/1000000)⟩⟩, .regular ⟨.polynomial 53,[6, 249, 255, 4, 266, 12, 28],⟨areaIndex (0,1,4),true,(111697/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[7, 250, 256, 5, 267, 13, 178],⟨areaIndex (5,7,9),true,(80821/500000)⟩⟩, .regular ⟨.polynomial 13,[28, 5, 243],⟨areaIndex (0,1,3),true,(362373/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(362373/1000000)⟩, ⟨areaIndex (5,7,9),true,(80821/500000)⟩, ⟨areaIndex (0,1,4),true,(111697/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(98553/1000000)⟩, ⟨areaIndex (1,5,8),true,(310047/1000000)⟩, ⟨areaIndex (0,4,7),true,(76643/500000)⟩,
   ⟨areaIndex (0,3,7),true,(148571/1000000)⟩, ⟨areaIndex (1,7,9),true,(1544/15625)⟩, ⟨areaIndex (1,4,8),true,(9997/62500)⟩,
   ⟨areaIndex (1,4,5),true,(58401/500000)⟩, ⟨areaIndex (3,8,9),true,(50263/500000)⟩, ⟨areaIndex (3,4,8),true,(94341/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 65,[29, 252, 7],⟨areaIndex (0,1,9),true,(156309/500000)⟩⟩, .regular ⟨.polynomial 54,[266, 6, 236],⟨areaIndex (0,2,4),true,(169643/500000)⟩⟩,
   .regular ⟨.polynomial 56,[251, 16, 237],⟨areaIndex (1,2,4),true,(41953/125000)⟩⟩, .regular ⟨.polynomial 17,[16, 237, 14],⟨areaIndex (2,3,4),true,(213369/500000)⟩⟩,
   .regular ⟨.polynomial 20,[236, 44, 5],⟨areaIndex (2,5,9),true,(5874/15625)⟩⟩, .regular ⟨.polynomial 66,[16, 49, 223],⟨areaIndex (3,4,7),true,(19487/62500)⟩⟩,
   .regular ⟨.polynomial 57,[230, 16, 221],⟨areaIndex (3,5,9),true,(143263/500000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (0,3,4),false,(637627/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10],⟨areaIndex (1,3,4),false,(888303/1000000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(9751/15625)⟩⟩,
   .support 58 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [7, 57] ⟨areaIndex (1,2,5),true,(18357/125000)⟩, .support 59 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [259, 44] ⟨areaIndex (1,2,3),true,(134371/1000000)⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(134371/1000000)⟩, ⟨areaIndex (1,2,5),true,(18357/125000)⟩, ⟨areaIndex (4,5,9),false,(9751/15625)⟩,
   ⟨areaIndex (1,3,4),false,(888303/1000000)⟩, ⟨areaIndex (0,3,4),false,(637627/1000000)⟩, ⟨areaIndex (3,5,9),true,(143263/500000)⟩,
   ⟨areaIndex (3,4,7),true,(19487/62500)⟩, ⟨areaIndex (2,5,9),true,(5874/15625)⟩, ⟨areaIndex (2,3,4),true,(213369/500000)⟩,
   ⟨areaIndex (1,2,4),true,(41953/125000)⟩, ⟨areaIndex (0,2,4),true,(169643/500000)⟩, ⟨areaIndex (0,1,9),true,(156309/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[36],⟨areaIndex (3,4,5),false,(275699/1000000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (2,4,5),false,(286631/500000)⟩⟩,
   .regular ⟨.polynomial 26,[33],⟨areaIndex (2,3,4),false,(659499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[228, 22, 267, 44, 275, 35, 25],⟨areaIndex (3,7,8),true,(24977/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[227, 56, 268, 281, 274, 35, 235],⟨areaIndex (4,5,7),true,(154649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[228, 57, 269, 282, 45, 34, 232],⟨areaIndex (5,7,8),true,(67623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 29, 21, 278, 270, 48, 33],⟨areaIndex (7,8,9),true,(65501/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 13, 33, 263, 266, 256, 37],⟨areaIndex (2,7,9),true,(30581/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[11, 31, 28, 40, 267, 257, 38],⟨areaIndex (2,8,9),true,(190891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[229, 245, 25, 41, 9, 45],⟨areaIndex (2,3,8),true,(7491/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[230, 246, 26, 42, 11, 198],⟨areaIndex (2,5,8),false,(104729/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[231, 247, 27, 43, 35, 16],⟨areaIndex (3,8,9),true,(100777/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(100777/1000000)⟩, ⟨areaIndex (2,5,8),false,(104729/200000)⟩, ⟨areaIndex (2,3,8),true,(7491/31250)⟩,
   ⟨areaIndex (2,8,9),true,(190891/1000000)⟩, ⟨areaIndex (2,7,9),true,(30581/250000)⟩, ⟨areaIndex (7,8,9),true,(65501/500000)⟩,
   ⟨areaIndex (5,7,8),true,(67623/500000)⟩, ⟨areaIndex (4,5,7),true,(154649/1000000)⟩, ⟨areaIndex (3,7,8),true,(24977/200000)⟩,
   ⟨areaIndex (2,3,4),false,(659499/1000000)⟩, ⟨areaIndex (2,4,5),false,(286631/500000)⟩, ⟨areaIndex (3,4,5),false,(275699/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[57, 8, 264, 268, 293, 46, 52],⟨areaIndex (0,5,7),true,(14451/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[58, 9, 265, 269, 271, 33],⟨areaIndex (1,4,7),true,(74879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[202, 250, 43, 4, 14, 234],⟨areaIndex (1,3,8),false,(131431/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 10, 259, 262, 12, 14],⟨areaIndex (3,4,7),false,(245123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[14, 11, 260, 263, 207, 247],⟨areaIndex (5,7,9),false,(110451/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 11, 258, 261, 266, 22, 5],⟨areaIndex (3,7,9),true,(128751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[209, 31, 10, 262, 301, 299, 29],⟨areaIndex (0,1,7),true,(121327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 249, 15, 42, 53, 289, 6],⟨areaIndex (0,5,8),true,(74207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 250, 16, 43, 278, 6],⟨areaIndex (1,4,8),true,(160471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 248, 249, 253, 38, 8, 285],⟨areaIndex (0,7,8),true,(5483/50000)⟩⟩,
   .regular ⟨.polynomial 28,[274, 16],⟨areaIndex (1,3,5),true,(91887/125000)⟩⟩, .regular ⟨.polynomial 29,[264, 19],⟨areaIndex (2,3,5),true,(144947/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(144947/200000)⟩, ⟨areaIndex (1,3,5),true,(91887/125000)⟩, ⟨areaIndex (0,7,8),true,(5483/50000)⟩,
   ⟨areaIndex (1,4,8),true,(160471/1000000)⟩, ⟨areaIndex (0,5,8),true,(74207/500000)⟩, ⟨areaIndex (0,1,7),true,(121327/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(128751/1000000)⟩, ⟨areaIndex (5,7,9),false,(110451/250000)⟩, ⟨areaIndex (3,4,7),false,(245123/500000)⟩,
   ⟨areaIndex (1,3,8),false,(131431/250000)⟩, ⟨areaIndex (1,4,7),true,(74879/500000)⟩, ⟨areaIndex (0,5,7),true,(14451/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 32,[301, 2, 265],⟨areaIndex (0,2,8),true,(14783/50000)⟩⟩, .regular ⟨.polynomial 34,[297, 5, 261],⟨areaIndex (0,3,5),true,(167207/500000)⟩⟩,
   .regular ⟨.polynomial 35,[287, 12, 273],⟨areaIndex (1,2,4),true,(167879/500000)⟩⟩, .regular ⟨.polynomial 36,[283, 279, 23],⟨areaIndex (1,3,8),true,(62177/200000)⟩⟩,
   .regular ⟨.polynomial 37,[275, 272, 23],⟨areaIndex (2,4,5),true,(340649/1000000)⟩⟩, .regular ⟨.polynomial 38,[275, 20, 257],⟨areaIndex (2,4,9),true,(376891/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[274, 271, 24],⟨areaIndex (2,5,8),true,(160623/500000)⟩⟩, .regular ⟨.polynomial 60,[267, 19, 258],⟨areaIndex (3,5,9),true,(286777/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[262, 260, 25],⟨areaIndex (4,7,9),true,(158501/500000)⟩⟩, .regular ⟨.polynomial 43,[291, 285, 289, 12, 18],⟨areaIndex (1,4,7),true,(75577/500000)⟩⟩,
   .regular ⟨.polynomial 3,[34, 270, 6, 10, 254],⟨areaIndex (2,3,8),true,(120083/500000)⟩⟩, .regular ⟨.polynomial 45,[35, 3, 12, 284, 223],⟨areaIndex (1,3,9),true,(117859/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(117859/1000000)⟩, ⟨areaIndex (2,3,8),true,(120083/500000)⟩, ⟨areaIndex (1,4,7),true,(75577/500000)⟩,
   ⟨areaIndex (4,7,9),true,(158501/500000)⟩, ⟨areaIndex (3,5,9),true,(286777/1000000)⟩, ⟨areaIndex (2,5,8),true,(160623/500000)⟩,
   ⟨areaIndex (2,4,9),true,(376891/1000000)⟩, ⟨areaIndex (2,4,5),true,(340649/1000000)⟩, ⟨areaIndex (1,3,8),true,(62177/200000)⟩,
   ⟨areaIndex (1,2,4),true,(167879/500000)⟩, ⟨areaIndex (0,3,5),true,(167207/500000)⟩, ⟨areaIndex (0,2,8),true,(14783/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 46,[294, 272, 8, 275, 256],⟨areaIndex (3,4,8),true,(47191/500000)⟩⟩, .regular ⟨.polynomial 47,[9, 5, 1, 273, 257],⟨areaIndex (3,8,9),true,(101109/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[52, 277, 308, 296, 42],⟨areaIndex (1,4,5),true,(117513/1000000)⟩⟩, .regular ⟨.polynomial 62,[297, 269, 5, 2, 23],⟨areaIndex (1,4,8),true,(10047/62500)⟩⟩,
   .regular ⟨.polynomial 63,[296, 7, 6, 22, 24],⟨areaIndex (1,7,9),true,(12479/125000)⟩⟩, .regular ⟨.polynomial 7,[17, 305, 9, 318, 290, 28, 232],⟨areaIndex (0,3,7),true,(18639/125000)⟩⟩,
   .regular ⟨.polynomial 64,[13, 306, 273, 319, 12, 29, 233],⟨areaIndex (0,4,7),true,(155467/1000000)⟩⟩, .regular ⟨.polynomial 49,[20, 289, 279, 16, 15, 14, 40],⟨areaIndex (1,5,8),true,(77897/250000)⟩⟩,
   .regular ⟨.polynomial 51,[54, 280, 290, 18, 19, 283, 232],⟨areaIndex (0,4,8),true,(49697/500000)⟩⟩, .regular ⟨.polynomial 53,[6, 309, 315, 4, 326, 12, 28],⟨areaIndex (0,1,4),true,(703/6250)⟩⟩,
   .regular ⟨.polynomial 53,[7, 310, 316, 5, 327, 13, 238],⟨areaIndex (5,7,9),true,(162399/1000000)⟩⟩, .regular ⟨.polynomial 13,[28, 5, 303],⟨areaIndex (0,1,3),true,(363439/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(363439/1000000)⟩, ⟨areaIndex (5,7,9),true,(162399/1000000)⟩, ⟨areaIndex (0,1,4),true,(703/6250)⟩,
   ⟨areaIndex (0,4,8),true,(49697/500000)⟩, ⟨areaIndex (1,5,8),true,(77897/250000)⟩, ⟨areaIndex (0,4,7),true,(155467/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(18639/125000)⟩, ⟨areaIndex (1,7,9),true,(12479/125000)⟩, ⟨areaIndex (1,4,8),true,(10047/62500)⟩,
   ⟨areaIndex (1,4,5),true,(117513/1000000)⟩, ⟨areaIndex (3,8,9),true,(101109/1000000)⟩, ⟨areaIndex (3,4,8),true,(47191/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 65,[29, 312, 7],⟨areaIndex (0,1,9),true,(314159/1000000)⟩⟩, .regular ⟨.polynomial 54,[326, 6, 296],⟨areaIndex (0,2,4),true,(341467/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[311, 16, 297],⟨areaIndex (1,2,4),true,(168577/500000)⟩⟩, .regular ⟨.polynomial 17,[16, 297, 14],⟨areaIndex (2,3,4),true,(106887/250000)⟩⟩,
   .regular ⟨.polynomial 20,[296, 44, 5],⟨areaIndex (2,5,9),true,(377723/1000000)⟩⟩, .regular ⟨.polynomial 66,[16, 49, 283],⟨areaIndex (3,4,7),true,(312267/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[290, 16, 281],⟨areaIndex (3,5,9),true,(287109/1000000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (0,3,4),false,(636561/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10],⟨areaIndex (1,3,4),false,(5547/6250)⟩⟩, .regular ⟨.polynomial 67,[28],⟨areaIndex (2,4,9),false,(659351/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5],⟨areaIndex (4,5,9),false,(622277/1000000)⟩⟩, .support 58 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [8, 57] ⟨areaIndex (1,2,5),true,(148221/1000000)⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(148221/1000000)⟩, ⟨areaIndex (4,5,9),false,(622277/1000000)⟩, ⟨areaIndex (2,4,9),false,(659351/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(5547/6250)⟩, ⟨areaIndex (0,3,4),false,(636561/1000000)⟩, ⟨areaIndex (3,5,9),true,(287109/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(312267/1000000)⟩, ⟨areaIndex (2,5,9),true,(377723/1000000)⟩, ⟨areaIndex (2,3,4),true,(106887/250000)⟩,
   ⟨areaIndex (1,2,4),true,(168577/500000)⟩, ⟨areaIndex (0,2,4),true,(341467/1000000)⟩, ⟨areaIndex (0,1,9),true,(314159/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.support 59 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [320, 45] ⟨areaIndex (1,2,3),true,(6781/50000)⟩, .regular ⟨.polynomial 25,[37],⟨areaIndex (3,4,5),false,(55053/200000)⟩⟩,
   .regular ⟨.polynomial 26,[10],⟨areaIndex (2,4,5),false,(143113/250000)⟩⟩, .regular ⟨.polynomial 26,[34],⟨areaIndex (2,3,4),false,(659351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[289, 23, 328, 45, 336, 36, 26],⟨areaIndex (3,7,8),true,(125059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[288, 57, 329, 342, 335, 36, 296],⟨areaIndex (4,5,7),true,(15467/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[289, 58, 330, 343, 46, 35, 293],⟨areaIndex (5,7,8),true,(5433/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 30, 22, 339, 331, 49, 34],⟨areaIndex (7,8,9),true,(32827/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 14, 34, 324, 327, 317, 38],⟨areaIndex (2,7,9),true,(122747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[12, 32, 29, 41, 328, 318, 39],⟨areaIndex (2,8,9),true,(96221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[290, 306, 26, 42, 9, 46],⟨areaIndex (2,3,8),true,(240283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[291, 307, 27, 43, 11, 259],⟨areaIndex (2,5,8),false,(523119/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(523119/1000000)⟩, ⟨areaIndex (2,3,8),true,(240283/1000000)⟩, ⟨areaIndex (2,8,9),true,(96221/500000)⟩,
   ⟨areaIndex (2,7,9),true,(122747/1000000)⟩, ⟨areaIndex (7,8,9),true,(32827/250000)⟩, ⟨areaIndex (5,7,8),true,(5433/40000)⟩,
   ⟨areaIndex (4,5,7),true,(15467/100000)⟩, ⟨areaIndex (3,7,8),true,(125059/1000000)⟩, ⟨areaIndex (2,3,4),false,(659351/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(143113/250000)⟩, ⟨areaIndex (3,4,5),false,(55053/200000)⟩, ⟨areaIndex (1,2,3),true,(6781/50000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[292, 308, 28, 44, 36, 17],⟨areaIndex (3,8,9),true,(101213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[58, 8, 325, 329, 354, 47, 53],⟨areaIndex (0,5,7),true,(36377/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[59, 9, 326, 330, 332, 34],⟨areaIndex (1,4,7),true,(37801/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[263, 311, 44, 4, 14, 295],⟨areaIndex (1,3,8),false,(524033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 10, 320, 323, 12, 14],⟨areaIndex (3,4,7),false,(122459/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[14, 11, 321, 324, 268, 308],⟨areaIndex (5,7,9),false,(6897/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[20, 306, 8, 324, 14, 327],⟨areaIndex (2,3,8),false,(230117/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[7, 12, 320, 323, 0, 315],⟨areaIndex (3,7,8),false,(14003/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 13, 321, 324, 329, 25, 7],⟨areaIndex (3,7,9),true,(16121/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[272, 34, 12, 325, 364, 362, 32],⟨areaIndex (0,1,7),true,(60763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 312, 17, 45, 56, 352, 8],⟨areaIndex (0,5,8),true,(18619/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[6, 313, 18, 46, 341, 8],⟨areaIndex (1,4,8),true,(2514/15625)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(2514/15625)⟩, ⟨areaIndex (0,5,8),true,(18619/125000)⟩, ⟨areaIndex (0,1,7),true,(60763/500000)⟩,
   ⟨areaIndex (3,7,9),true,(16121/125000)⟩, ⟨areaIndex (3,7,8),false,(14003/50000)⟩, ⟨areaIndex (2,3,8),false,(230117/500000)⟩,
   ⟨areaIndex (5,7,9),false,(6897/15625)⟩, ⟨areaIndex (3,4,7),false,(122459/250000)⟩, ⟨areaIndex (1,3,8),false,(524033/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(37801/250000)⟩, ⟨areaIndex (0,5,7),true,(36377/250000)⟩, ⟨areaIndex (3,8,9),true,(101213/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 311, 312, 316, 41, 10, 348],⟨areaIndex (0,7,8),true,(110183/1000000)⟩⟩, .regular ⟨.polynomial 28,[337, 18],⟨areaIndex (1,3,5),true,(29427/40000)⟩⟩,
   .regular ⟨.polynomial 29,[327, 21],⟨areaIndex (2,3,5),true,(724909/1000000)⟩⟩, .regular ⟨.polynomial 32,[364, 2, 328],⟨areaIndex (0,2,8),true,(296183/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[360, 5, 324],⟨areaIndex (0,3,5),true,(41869/125000)⟩⟩, .regular ⟨.polynomial 35,[350, 14, 336],⟨areaIndex (1,2,4),true,(84301/250000)⟩⟩,
   .regular ⟨.polynomial 36,[346, 342, 25],⟨areaIndex (1,3,8),true,(311059/1000000)⟩⟩, .regular ⟨.polynomial 68,[20, 337, 54],⟨areaIndex (2,3,4),true,(85533/200000)⟩⟩,
   .regular ⟨.polynomial 37,[339, 336, 26],⟨areaIndex (2,4,5),true,(34067/100000)⟩⟩, .regular ⟨.polynomial 38,[339, 23, 321],⟨areaIndex (2,4,9),true,(189221/500000)⟩⟩,
   .regular ⟨.polynomial 39,[338, 335, 27],⟨areaIndex (2,5,8),true,(12873/40000)⟩⟩, .regular ⟨.polynomial 69,[339, 26, 48],⟨areaIndex (2,5,9),true,(189073/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(189073/500000)⟩, ⟨areaIndex (2,5,8),true,(12873/40000)⟩, ⟨areaIndex (2,4,9),true,(189221/500000)⟩,
   ⟨areaIndex (2,4,5),true,(34067/100000)⟩, ⟨areaIndex (2,3,4),true,(85533/200000)⟩, ⟨areaIndex (1,3,8),true,(311059/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(84301/250000)⟩, ⟨areaIndex (0,3,5),true,(41869/125000)⟩, ⟨areaIndex (0,2,8),true,(296183/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(724909/1000000)⟩, ⟨areaIndex (1,3,5),true,(29427/40000)⟩, ⟨areaIndex (0,7,8),true,(110183/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 60,[332, 23, 323],⟨areaIndex (3,5,9),true,(287213/1000000)⟩⟩, .regular ⟨.polynomial 40,[327, 325, 29],⟨areaIndex (4,7,9),true,(79327/250000)⟩⟩,
   .regular ⟨.polynomial 43,[356, 350, 354, 14, 22],⟨areaIndex (1,4,7),true,(75859/500000)⟩⟩, .regular ⟨.polynomial 70,[7, 343, 12, 346, 36],⟨areaIndex (2,3,7),true,(93623/500000)⟩⟩,
   .regular ⟨.polynomial 71,[347, 4, 6, 344, 37],⟨areaIndex (2,7,9),true,(61457/500000)⟩⟩, .regular ⟨.polynomial 3,[40, 337, 10, 14, 321],⟨areaIndex (2,3,8),true,(48093/200000)⟩⟩,
   .regular ⟨.polynomial 45,[41, 5, 16, 351, 290],⟨areaIndex (1,3,9),true,(59189/500000)⟩⟩, .regular ⟨.polynomial 46,[361, 339, 12, 342, 323],⟨areaIndex (3,4,8),true,(47199/500000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 7, 1, 340, 324],⟨areaIndex (3,8,9),true,(20269/200000)⟩⟩, .regular ⟨.polynomial 48,[59, 344, 375, 363, 49],⟨areaIndex (1,4,5),true,(1841/15625)⟩⟩,
   .regular ⟨.polynomial 62,[364, 336, 7, 2, 29],⟨areaIndex (1,4,8),true,(161/1000)⟩⟩, .regular ⟨.polynomial 72,[363, 348, 359, 7, 27],⟨areaIndex (1,2,7),true,(93061/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(93061/1000000)⟩, ⟨areaIndex (1,4,8),true,(161/1000)⟩, ⟨areaIndex (1,4,5),true,(1841/15625)⟩,
   ⟨areaIndex (3,8,9),true,(20269/200000)⟩, ⟨areaIndex (3,4,8),true,(47199/500000)⟩, ⟨areaIndex (1,3,9),true,(59189/500000)⟩,
   ⟨areaIndex (2,3,8),true,(48093/200000)⟩, ⟨areaIndex (2,7,9),true,(61457/500000)⟩, ⟨areaIndex (2,3,7),true,(93623/500000)⟩,
   ⟨areaIndex (1,4,7),true,(75859/500000)⟩, ⟨areaIndex (4,7,9),true,(79327/250000)⟩, ⟨areaIndex (3,5,9),true,(287213/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 63,[364, 10, 9, 27, 31],⟨areaIndex (1,7,9),true,(100189/1000000)⟩⟩, .regular ⟨.polynomial 7,[22, 373, 12, 386, 358, 35, 300],⟨areaIndex (0,3,7),true,(149319/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[17, 374, 341, 387, 16, 36, 301],⟨areaIndex (0,4,7),true,(9769/62500)⟩⟩, .regular ⟨.polynomial 49,[25, 357, 347, 21, 20, 18, 47],⟨areaIndex (1,5,8),true,(312043/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[62, 348, 358, 23, 24, 351, 300],⟨areaIndex (0,4,8),true,(49863/500000)⟩⟩, .regular ⟨.polynomial 53,[7, 377, 383, 4, 394, 15, 35],⟨areaIndex (0,1,4),true,(56393/500000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 378, 384, 5, 395, 16, 306],⟨areaIndex (5,7,9),true,(32539/200000)⟩⟩, .regular ⟨.polynomial 13,[33, 5, 371],⟨areaIndex (0,1,3),true,(72769/200000)⟩⟩,
   .regular ⟨.polynomial 65,[34, 380, 7],⟨areaIndex (0,1,9),true,(62943/200000)⟩⟩, .regular ⟨.polynomial 54,[394, 6, 364],⟨areaIndex (0,2,4),true,(10697/31250)⟩⟩,
   .regular ⟨.polynomial 56,[10, 19, 365],⟨areaIndex (1,2,4),true,(337779/1000000)⟩⟩, .regular ⟨.polynomial 73,[11, 371, 360],⟨areaIndex (1,2,8),true,(279061/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(279061/1000000)⟩, ⟨areaIndex (1,2,4),true,(337779/1000000)⟩, ⟨areaIndex (0,2,4),true,(10697/31250)⟩,
   ⟨areaIndex (0,1,9),true,(62943/200000)⟩, ⟨areaIndex (0,1,3),true,(72769/200000)⟩, ⟨areaIndex (5,7,9),true,(32539/200000)⟩,
   ⟨areaIndex (0,1,4),true,(56393/500000)⟩, ⟨areaIndex (0,4,8),true,(49863/500000)⟩, ⟨areaIndex (1,5,8),true,(312043/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(9769/62500)⟩, ⟨areaIndex (0,3,7),true,(149319/1000000)⟩, ⟨areaIndex (1,7,9),true,(100189/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 17,[18, 366, 16],⟨areaIndex (2,3,4),true,(427863/1000000)⟩⟩, .regular ⟨.polynomial 20,[365, 20, 6],⟨areaIndex (2,5,9),true,(378609/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[358, 17, 349],⟨areaIndex (3,5,9),true,(57469/200000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (0,3,4),false,(127231/200000)⟩⟩,
   .regular ⟨.polynomial 22,[10],⟨areaIndex (1,3,4),false,(443607/500000)⟩⟩, .regular ⟨.polynomial 67,[32],⟨areaIndex (2,4,9),false,(65933/100000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(621391/1000000)⟩⟩, .support 58 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [8, 64] ⟨areaIndex (1,2,5),true,(37191/250000)⟩,
   .support 59 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 52] ⟨areaIndex (1,2,3),true,(136111/1000000)⟩, .regular ⟨.polynomial 25,[42],⟨areaIndex (3,4,5),false,(275091/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (2,4,5),false,(572137/1000000)⟩⟩, .regular ⟨.polynomial 26,[38],⟨areaIndex (2,3,4),false,(65933/100000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(65933/100000)⟩, ⟨areaIndex (2,4,5),false,(572137/1000000)⟩, ⟨areaIndex (3,4,5),false,(275091/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(136111/1000000)⟩, ⟨areaIndex (1,2,5),true,(37191/250000)⟩, ⟨areaIndex (4,5,9),false,(621391/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(65933/100000)⟩, ⟨areaIndex (1,3,4),false,(443607/500000)⟩, ⟨areaIndex (0,3,4),false,(127231/200000)⟩,
   ⟨areaIndex (3,5,9),true,(57469/200000)⟩, ⟨areaIndex (2,5,9),true,(378609/1000000)⟩, ⟨areaIndex (2,3,4),true,(427863/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[357, 23, 396, 50, 404, 41, 27],⟨areaIndex (3,7,8),true,(125129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[356, 32, 397, 410, 403, 40, 364],⟨areaIndex (4,5,7),true,(154673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[357, 33, 398, 411, 51, 39, 361],⟨areaIndex (5,7,8),true,(68029/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 31, 22, 407, 399, 54, 37],⟨areaIndex (7,8,9),true,(13143/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[11, 32, 29, 45, 395, 385, 42],⟨areaIndex (2,8,9),true,(48269/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[357, 373, 25, 46, 8, 50],⟨areaIndex (2,3,8),true,(240511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[358, 374, 26, 47, 10, 326],⟨areaIndex (2,5,8),false,(130727/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[359, 375, 27, 48, 36, 16],⟨areaIndex (3,8,9),true,(50693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[64, 7, 392, 396, 421, 51, 57],⟨areaIndex (0,5,7),true,(36467/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[65, 8, 393, 397, 399, 34],⟨areaIndex (1,4,7),true,(18967/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[330, 378, 47, 4, 13, 362],⟨areaIndex (1,3,8),false,(523351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[12, 9, 387, 390, 49, 21],⟨areaIndex (2,7,9),true,(123057/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(123057/1000000)⟩, ⟨areaIndex (1,3,8),false,(523351/1000000)⟩, ⟨areaIndex (1,4,7),true,(18967/125000)⟩,
   ⟨areaIndex (0,5,7),true,(36467/250000)⟩, ⟨areaIndex (3,8,9),true,(50693/500000)⟩, ⟨areaIndex (2,5,8),false,(130727/250000)⟩,
   ⟨areaIndex (2,3,8),true,(240511/1000000)⟩, ⟨areaIndex (2,8,9),true,(48269/250000)⟩, ⟨areaIndex (7,8,9),true,(13143/100000)⟩,
   ⟨areaIndex (5,7,8),true,(68029/500000)⟩, ⟨areaIndex (4,5,7),true,(154673/1000000)⟩, ⟨areaIndex (3,7,8),true,(125129/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 10, 388, 391, 12, 14],⟨areaIndex (3,4,7),false,(4897/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[14, 11, 389, 392, 336, 376],⟨areaIndex (5,7,9),false,(88251/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[20, 374, 9, 392, 14, 395],⟨areaIndex (2,3,8),false,(460213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[8, 12, 388, 391, 0, 383],⟨areaIndex (3,7,8),false,(139987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 13, 389, 392, 397, 25, 8],⟨areaIndex (3,7,9),true,(4033/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[340, 34, 5, 393, 432, 430, 32],⟨areaIndex (0,1,7),true,(60799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 380, 17, 46, 61, 420, 9],⟨areaIndex (0,5,8),true,(7457/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[6, 381, 18, 47, 409, 9],⟨areaIndex (1,4,8),true,(20131/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 379, 380, 384, 41, 11, 416],⟨areaIndex (0,7,8),true,(55193/500000)⟩⟩, .regular ⟨.polynomial 28,[405, 18],⟨areaIndex (1,3,5),true,(183977/250000)⟩⟩,
   .regular ⟨.polynomial 29,[395, 21],⟨areaIndex (2,3,5),true,(724979/1000000)⟩⟩, .regular ⟨.polynomial 32,[432, 2, 396],⟨areaIndex (0,2,8),true,(148193/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(148193/500000)⟩, ⟨areaIndex (2,3,5),true,(724979/1000000)⟩, ⟨areaIndex (1,3,5),true,(183977/250000)⟩,
   ⟨areaIndex (0,7,8),true,(55193/500000)⟩, ⟨areaIndex (1,4,8),true,(20131/125000)⟩, ⟨areaIndex (0,5,8),true,(7457/50000)⟩,
   ⟨areaIndex (0,1,7),true,(60799/500000)⟩, ⟨areaIndex (3,7,9),true,(4033/31250)⟩, ⟨areaIndex (3,7,8),false,(139987/500000)⟩,
   ⟨areaIndex (2,3,8),false,(460213/1000000)⟩, ⟨areaIndex (5,7,9),false,(88251/200000)⟩, ⟨areaIndex (3,4,7),false,(4897/10000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 34,[428, 5, 392],⟨areaIndex (0,3,5),true,(16757/50000)⟩⟩, .regular ⟨.polynomial 35,[49, 15, 404],⟨areaIndex (1,2,4),true,(337797/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[414, 410, 25],⟨areaIndex (1,3,8),true,(311129/1000000)⟩⟩, .regular ⟨.polynomial 68,[21, 405, 55],⟨areaIndex (2,3,4),true,(427909/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[407, 404, 26],⟨areaIndex (2,4,5),true,(340673/1000000)⟩⟩, .regular ⟨.polynomial 38,[407, 24, 389],⟨areaIndex (2,4,9),true,(94769/250000)⟩⟩,
   .regular ⟨.polynomial 39,[406, 403, 27],⟨areaIndex (2,5,8),true,(161029/500000)⟩⟩, .regular ⟨.polynomial 69,[407, 19, 48],⟨areaIndex (2,5,9),true,(5918/15625)⟩⟩,
   .regular ⟨.polynomial 60,[400, 24, 391],⟨areaIndex (3,5,9),true,(143693/500000)⟩⟩, .regular ⟨.polynomial 40,[395, 393, 29],⟨areaIndex (4,7,9),true,(31743/100000)⟩⟩,
   .regular ⟨.polynomial 43,[424, 418, 422, 14, 23],⟨areaIndex (1,4,7),true,(75971/500000)⟩⟩, .regular ⟨.polynomial 70,[7, 411, 12, 414, 36],⟨areaIndex (2,3,7),true,(937/5000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(937/5000)⟩, ⟨areaIndex (1,4,7),true,(75971/500000)⟩, ⟨areaIndex (4,7,9),true,(31743/100000)⟩,
   ⟨areaIndex (3,5,9),true,(143693/500000)⟩, ⟨areaIndex (2,5,9),true,(5918/15625)⟩, ⟨areaIndex (2,5,8),true,(161029/500000)⟩,
   ⟨areaIndex (2,4,9),true,(94769/250000)⟩, ⟨areaIndex (2,4,5),true,(340673/1000000)⟩, ⟨areaIndex (2,3,4),true,(427909/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(311129/1000000)⟩, ⟨areaIndex (1,2,4),true,(337797/1000000)⟩, ⟨areaIndex (0,3,5),true,(16757/50000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 71,[415, 4, 6, 412, 37],⟨areaIndex (2,7,9),true,(123183/1000000)⟩⟩, .regular ⟨.polynomial 3,[40, 405, 10, 14, 389],⟨areaIndex (2,3,8),true,(48117/200000)⟩⟩,
   .regular ⟨.polynomial 45,[41, 5, 16, 419, 358],⟨areaIndex (1,3,9),true,(14823/125000)⟩⟩, .regular ⟨.polynomial 46,[429, 407, 12, 410, 391],⟨areaIndex (3,4,8),true,(23601/250000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 7, 1, 408, 392],⟨areaIndex (3,8,9),true,(101439/1000000)⟩⟩, .regular ⟨.polynomial 48,[59, 412, 443, 431, 49],⟨areaIndex (1,4,5),true,(14743/125000)⟩⟩,
   .regular ⟨.polynomial 62,[432, 404, 7, 2, 29],⟨areaIndex (1,4,8),true,(16109/100000)⟩⟩, .regular ⟨.polynomial 72,[431, 416, 427, 7, 27],⟨areaIndex (1,2,7),true,(93141/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[432, 10, 9, 27, 31],⟨areaIndex (1,7,9),true,(50163/500000)⟩⟩, .regular ⟨.polynomial 7,[22, 441, 12, 454, 426, 36, 368],⟨areaIndex (0,3,7),true,(149397/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[17, 442, 409, 455, 16, 37, 369],⟨areaIndex (0,4,7),true,(78311/500000)⟩⟩, .regular ⟨.polynomial 49,[25, 425, 415, 21, 20, 18, 47],⟨areaIndex (1,5,8),true,(312207/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(312207/1000000)⟩, ⟨areaIndex (0,4,7),true,(78311/500000)⟩, ⟨areaIndex (0,3,7),true,(149397/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(50163/500000)⟩, ⟨areaIndex (1,2,7),true,(93141/1000000)⟩, ⟨areaIndex (1,4,8),true,(16109/100000)⟩,
   ⟨areaIndex (1,4,5),true,(14743/125000)⟩, ⟨areaIndex (3,8,9),true,(101439/1000000)⟩, ⟨areaIndex (3,4,8),true,(23601/250000)⟩,
   ⟨areaIndex (1,3,9),true,(14823/125000)⟩, ⟨areaIndex (2,3,8),true,(48117/200000)⟩, ⟨areaIndex (2,7,9),true,(123183/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 51,[62, 416, 426, 23, 24, 419, 368],⟨areaIndex (0,4,8),true,(24963/250000)⟩⟩, .regular ⟨.polynomial 53,[7, 445, 451, 4, 462, 15, 35],⟨areaIndex (0,1,4),true,(22581/200000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 446, 452, 5, 463, 16, 374],⟨areaIndex (5,7,9),true,(16281/100000)⟩⟩, .regular ⟨.polynomial 13,[33, 5, 439],⟨areaIndex (0,1,3),true,(72799/200000)⟩⟩,
   .regular ⟨.polynomial 65,[34, 448, 7],⟨areaIndex (0,1,9),true,(78731/250000)⟩⟩, .regular ⟨.polynomial 54,[462, 6, 432],⟨areaIndex (0,2,4),true,(171311/500000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 19, 433],⟨areaIndex (1,2,4),true,(338083/1000000)⟩⟩, .regular ⟨.polynomial 73,[11, 439, 428],⟨areaIndex (1,2,8),true,(279141/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[18, 434, 16],⟨areaIndex (2,3,4),true,(427989/1000000)⟩⟩, .regular ⟨.polynomial 20,[433, 20, 6],⟨areaIndex (2,5,9),true,(378993/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[426, 17, 417],⟨areaIndex (3,5,9),true,(287439/1000000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (0,3,4),false,(127201/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(127201/200000)⟩, ⟨areaIndex (3,5,9),true,(287439/1000000)⟩, ⟨areaIndex (2,5,9),true,(378993/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(427989/1000000)⟩, ⟨areaIndex (1,2,8),true,(279141/1000000)⟩, ⟨areaIndex (1,2,4),true,(338083/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(171311/500000)⟩, ⟨areaIndex (0,1,9),true,(78731/250000)⟩, ⟨areaIndex (0,1,3),true,(72799/200000)⟩,
   ⟨areaIndex (5,7,9),true,(16281/100000)⟩, ⟨areaIndex (0,1,4),true,(22581/200000)⟩, ⟨areaIndex (0,4,8),true,(24963/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 22,[10],⟨areaIndex (1,3,4),false,(177419/200000)⟩⟩, .regular ⟨.polynomial 67,[32],⟨areaIndex (2,4,9),false,(659327/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(621007/1000000)⟩⟩, .support 58 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [8, 64] ⟨areaIndex (1,2,5),true,(74501/500000)⟩,
   .support 59 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 53] ⟨areaIndex (1,2,3),true,(8521/62500)⟩, .regular ⟨.polynomial 25,[42],⟨areaIndex (3,4,5),false,(275021/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (2,4,5),false,(572011/1000000)⟩⟩, .regular ⟨.polynomial 26,[38],⟨areaIndex (2,3,4),false,(659327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[425, 23, 464, 50, 472, 41, 27],⟨areaIndex (3,7,8),true,(125157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[424, 32, 465, 478, 471, 40, 432],⟨areaIndex (4,5,7),true,(77337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[425, 33, 466, 479, 51, 39, 429],⟨areaIndex (5,7,8),true,(2723/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 31, 22, 475, 467, 54, 37],⟨areaIndex (7,8,9),true,(65739/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(65739/500000)⟩, ⟨areaIndex (5,7,8),true,(2723/20000)⟩, ⟨areaIndex (4,5,7),true,(77337/500000)⟩,
   ⟨areaIndex (3,7,8),true,(125157/1000000)⟩, ⟨areaIndex (2,3,4),false,(659327/1000000)⟩, ⟨areaIndex (2,4,5),false,(572011/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(275021/1000000)⟩, ⟨areaIndex (1,2,3),true,(8521/62500)⟩, ⟨areaIndex (1,2,5),true,(74501/500000)⟩,
   ⟨areaIndex (4,5,9),false,(621007/1000000)⟩, ⟨areaIndex (2,4,9),false,(659327/1000000)⟩, ⟨areaIndex (1,3,4),false,(177419/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[11, 32, 29, 45, 463, 453, 42],⟨areaIndex (2,8,9),true,(96667/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[425, 441, 25, 46, 8, 50],⟨areaIndex (2,3,8),true,(120303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[426, 442, 26, 47, 10, 394],⟨areaIndex (2,5,8),false,(261411/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[427, 443, 27, 48, 36, 16],⟨areaIndex (3,8,9),true,(6341/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[65, 7, 460, 464, 489, 51, 57],⟨areaIndex (0,5,7),true,(36501/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[66, 8, 461, 465, 467, 34],⟨areaIndex (1,4,7),true,(3039/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[398, 446, 47, 4, 13, 430],⟨areaIndex (1,3,8),false,(523073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[12, 9, 455, 458, 49, 21],⟨areaIndex (2,7,9),true,(493/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 10, 456, 459, 12, 14],⟨areaIndex (3,4,7),false,(489649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[14, 11, 457, 460, 404, 444],⟨areaIndex (5,7,9),false,(441193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[20, 442, 9, 460, 14, 463],⟨areaIndex (2,3,8),false,(46021/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[8, 12, 456, 459, 0, 451],⟨areaIndex (3,7,8),false,(279943/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(279943/1000000)⟩, ⟨areaIndex (2,3,8),false,(46021/100000)⟩, ⟨areaIndex (5,7,9),false,(441193/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(489649/1000000)⟩, ⟨areaIndex (2,7,9),true,(493/4000)⟩, ⟨areaIndex (1,3,8),false,(523073/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(3039/20000)⟩, ⟨areaIndex (0,5,7),true,(36501/250000)⟩, ⟨areaIndex (3,8,9),true,(6341/62500)⟩,
   ⟨areaIndex (2,5,8),false,(261411/500000)⟩, ⟨areaIndex (2,3,8),true,(120303/500000)⟩, ⟨areaIndex (2,8,9),true,(96667/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 13, 457, 460, 465, 25, 8],⟨areaIndex (3,7,9),true,(129091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[408, 34, 5, 461, 500, 498, 32],⟨areaIndex (0,1,7),true,(973/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 448, 17, 46, 61, 488, 9],⟨areaIndex (0,5,8),true,(149209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[6, 449, 18, 47, 477, 9],⟨areaIndex (1,4,8),true,(40277/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 447, 448, 452, 41, 11, 484],⟨areaIndex (0,7,8),true,(22093/200000)⟩⟩, .regular ⟨.polynomial 28,[473, 18],⟨areaIndex (1,3,5),true,(92/125)⟩⟩,
   .regular ⟨.polynomial 29,[463, 21],⟨areaIndex (2,3,5),true,(725007/1000000)⟩⟩, .regular ⟨.polynomial 32,[500, 2, 464],⟨areaIndex (0,2,8),true,(59293/200000)⟩⟩,
   .regular ⟨.polynomial 34,[496, 5, 460],⟨areaIndex (0,3,5),true,(335209/1000000)⟩⟩, .regular ⟨.polynomial 35,[49, 15, 472],⟨areaIndex (1,2,4),true,(338091/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[482, 478, 25],⟨areaIndex (1,3,8),true,(311157/1000000)⟩⟩, .regular ⟨.polynomial 68,[21, 473, 55],⟨areaIndex (2,3,4),true,(42801/100000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(42801/100000)⟩, ⟨areaIndex (1,3,8),true,(311157/1000000)⟩, ⟨areaIndex (1,2,4),true,(338091/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(335209/1000000)⟩, ⟨areaIndex (0,2,8),true,(59293/200000)⟩, ⟨areaIndex (2,3,5),true,(725007/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(92/125)⟩, ⟨areaIndex (0,7,8),true,(22093/200000)⟩, ⟨areaIndex (1,4,8),true,(40277/250000)⟩,
   ⟨areaIndex (0,5,8),true,(149209/1000000)⟩, ⟨areaIndex (0,1,7),true,(973/8000)⟩, ⟨areaIndex (3,7,9),true,(129091/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 37,[475, 472, 26],⟨areaIndex (2,4,5),true,(170337/500000)⟩⟩, .regular ⟨.polynomial 38,[475, 24, 457],⟨areaIndex (2,4,9),true,(189667/500000)⟩⟩,
   .regular ⟨.polynomial 39,[474, 471, 27],⟨areaIndex (2,5,8),true,(6443/20000)⟩⟩, .regular ⟨.polynomial 69,[475, 19, 48],⟨areaIndex (2,5,9),true,(18953/50000)⟩⟩,
   .regular ⟨.polynomial 60,[468, 24, 459],⟨areaIndex (3,5,9),true,(8983/31250)⟩⟩, .regular ⟨.polynomial 40,[463, 461, 29],⟨areaIndex (4,7,9),true,(158739/500000)⟩⟩,
   .regular ⟨.polynomial 43,[492, 486, 490, 14, 23],⟨areaIndex (1,4,7),true,(76017/500000)⟩⟩, .regular ⟨.polynomial 70,[7, 479, 12, 482, 36],⟨areaIndex (2,3,7),true,(93731/500000)⟩⟩,
   .regular ⟨.polynomial 71,[483, 4, 6, 480, 37],⟨areaIndex (2,7,9),true,(61651/500000)⟩⟩, .regular ⟨.polynomial 3,[40, 473, 10, 14, 457],⟨areaIndex (2,3,8),true,(48127/200000)⟩⟩,
   .regular ⟨.polynomial 45,[41, 5, 16, 487, 426],⟨areaIndex (1,3,9),true,(4747/40000)⟩⟩, .regular ⟨.polynomial 46,[497, 475, 12, 478, 459],⟨areaIndex (3,4,8),true,(94407/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(94407/1000000)⟩, ⟨areaIndex (1,3,9),true,(4747/40000)⟩, ⟨areaIndex (2,3,8),true,(48127/200000)⟩,
   ⟨areaIndex (2,7,9),true,(61651/500000)⟩, ⟨areaIndex (2,3,7),true,(93731/500000)⟩, ⟨areaIndex (1,4,7),true,(76017/500000)⟩,
   ⟨areaIndex (4,7,9),true,(158739/500000)⟩, ⟨areaIndex (3,5,9),true,(8983/31250)⟩, ⟨areaIndex (2,5,9),true,(18953/50000)⟩,
   ⟨areaIndex (2,5,8),true,(6443/20000)⟩, ⟨areaIndex (2,4,9),true,(189667/500000)⟩, ⟨areaIndex (2,4,5),true,(170337/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 47,[13, 7, 1, 476, 460],⟨areaIndex (3,8,9),true,(50739/500000)⟩⟩, .regular ⟨.polynomial 48,[59, 480, 511, 499, 49],⟨areaIndex (1,4,5),true,(117989/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[500, 472, 7, 2, 29],⟨areaIndex (1,4,8),true,(1289/8000)⟩⟩, .regular ⟨.polynomial 72,[499, 484, 495, 7, 27],⟨areaIndex (1,2,7),true,(23293/250000)⟩⟩,
   .regular ⟨.polynomial 63,[500, 10, 9, 27, 31],⟨areaIndex (1,7,9),true,(100381/1000000)⟩⟩, .regular ⟨.polynomial 7,[22, 509, 12, 522, 494, 36, 436],⟨areaIndex (0,3,7),true,(149427/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[17, 510, 477, 523, 16, 37, 437],⟨areaIndex (0,4,7),true,(78373/500000)⟩⟩, .regular ⟨.polynomial 49,[25, 493, 483, 21, 20, 18, 47],⟨areaIndex (1,5,8),true,(156139/500000)⟩⟩,
   .regular ⟨.polynomial 51,[62, 484, 494, 23, 24, 487, 436],⟨areaIndex (0,4,8),true,(999/10000)⟩⟩, .regular ⟨.polynomial 53,[7, 513, 519, 4, 530, 15, 35],⟨areaIndex (0,1,4),true,(14119/125000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 514, 520, 5, 531, 16, 442],⟨areaIndex (5,7,9),true,(32571/200000)⟩⟩, .regular ⟨.polynomial 13,[33, 5, 507],⟨areaIndex (0,1,3),true,(91013/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(91013/250000)⟩, ⟨areaIndex (5,7,9),true,(32571/200000)⟩, ⟨areaIndex (0,1,4),true,(14119/125000)⟩,
   ⟨areaIndex (0,4,8),true,(999/10000)⟩, ⟨areaIndex (1,5,8),true,(156139/500000)⟩, ⟨areaIndex (0,4,7),true,(78373/500000)⟩,
   ⟨areaIndex (0,3,7),true,(149427/1000000)⟩, ⟨areaIndex (1,7,9),true,(100381/1000000)⟩, ⟨areaIndex (1,2,7),true,(23293/250000)⟩,
   ⟨areaIndex (1,4,8),true,(1289/8000)⟩, ⟨areaIndex (1,4,5),true,(117989/1000000)⟩, ⟨areaIndex (3,8,9),true,(50739/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 65,[34, 516, 7],⟨areaIndex (0,1,9),true,(157503/500000)⟩⟩, .regular ⟨.polynomial 54,[530, 6, 500],⟨areaIndex (0,2,4),true,(171373/500000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 19, 501],⟨areaIndex (1,2,4),true,(169103/500000)⟩⟩, .regular ⟨.polynomial 73,[11, 507, 496],⟨areaIndex (1,2,8),true,(69793/250000)⟩⟩,
   .regular ⟨.polynomial 17,[18, 502, 16],⟨areaIndex (2,3,4),true,(214021/500000)⟩⟩, .regular ⟨.polynomial 20,[501, 20, 6],⟨areaIndex (2,5,9),true,(379157/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[494, 17, 485],⟨areaIndex (3,5,9),true,(143739/500000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (0,3,4),false,(158987/250000)⟩⟩,
   .regular ⟨.polynomial 22,[10],⟨areaIndex (1,3,4),false,(110881/125000)⟩⟩, .regular ⟨.polynomial 67,[32],⟨areaIndex (2,4,9),false,(329663/500000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(620843/1000000)⟩⟩, .support 58 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [8, 64] ⟨areaIndex (1,2,5),true,(149097/1000000)⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(149097/1000000)⟩, ⟨areaIndex (4,5,9),false,(620843/1000000)⟩, ⟨areaIndex (2,4,9),false,(329663/500000)⟩,
   ⟨areaIndex (1,3,4),false,(110881/125000)⟩, ⟨areaIndex (0,3,4),false,(158987/250000)⟩, ⟨areaIndex (3,5,9),true,(143739/500000)⟩,
   ⟨areaIndex (2,5,9),true,(379157/1000000)⟩, ⟨areaIndex (2,3,4),true,(214021/500000)⟩, ⟨areaIndex (1,2,8),true,(69793/250000)⟩,
   ⟨areaIndex (1,2,4),true,(169103/500000)⟩, ⟨areaIndex (0,2,4),true,(171373/500000)⟩, ⟨areaIndex (0,1,9),true,(157503/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.support 59 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 53] ⟨areaIndex (1,2,3),true,(136427/1000000)⟩, .regular ⟨.polynomial 25,[42],⟨areaIndex (3,4,5),false,(274993/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (2,4,5),false,(285979/500000)⟩⟩, .regular ⟨.polynomial 26,[38],⟨areaIndex (2,3,4),false,(329663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[493, 23, 532, 50, 540, 41, 27],⟨areaIndex (3,7,8),true,(7823/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[492, 32, 533, 546, 50, 38, 496],⟨areaIndex (5,7,8),true,(68093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 30, 21, 542, 534, 53, 36],⟨areaIndex (7,8,9),true,(16437/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[10, 31, 28, 44, 530, 520, 41],⟨areaIndex (2,8,9),true,(193439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[492, 508, 24, 45, 7, 49],⟨areaIndex (2,3,8),true,(60161/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[493, 509, 25, 46, 9, 461],⟨areaIndex (2,5,8),false,(522787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[494, 510, 26, 47, 35, 15],⟨areaIndex (3,8,9),true,(20297/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[64, 6, 527, 531, 556, 50, 56],⟨areaIndex (0,5,7),true,(146057/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(146057/1000000)⟩, ⟨areaIndex (3,8,9),true,(20297/200000)⟩, ⟨areaIndex (2,5,8),false,(522787/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(60161/250000)⟩, ⟨areaIndex (2,8,9),true,(193439/1000000)⟩, ⟨areaIndex (7,8,9),true,(16437/125000)⟩,
   ⟨areaIndex (5,7,8),true,(68093/500000)⟩, ⟨areaIndex (3,7,8),true,(7823/62500)⟩, ⟨areaIndex (2,3,4),false,(329663/500000)⟩,
   ⟨areaIndex (2,4,5),false,(285979/500000)⟩, ⟨areaIndex (3,4,5),false,(274993/1000000)⟩, ⟨areaIndex (1,2,3),true,(136427/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[65, 7, 528, 532, 534, 33],⟨areaIndex (1,4,7),true,(152037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[465, 513, 46, 4, 12, 497],⟨areaIndex (1,3,8),false,(130741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[11, 76, 522, 525, 48, 20],⟨areaIndex (2,7,9),true,(12333/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 77, 523, 526, 11, 13],⟨areaIndex (3,4,7),false,(122407/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[18, 508, 8, 526, 12, 529],⟨areaIndex (2,3,8),false,(460209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[7, 11, 522, 525, 0, 517],⟨areaIndex (3,7,8),false,(27993/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 12, 523, 526, 531, 23, 7],⟨areaIndex (3,7,9),true,(25821/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[474, 32, 4, 527, 566, 564, 30],⟨areaIndex (0,1,7),true,(30409/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 514, 15, 44, 59, 554, 8],⟨areaIndex (0,5,8),true,(29847/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[5, 515, 16, 45, 543, 8],⟨areaIndex (1,4,8),true,(161133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 513, 514, 518, 39, 10, 550],⟨areaIndex (0,7,8),true,(3453/31250)⟩⟩, .regular ⟨.polynomial 28,[539, 17],⟨areaIndex (1,3,5),true,(184009/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(184009/250000)⟩, ⟨areaIndex (0,7,8),true,(3453/31250)⟩, ⟨areaIndex (1,4,8),true,(161133/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(29847/200000)⟩, ⟨areaIndex (0,1,7),true,(30409/250000)⟩, ⟨areaIndex (3,7,9),true,(25821/200000)⟩,
   ⟨areaIndex (3,7,8),false,(27993/100000)⟩, ⟨areaIndex (2,3,8),false,(460209/1000000)⟩, ⟨areaIndex (3,4,7),false,(122407/250000)⟩,
   ⟨areaIndex (2,7,9),true,(12333/100000)⟩, ⟨areaIndex (1,3,8),false,(130741/250000)⟩, ⟨areaIndex (1,4,7),true,(152037/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 29,[529, 19],⟨areaIndex (2,3,5),true,(362509/500000)⟩⟩, .regular ⟨.polynomial 32,[566, 2, 530],⟨areaIndex (0,2,8),true,(18531/62500)⟩⟩,
   .regular ⟨.polynomial 34,[562, 5, 526],⟨areaIndex (0,3,5),true,(67047/200000)⟩⟩, .regular ⟨.polynomial 35,[47, 14, 538],⟨areaIndex (1,2,4),true,(338209/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[548, 544, 23],⟨areaIndex (1,3,8),true,(4862/15625)⟩⟩, .regular ⟨.polynomial 68,[20, 539, 53],⟨areaIndex (2,3,4),true,(428051/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[540, 22, 522],⟨areaIndex (2,4,9),true,(379439/1000000)⟩⟩, .regular ⟨.polynomial 39,[539, 536, 25],⟨areaIndex (2,5,8),true,(161093/500000)⟩⟩,
   .regular ⟨.polynomial 69,[540, 17, 45],⟨areaIndex (2,5,9),true,(75837/200000)⟩⟩, .regular ⟨.polynomial 60,[533, 22, 524],⟨areaIndex (3,5,9),true,(57497/200000)⟩⟩,
   .regular ⟨.polynomial 40,[528, 526, 27],⟨areaIndex (4,7,9),true,(39687/125000)⟩⟩, .regular ⟨.polynomial 43,[557, 551, 555, 13, 21],⟨areaIndex (1,4,7),true,(15207/100000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(15207/100000)⟩, ⟨areaIndex (4,7,9),true,(39687/125000)⟩, ⟨areaIndex (3,5,9),true,(57497/200000)⟩,
   ⟨areaIndex (2,5,9),true,(75837/200000)⟩, ⟨areaIndex (2,5,8),true,(161093/500000)⟩, ⟨areaIndex (2,4,9),true,(379439/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(428051/1000000)⟩, ⟨areaIndex (1,3,8),true,(4862/15625)⟩, ⟨areaIndex (1,2,4),true,(338209/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(67047/200000)⟩, ⟨areaIndex (0,2,8),true,(18531/62500)⟩, ⟨areaIndex (2,3,5),true,(362509/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 70,[6, 544, 11, 547, 33],⟨areaIndex (2,3,7),true,(5859/31250)⟩⟩, .regular ⟨.polynomial 71,[548, 4, 6, 545, 34],⟨areaIndex (2,7,9),true,(123351/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[37, 538, 9, 13, 522],⟨areaIndex (2,3,8),true,(48131/200000)⟩⟩, .regular ⟨.polynomial 45,[38, 5, 15, 552, 491],⟨areaIndex (1,3,9),true,(14839/125000)⟩⟩,
   .regular ⟨.polynomial 46,[562, 540, 11, 543, 524],⟨areaIndex (3,4,8),true,(11801/125000)⟩⟩, .regular ⟨.polynomial 47,[12, 7, 1, 541, 525],⟨areaIndex (3,8,9),true,(101493/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[56, 545, 576, 564, 46],⟨areaIndex (1,4,5),true,(118007/1000000)⟩⟩, .regular ⟨.polynomial 62,[565, 537, 7, 2, 27],⟨areaIndex (1,4,8),true,(161139/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[564, 549, 560, 7, 26],⟨areaIndex (1,2,7),true,(18637/200000)⟩⟩, .regular ⟨.polynomial 63,[565, 10, 9, 26, 29],⟨areaIndex (1,7,9),true,(100403/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[21, 574, 12, 587, 559, 34, 501],⟨areaIndex (0,3,7),true,(149439/1000000)⟩⟩, .regular ⟨.polynomial 49,[23, 557, 547, 19, 18, 82, 43],⟨areaIndex (1,5,8),true,(156153/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(156153/500000)⟩, ⟨areaIndex (0,3,7),true,(149439/1000000)⟩, ⟨areaIndex (1,7,9),true,(100403/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(18637/200000)⟩, ⟨areaIndex (1,4,8),true,(161139/1000000)⟩, ⟨areaIndex (1,4,5),true,(118007/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(101493/1000000)⟩, ⟨areaIndex (3,4,8),true,(11801/125000)⟩, ⟨areaIndex (1,3,9),true,(14839/125000)⟩,
   ⟨areaIndex (2,3,8),true,(48131/200000)⟩, ⟨areaIndex (2,7,9),true,(123351/1000000)⟩, ⟨areaIndex (2,3,7),true,(5859/31250)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 51,[58, 548, 558, 21, 22, 551, 500],⟨areaIndex (0,4,8),true,(49959/500000)⟩⟩, .regular ⟨.polynomial 53,[6, 577, 583, 3, 594, 14, 505],⟨areaIndex (5,7,9),true,(162873/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[30, 3, 570],⟨areaIndex (0,1,3),true,(14563/40000)⟩⟩, .regular ⟨.polynomial 65,[31, 579, 5],⟨areaIndex (0,1,9),true,(315039/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[7, 16, 563],⟨areaIndex (1,2,4),true,(67651/200000)⟩⟩, .regular ⟨.polynomial 73,[8, 569, 558],⟨areaIndex (1,2,8),true,(55837/200000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 564, 13],⟨areaIndex (2,3,4),true,(428063/1000000)⟩⟩, .regular ⟨.polynomial 20,[563, 17, 5],⟨areaIndex (2,5,9),true,(47403/125000)⟩⟩,
   .regular ⟨.polynomial 57,[556, 14, 547],⟨areaIndex (3,5,9),true,(287493/1000000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (0,3,4),false,(25437/40000)⟩⟩,
   .support 58 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 55] ⟨areaIndex (1,2,5),true,(149137/1000000)⟩, .support 59 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [5, 45] ⟨areaIndex (1,2,3),true,(136463/1000000)⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(136463/1000000)⟩, ⟨areaIndex (1,2,5),true,(149137/1000000)⟩, ⟨areaIndex (0,3,4),false,(25437/40000)⟩,
   ⟨areaIndex (3,5,9),true,(287493/1000000)⟩, ⟨areaIndex (2,5,9),true,(47403/125000)⟩, ⟨areaIndex (2,3,4),true,(428063/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(55837/200000)⟩, ⟨areaIndex (1,2,4),true,(67651/200000)⟩, ⟨areaIndex (0,1,9),true,(315039/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(14563/40000)⟩, ⟨areaIndex (5,7,9),true,(162873/1000000)⟩, ⟨areaIndex (0,4,8),true,(49959/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 25,[35],⟨areaIndex (3,4,5),false,(137491/500000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,4,5),false,(571937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[551, 16, 590, 42, 598, 33, 20],⟨areaIndex (3,7,8),true,(31293/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[550, 25, 591, 604, 42, 31, 554],⟨areaIndex (5,7,8),true,(681/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[6, 23, 15, 600, 592, 45, 29],⟨areaIndex (7,8,9),true,(8219/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[549, 565, 17, 36, 5, 40],⟨areaIndex (2,3,8),true,(240659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[550, 566, 18, 37, 7, 518],⟨areaIndex (2,5,8),false,(261387/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[551, 567, 19, 38, 27, 10],⟨areaIndex (3,8,9),true,(12687/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[54, 5, 584, 588, 613, 41, 47],⟨areaIndex (0,5,7),true,(146077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[55, 6, 585, 589, 591, 25],⟨areaIndex (1,4,7),true,(152071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[522, 570, 38, 4, 10, 554],⟨areaIndex (1,3,8),false,(522921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[9, 133, 579, 582, 40, 15],⟨areaIndex (2,7,9),true,(61681/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(61681/500000)⟩, ⟨areaIndex (1,3,8),false,(522921/1000000)⟩, ⟨areaIndex (1,4,7),true,(152071/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(146077/1000000)⟩, ⟨areaIndex (3,8,9),true,(12687/125000)⟩, ⟨areaIndex (2,5,8),false,(261387/500000)⟩,
   ⟨areaIndex (2,3,8),true,(240659/1000000)⟩, ⟨areaIndex (7,8,9),true,(8219/62500)⟩, ⟨areaIndex (5,7,8),true,(681/5000)⟩,
   ⟨areaIndex (3,7,8),true,(31293/250000)⟩, ⟨areaIndex (2,4,5),false,(571937/1000000)⟩, ⟨areaIndex (3,4,5),false,(137491/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 134, 580, 583, 68, 11],⟨areaIndex (3,4,7),false,(24481/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[6, 9, 578, 581, 56, 573],⟨areaIndex (3,7,8),false,(11197/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 10, 579, 582, 587, 17, 6],⟨areaIndex (3,7,9),true,(129111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[530, 25, 3, 583, 622, 620, 23],⟨areaIndex (0,1,7),true,(3041/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 570, 13, 35, 49, 610, 7],⟨areaIndex (0,5,8),true,(29849/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 571, 14, 36, 599, 7],⟨areaIndex (1,4,8),true,(80571/500000)⟩⟩,
   .regular ⟨.polynomial 28,[594, 14],⟨areaIndex (1,3,5),true,(14721/20000)⟩⟩, .regular ⟨.polynomial 29,[584, 16],⟨areaIndex (2,3,5),true,(362511/500000)⟩⟩,
   .regular ⟨.polynomial 34,[616, 3, 580],⟨areaIndex (0,3,5),true,(67049/200000)⟩⟩, .regular ⟨.polynomial 36,[601, 597, 18],⟨areaIndex (1,3,8),true,(77793/250000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 592, 41],⟨areaIndex (2,3,4),true,(428067/1000000)⟩⟩, .regular ⟨.polynomial 39,[591, 588, 19],⟨areaIndex (2,5,8),true,(1611/5000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(1611/5000)⟩, ⟨areaIndex (2,3,4),true,(428067/1000000)⟩, ⟨areaIndex (1,3,8),true,(77793/250000)⟩,
   ⟨areaIndex (0,3,5),true,(67049/200000)⟩, ⟨areaIndex (2,3,5),true,(362511/500000)⟩, ⟨areaIndex (1,3,5),true,(14721/20000)⟩,
   ⟨areaIndex (1,4,8),true,(80571/500000)⟩, ⟨areaIndex (0,5,8),true,(29849/200000)⟩, ⟨areaIndex (0,1,7),true,(3041/25000)⟩,
   ⟨areaIndex (3,7,9),true,(129111/1000000)⟩, ⟨areaIndex (3,7,8),false,(11197/40000)⟩, ⟨areaIndex (3,4,7),false,(24481/50000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 60,[584, 16, 575],⟨areaIndex (3,5,9),true,(35937/125000)⟩⟩, .regular ⟨.polynomial 40,[579, 577, 20],⟨areaIndex (4,7,9),true,(4961/15625)⟩⟩,
   .regular ⟨.polynomial 43,[608, 602, 606, 8, 15],⟨areaIndex (1,4,7),true,(38021/250000)⟩⟩, .regular ⟨.polynomial 70,[4, 595, 7, 598, 25],⟨areaIndex (2,3,7),true,(93749/500000)⟩⟩,
   .regular ⟨.polynomial 3,[28, 588, 6, 8, 572],⟨areaIndex (2,3,8),true,(240663/1000000)⟩⟩, .regular ⟨.polynomial 45,[29, 4, 10, 602, 541],⟨areaIndex (1,3,9),true,(59363/500000)⟩⟩,
   .regular ⟨.polynomial 46,[612, 590, 8, 593, 574],⟨areaIndex (3,4,8),true,(94409/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 6, 1, 591, 575],⟨areaIndex (3,8,9),true,(101499/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[614, 586, 5, 1, 19],⟨areaIndex (1,4,8),true,(32229/200000)⟩⟩, .regular ⟨.polynomial 72,[613, 598, 609, 5, 19],⟨areaIndex (1,2,7),true,(9319/100000)⟩⟩,
   .regular ⟨.polynomial 63,[614, 8, 7, 19, 21],⟨areaIndex (1,7,9),true,(100411/1000000)⟩⟩, .regular ⟨.polynomial 74,[15, 611, 595, 1, 11, 615, 78],⟨areaIndex (1,5,7),true,(28807/125000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(28807/125000)⟩, ⟨areaIndex (1,7,9),true,(100411/1000000)⟩, ⟨areaIndex (1,2,7),true,(9319/100000)⟩,
   ⟨areaIndex (1,4,8),true,(32229/200000)⟩, ⟨areaIndex (3,8,9),true,(101499/1000000)⟩, ⟨areaIndex (3,4,8),true,(94409/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(59363/500000)⟩, ⟨areaIndex (2,3,8),true,(240663/1000000)⟩, ⟨areaIndex (2,3,7),true,(93749/500000)⟩,
   ⟨areaIndex (1,4,7),true,(38021/250000)⟩, ⟨areaIndex (4,7,9),true,(4961/15625)⟩, ⟨areaIndex (3,5,9),true,(35937/125000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 56,[2, 9, 607],⟨areaIndex (1,2,4),true,(169137/500000)⟩⟩, .regular ⟨.polynomial 73,[3, 613, 602],⟨areaIndex (1,2,8),true,(27919/100000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 608, 7],⟨areaIndex (2,3,4),true,(53509/125000)⟩⟩, .regular ⟨.polynomial 57,[599, 7, 590],⟨areaIndex (3,5,9),true,(287499/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[20],⟨areaIndex (3,4,5),false,(137489/500000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (2,4,5),false,(71491/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[591, 7, 630, 26, 638, 20, 10],⟨areaIndex (3,7,8),true,(62587/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[32, 0, 619, 623, 625, 10],⟨areaIndex (1,4,7),true,(30417/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[2, 166, 612, 615, 5, 24],⟨areaIndex (2,3,7),true,(93751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[3, 167, 613, 616, 101, 4],⟨areaIndex (3,4,7),false,(489617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[0, 600, 3, 15, 628, 2],⟨areaIndex (1,4,8),true,(80573/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(80573/500000)⟩, ⟨areaIndex (3,4,7),false,(489617/1000000)⟩, ⟨areaIndex (2,3,7),true,(93751/500000)⟩,
   ⟨areaIndex (1,4,7),true,(30417/200000)⟩, ⟨areaIndex (3,7,8),true,(62587/500000)⟩, ⟨areaIndex (2,4,5),false,(71491/125000)⟩,
   ⟨areaIndex (3,4,5),false,(137489/500000)⟩, ⟨areaIndex (3,5,9),true,(287499/1000000)⟩, ⟨areaIndex (2,3,4),true,(53509/125000)⟩,
   ⟨areaIndex (1,2,8),true,(27919/100000)⟩, ⟨areaIndex (1,2,4),true,(169137/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(67049/200000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(169137/500000)⟩,
   ⟨areaIndex (1,2,7),true,(9319/100000)⟩, ⟨areaIndex (1,2,8),true,(27919/100000)⟩, ⟨areaIndex (1,3,5),true,(14721/20000)⟩,
   ⟨areaIndex (1,4,8),true,(80573/500000)⟩, ⟨areaIndex (1,5,7),true,(28807/125000)⟩, ⟨areaIndex (2,3,7),true,(93751/500000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(287499/1000000)⟩]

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
  have hsub : exported.all (state48.contains) = true := by decide +kernel
  intro e he
  exact hb49 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpppmStage1
