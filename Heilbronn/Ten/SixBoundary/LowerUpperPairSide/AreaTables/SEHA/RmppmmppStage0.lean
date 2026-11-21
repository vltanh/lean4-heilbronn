module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(30869/50000)), ((21139/200000),(201211/500000)), ((238139/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((79249/250000),(88007/100000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((460459/1000000),(881851/1000000)), ((193481/1000000),(683183/1000000)), ((21133/200000),(126199/200000)), ((331203/1000000),(856579/1000000)), ((71/100),(1)), ((119863/1000000),(116797/200000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(367036025841/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(80186120783/100000000000)⟩, ⟨areaIndex (2,4,9),false,(61674029877/100000000000)⟩,
   ⟨areaIndex (2,4,5),false,(880663666073/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(477853073/500000000)⟩, ⟨areaIndex (1,5,9),false,(38241171783/40000000000)⟩,
   ⟨areaIndex (1,4,5),false,(88007/100000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(77458216959/100000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(60147469619/100000000000)⟩, ⟨areaIndex (0,1,9),false,(24554012619/40000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(6593754547/50000000000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(9448511971/25000000000)⟩, ⟨areaIndex (0,2,3),true,(87857102761/250000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (367036025841/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (80186120783/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (61674029877/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (880663666073/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (477853073/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (38241171783/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (88007/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (77458216959/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (60147469619/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (24554012619/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (6593754547/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (9448511971/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (87857102761/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (131022171763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,5,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,0,2,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 3 2 5 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 3 2 7 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 4 2 5 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 8 1 2 3 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 8 2 3 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 3 0 4 5 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 3 5 7 8 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 5 0 3 8 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 7 0 3 4 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 3 4 2 5 8 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 3 7 2 5 8 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 5 8 1 2 3 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 5 9 0 1 3 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 9 0 1 3 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 5 9 0 1 4 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 9 0 2 4 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 8 0 2 5 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 9 1 3 5 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 2 3 5 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,5,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (1,2,3,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,4,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,4,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,4,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,5,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (2,5,8,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (4,7,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (5,7,8,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((1),[(3,8,9),(5,8,9)]), ((-1023/1000),[(3,8,9)]), ((1023/1000),[(3,5,9)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 3) (c := 4) (d := 5) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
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
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hbox hs,
   clause48_holds S hbox hs,
   clause49_holds S hs,
   clause50_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 17],⟨areaIndex (2,7,8),false,(50503/250000)⟩⟩, .regular ⟨.polynomial 1,[5, 37, 32],⟨areaIndex (3,5,8),false,(583707/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 33, 20],⟨areaIndex (2,8,9),false,(214931/500000)⟩⟩, .regular ⟨.polynomial 2,[4, 34, 32],⟨areaIndex (5,8,9),false,(307931/500000)⟩⟩,
   .regular ⟨.polynomial 3,[65, 50, 62, 56, 20],⟨areaIndex (0,2,5),true,(1863/15625)⟩⟩, .regular ⟨.polynomial 4,[66, 45, 63, 48, 14],⟨areaIndex (0,1,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 5,[67, 36, 1, 49, 21],⟨areaIndex (1,2,5),true,(125741/1000000)⟩⟩, .regular ⟨.polynomial 6,[62, 39, 2, 44, 11],⟨areaIndex (0,2,7),true,(22839/200000)⟩⟩,
   .regular ⟨.polynomial 7,[44, 38, 43, 39, 12],⟨areaIndex (2,8,9),true,(211649/1000000)⟩⟩, .regular ⟨.polynomial 8,[53, 37, 51, 48, 13],⟨areaIndex (1,3,4),true,(204077/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[64, 30, 58, 43, 21],⟨areaIndex (2,4,8),true,(74643/500000)⟩⟩, .regular ⟨.polynomial 10,[69, 41, 57, 4, 16],⟨areaIndex (0,2,5),true,(39697/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(39697/250000)⟩, ⟨areaIndex (2,4,8),true,(74643/500000)⟩, ⟨areaIndex (1,3,4),true,(204077/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(211649/1000000)⟩, ⟨areaIndex (0,2,7),true,(22839/200000)⟩, ⟨areaIndex (1,2,5),true,(125741/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,5),true,(1863/15625)⟩, ⟨areaIndex (5,8,9),false,(307931/500000)⟩,
   ⟨areaIndex (2,8,9),false,(214931/500000)⟩, ⟨areaIndex (3,5,8),false,(583707/1000000)⟩, ⟨areaIndex (2,7,8),false,(50503/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[0, 30, 58, 43, 13],⟨areaIndex (0,5,8),true,(135739/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 31, 53, 44, 14],⟨areaIndex (1,5,8),true,(1553/12500)⟩⟩,
   .regular ⟨.polynomial 13,[67, 31, 59, 5, 13],⟨areaIndex (0,8,9),true,(561/4000)⟩⟩, .regular ⟨.polynomial 14,[4, 33, 46, 35, 12],⟨areaIndex (4,5,8),true,(78627/500000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 46, 62, 59, 21],⟨areaIndex (0,2,9),true,(135987/1000000)⟩⟩, .regular ⟨.polynomial 16,[63, 34, 2, 36, 13],⟨areaIndex (0,7,9),true,(62989/500000)⟩⟩,
   .regular ⟨.polynomial 17,[53, 40, 48, 44, 20],⟨areaIndex (3,5,9),true,(15567/125000)⟩⟩, .regular ⟨.polynomial 18,[49, 36, 10, 38, 15],⟨areaIndex (2,7,9),true,(3419/25000)⟩⟩,
   .regular ⟨.polynomial 19,[51, 69, 38, 75, 50, 70, 34],⟨areaIndex (2,8,9),true,(214213/1000000)⟩⟩, .regular ⟨.polynomial 20,[38, 76, 0, 72, 1, 71, 20],⟨areaIndex (0,3,9),true,(323363/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[53, 69, 40, 76, 52, 70, 34],⟨areaIndex (2,8,9),true,(126477/500000)⟩⟩, .regular ⟨.polynomial 21,[54, 70, 41, 77, 53, 71, 20],⟨areaIndex (0,4,5),true,(455807/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(455807/1000000)⟩, ⟨areaIndex (2,8,9),true,(126477/500000)⟩, ⟨areaIndex (0,3,9),true,(323363/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(214213/1000000)⟩, ⟨areaIndex (2,7,9),true,(3419/25000)⟩, ⟨areaIndex (3,5,9),true,(15567/125000)⟩,
   ⟨areaIndex (0,7,9),true,(62989/500000)⟩, ⟨areaIndex (0,2,9),true,(135987/1000000)⟩, ⟨areaIndex (4,5,8),true,(78627/500000)⟩,
   ⟨areaIndex (0,8,9),true,(561/4000)⟩, ⟨areaIndex (1,5,8),true,(1553/12500)⟩, ⟨areaIndex (0,5,8),true,(135739/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[68, 11, 62, 80, 17, 74, 32],⟨areaIndex (0,2,8),true,(115239/1000000)⟩⟩, .regular ⟨.polynomial 23,[64, 12, 53, 0, 63, 73, 28],⟨areaIndex (0,3,8),true,(6423/50000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 86, 13, 16, 74, 68, 38],⟨areaIndex (1,3,8),true,(2239/15625)⟩⟩, .regular ⟨.polynomial 25,[44, 69, 45, 68, 46, 0, 34],⟨areaIndex (5,7,8),true,(135859/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 58, 51, 16, 6, 59, 32],⟨areaIndex (0,8,9),true,(5347/31250)⟩⟩, .regular ⟨.polynomial 27,[56, 21, 77, 66, 3, 63, 28],⟨areaIndex (0,3,4),true,(6181/40000)⟩⟩,
   .regular ⟨.polynomial 28,[61, 56, 48, 69, 7, 58, 31],⟨areaIndex (3,4,8),true,(137199/1000000)⟩⟩, .regular ⟨.polynomial 29,[62, 55, 49, 68, 61, 56, 28],⟨areaIndex (3,5,7),true,(230627/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[76, 4, 69, 18, 73, 63, 30],⟨areaIndex (1,2,7),true,(99549/1000000)⟩⟩, .regular ⟨.polynomial 31,[93, 52, 74, 79, 90, 14, 38],⟨areaIndex (0,3,7),true,(96283/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[94, 52, 8, 74, 90, 15, 44],⟨areaIndex (1,3,8),true,(168737/1000000)⟩⟩, .regular ⟨.polynomial 33,[94, 53, 83, 75, 91, 57, 45],⟨areaIndex (1,4,8),true,(128799/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(128799/1000000)⟩, ⟨areaIndex (1,3,8),true,(168737/1000000)⟩, ⟨areaIndex (0,3,7),true,(96283/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(99549/1000000)⟩, ⟨areaIndex (3,5,7),true,(230627/1000000)⟩, ⟨areaIndex (3,4,8),true,(137199/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(6181/40000)⟩, ⟨areaIndex (0,8,9),true,(5347/31250)⟩, ⟨areaIndex (5,7,8),true,(135859/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(2239/15625)⟩, ⟨areaIndex (0,3,8),true,(6423/50000)⟩, ⟨areaIndex (0,2,8),true,(115239/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[90, 54, 84, 66, 11, 58, 46],⟨areaIndex (2,4,8),true,(52601/250000)⟩⟩, .regular ⟨.polynomial 35,[25, 54, 67, 82, 20, 9, 47],⟨areaIndex (2,7,8),true,(111101/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[80, 55, 24, 62, 3, 57, 36],⟨areaIndex (1,7,9),true,(3581/25000)⟩⟩, .regular ⟨.polynomial 37,[77, 56, 70, 63, 75, 58, 39],⟨areaIndex (3,5,8),true,(33763/125000)⟩⟩,
   .regular ⟨.polynomial 37,[78, 57, 71, 64, 76, 59, 38],⟨areaIndex (2,7,9),true,(84921/500000)⟩⟩, .regular ⟨.polynomial 38,[28, 86, 13],⟨areaIndex (0,5,7),true,(182299/500000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 83, 79],⟨areaIndex (1,2,3),true,(285549/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 74, 27],⟨areaIndex (2,4,5),true,(230329/500000)⟩⟩,
   .regular ⟨.polynomial 41,[78, 7, 43],⟨areaIndex (4,7,8),true,(6337/62500)⟩⟩, .regular ⟨.polynomial 42,[79, 4, 66],⟨areaIndex (2,4,9),true,(177921/500000)⟩⟩,
   .regular ⟨.polynomial 43,[77, 8, 18],⟨areaIndex (2,5,7),true,(8499/25000)⟩⟩, .regular ⟨.polynomial 44,[78, 48, 24],⟨areaIndex (5,8,9),false,(113977/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(113977/250000)⟩, ⟨areaIndex (2,5,7),true,(8499/25000)⟩, ⟨areaIndex (2,4,9),true,(177921/500000)⟩,
   ⟨areaIndex (4,7,8),true,(6337/62500)⟩, ⟨areaIndex (2,4,5),true,(230329/500000)⟩, ⟨areaIndex (1,2,3),true,(285549/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(182299/500000)⟩, ⟨areaIndex (2,7,9),true,(84921/500000)⟩, ⟨areaIndex (3,5,8),true,(33763/125000)⟩,
   ⟨areaIndex (1,7,9),true,(3581/25000)⟩, ⟨areaIndex (2,7,8),true,(111101/1000000)⟩, ⟨areaIndex (2,4,8),true,(52601/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[3, 69, 65],⟨areaIndex (4,8,9),true,(8981/31250)⟩⟩, .regular ⟨.polynomial 46,[21, 68, 66],⟨areaIndex (5,8,9),true,(321859/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[6],⟨areaIndex (2,4,9),false,(269671/500000)⟩⟩, .regular ⟨.polynomial 47,[5],⟨areaIndex (2,4,5),false,(322079/500000)⟩⟩,
   .regular ⟨.polynomial 48,[82],⟨areaIndex (4,5,9),false,(153/500)⟩⟩, .support 49 ⟨areaIndex (3,8,9), areaIndex (5,8,9), areaIndex (3,5,9), (1023/1000)⟩ [76, 5] ⟨areaIndex (3,5,9),true,(154661/1000000)⟩,
   .regular ⟨.polynomial 50,[82],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[68, 79, 37, 21, 116, 12, 98],⟨areaIndex (1,2,7),true,(15477/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[68, 40, 43, 104, 111, 95, 94],⟨areaIndex (2,3,8),true,(343531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[67, 76, 39, 15, 27, 85, 83],⟨areaIndex (3,4,7),true,(99501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,5, false⟩,[68, 8, 29, 45, 34, 80],⟨areaIndex (4,5,8),true,(187023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[66, 83, 20, 100, 23, 28, 10],⟨areaIndex (4,7,8),true,(7573/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(7573/50000)⟩, ⟨areaIndex (4,5,8),true,(187023/1000000)⟩, ⟨areaIndex (3,4,7),true,(99501/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(343531/1000000)⟩, ⟨areaIndex (1,2,7),true,(15477/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (3,5,9),true,(154661/1000000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(322079/500000)⟩,
   ⟨areaIndex (2,4,9),false,(269671/500000)⟩, ⟨areaIndex (5,8,9),true,(321859/1000000)⟩, ⟨areaIndex (4,8,9),true,(8981/31250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[66, 1, 46, 24, 4, 94, 13],⟨areaIndex (2,7,8),true,(135691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[67, 2, 47, 25, 102, 3, 29],⟨areaIndex (3,7,8),true,(114059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[7, 22, 93, 5, 7],⟨areaIndex (2,3,8),false,(67987/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[8, 23, 94, 6, 64, 9],⟨areaIndex (5,8,9),false,(16003/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[1, 2, 3, 101, 20, 92, 5],⟨areaIndex (4,5,7),true,(186177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, false⟩,[13, 6, 96, 28, 19, 95],⟨areaIndex (2,8,9),true,(139029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[14, 7, 97, 29, 15, 13],⟨areaIndex (4,8,9),false,(192629/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[68, 17, 1, 98, 23, 89],⟨areaIndex (4,5,8),true,(100099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,4,9, false⟩,[1, 85, 89, 8, 1],⟨areaIndex (4,7,9),false,(70399/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,8, false⟩,[2, 86, 90, 9, 1, 19],⟨areaIndex (5,7,8),true,(87431/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(87431/500000)⟩, ⟨areaIndex (4,7,9),false,(70399/500000)⟩, ⟨areaIndex (4,5,8),true,(100099/500000)⟩,
   ⟨areaIndex (4,8,9),false,(192629/500000)⟩, ⟨areaIndex (2,8,9),true,(139029/500000)⟩, ⟨areaIndex (4,5,7),true,(186177/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(16003/40000)⟩, ⟨areaIndex (2,3,8),false,(67987/125000)⟩, ⟨areaIndex (3,7,8),true,(114059/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(135691/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def zeroTest : BaryTest := ⟨(5,8,9), 7,4,7, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (5,8,9),false,(16003/40000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(87431/500000)⟩, ⟨areaIndex (4,5,7),true,(186177/1000000)⟩, ⟨areaIndex (4,7,8),true,(7573/50000)⟩,
   ⟨areaIndex (4,7,9),false,(70399/500000)⟩]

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
  have hsub : zeroInputs.all (state5.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb6 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-25178183/8001500000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmppStage0
