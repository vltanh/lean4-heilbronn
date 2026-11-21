module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmmmpp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmppStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(12833/25000)), ((21139/200000),(51727/100000)), ((234493/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((54971/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((250137/1000000),(181481/250000)), ((212863/1000000),(667273/1000000)), ((252573/1000000),(907/1000)), ((255587/500000),(907/1000)), ((407739/500000),(1)), ((119863/1000000),(597347/1000000))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(74809237239/100000000000)⟩, ⟨areaIndex (3,4,5),false,(287105013057/500000000000)⟩, ⟨areaIndex (2,4,9),false,(748024788977/1000000000000)⟩,
   ⟨areaIndex (1,5,9),false,(191488318233/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(293619/500000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,9),false,(231735392527/500000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(258424945803/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(587396270579/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(10158005917/12500000000)⟩,
   ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(10754740417/12500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(418783822669/1000000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(7062536597/25000000000)⟩, ⟨areaIndex (0,1,9),true,(48872819757/500000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (74809237239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (287105013057/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (748024788977/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (191488318233/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (293619/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (231735392527/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (258424945803/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (587396270579/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (10158005917/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (846296644443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (10754740417/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (418783822669/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (7062536597/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (48872819757/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 7 3 4 5 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 9 1 4 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 2 4 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 7 0 4 5 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 3 8 0 4 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 5 8 0 3 4 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 8 0 1 4 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,7,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,4,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (4,5,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (0,5,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,2,4) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,2,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,3,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,4,5) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,5,8) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,5,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (3,4,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (4,7,9) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨9,0,3,4,7⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 0 7 1 2 4 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 1 7 0 4 5 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 7 1 3 4 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 3 7 0 1 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,4,7,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def terms51 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation52 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (3,4,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (4,5,9) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (3,4,5,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 3 8 1 2 4 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,2,4,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,2,4,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (0,3,4) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 5 8 0 1 3 4

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,1,4,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def terms66 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66]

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
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   clause66_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 54, 23],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 60, 23],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 49, 53, 52, 6],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 3,[67, 25, 61, 41, 5],⟨areaIndex (0,4,8),true,(24281/200000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 26, 50, 42, 6],⟨areaIndex (1,4,8),true,(12097/100000)⟩⟩, .regular ⟨.polynomial 5,[67, 28, 59, 36, 4],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 6,[71, 43, 64, 57, 10],⟨areaIndex (0,2,9),true,(12833/125000)⟩⟩, .regular ⟨.polynomial 7,[72, 30, 61, 53, 19],⟨areaIndex (1,7,9),true,(26079/250000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 62, 33, 70, 37, 65, 7],⟨areaIndex (3,5,9),true,(119147/1000000)⟩⟩, .regular ⟨.polynomial 9,[33, 74, 53, 67, 4, 63, 7],⟨areaIndex (1,4,7),true,(24457/200000)⟩⟩,
   .regular ⟨.polynomial 10,[48, 1, 32, 53, 47, 38, 11],⟨areaIndex (2,8,9),true,(132311/1000000)⟩⟩, .regular ⟨.polynomial 11,[71, 5, 36, 73, 66, 42, 23],⟨areaIndex (3,5,7),true,(128713/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(128713/1000000)⟩, ⟨areaIndex (2,8,9),true,(132311/1000000)⟩, ⟨areaIndex (1,4,7),true,(24457/200000)⟩,
   ⟨areaIndex (3,5,9),true,(119147/1000000)⟩, ⟨areaIndex (1,7,9),true,(26079/250000)⟩, ⟨areaIndex (0,2,9),true,(12833/125000)⟩,
   ⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (1,4,8),true,(12097/100000)⟩, ⟨areaIndex (0,4,8),true,(24281/200000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[72, 39, 67, 42, 70, 40, 12],⟨areaIndex (0,3,8),true,(132521/1000000)⟩⟩, .regular ⟨.polynomial 13,[42, 69, 71, 41, 74, 39, 28],⟨areaIndex (5,8,9),true,(14599/125000)⟩⟩,
   .regular ⟨.polynomial 14,[81, 34, 72, 58, 79, 38, 18],⟨areaIndex (0,7,8),true,(46663/500000)⟩⟩, .regular ⟨.polynomial 15,[2, 11, 45],⟨areaIndex (0,3,4),true,(173463/500000)⟩⟩,
   .regular ⟨.polynomial 16,[78, 70, 10],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 17,[13, 29, 39],⟨areaIndex (0,8,9),false,(166433/250000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 22, 40],⟨areaIndex (1,8,9),false,(136067/200000)⟩⟩, .regular ⟨.polynomial 19,[63, 11, 39],⟨areaIndex (1,8,9),true,(72579/250000)⟩⟩,
   .regular ⟨.polynomial 20,[58, 9, 42],⟨areaIndex (2,4,9),true,(318311/1000000)⟩⟩, .regular ⟨.polynomial 21,[47, 43, 7],⟨areaIndex (4,5,9),true,(37849/125000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (0,1,3),false,(326537/500000)⟩⟩, .regular ⟨.polynomial 22,[91],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(326537/500000)⟩, ⟨areaIndex (4,5,9),true,(37849/125000)⟩,
   ⟨areaIndex (2,4,9),true,(318311/1000000)⟩, ⟨areaIndex (1,8,9),true,(72579/250000)⟩, ⟨areaIndex (1,8,9),false,(136067/200000)⟩,
   ⟨areaIndex (0,8,9),false,(166433/250000)⟩, ⟨areaIndex (0,3,9),true,(144063/500000)⟩, ⟨areaIndex (0,3,4),true,(173463/500000)⟩,
   ⟨areaIndex (0,7,8),true,(46663/500000)⟩, ⟨areaIndex (5,8,9),true,(14599/125000)⟩, ⟨areaIndex (0,3,8),true,(132521/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[74],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 24,[65],⟨areaIndex (2,4,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 25,[60],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩, .support 26 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [10, 4] ⟨areaIndex (1,3,9),true,(26047/250000)⟩,
   .regular ⟨.polynomial 27,[60],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 28,[69],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[49, 72, 92, 93, 86, 65, 58],⟨areaIndex (5,7,8),true,(22621/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[48, 64, 16, 94, 14, 72, 58],⟨areaIndex (3,7,9),true,(11533/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[46, 0, 86, 94, 92, 64, 10],⟨areaIndex (4,5,7),true,(69881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[15, 53, 87, 18, 102, 85, 84],⟨areaIndex (1,2,7),true,(118983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[42, 65, 24, 83, 85, 75, 13],⟨areaIndex (2,7,9),true,(11643/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[43, 65, 30, 83, 86, 76, 14],⟨areaIndex (2,8,9),true,(163291/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(163291/1000000)⟩, ⟨areaIndex (2,7,9),true,(11643/100000)⟩, ⟨areaIndex (1,2,7),true,(118983/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(69881/500000)⟩, ⟨areaIndex (3,7,9),true,(11533/100000)⟩, ⟨areaIndex (5,7,8),true,(22621/200000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,3,9),true,(26047/250000)⟩,
   ⟨areaIndex (4,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(721/1000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[40, 58, 16, 31, 102, 96, 91],⟨areaIndex (0,5,8),true,(118159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[40, 58, 29, 82, 85, 65, 64],⟨areaIndex (3,7,8),true,(55533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[19, 58, 30, 82, 105, 34, 96],⟨areaIndex (0,4,7),true,(188523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[20, 59, 31, 83, 105, 2, 94],⟨areaIndex (0,5,7),true,(122283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 28, 76, 82, 109, 108, 106],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[12, 29, 77, 83, 15, 70, 14],⟨areaIndex (4,7,9),false,(123201/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[16, 64, 6, 80, 60, 58],⟨areaIndex (0,2,8),false,(703741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[17, 65, 7, 81, 36, 55],⟨areaIndex (0,8,9),false,(319921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[18, 66, 8, 82, 41, 52, 16],⟨areaIndex (1,3,8),false,(637107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[19, 67, 9, 83, 96, 49],⟨areaIndex (1,8,9),false,(651601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[47, 72, 74, 76, 108, 7, 6],⟨areaIndex (0,7,8),true,(113213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[48, 73, 75, 77, 15, 70, 68],⟨areaIndex (7,8,9),true,(126741/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(126741/1000000)⟩, ⟨areaIndex (0,7,8),true,(113213/1000000)⟩, ⟨areaIndex (1,8,9),false,(651601/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(637107/1000000)⟩, ⟨areaIndex (0,8,9),false,(319921/500000)⟩, ⟨areaIndex (0,2,8),false,(703741/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(123201/200000)⟩, ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (0,5,7),true,(122283/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(188523/1000000)⟩, ⟨areaIndex (3,7,8),true,(55533/500000)⟩, ⟨areaIndex (0,5,8),true,(118159/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[6, 0, 70, 72, 108, 8, 103],⟨areaIndex (0,5,8),true,(125501/1000000)⟩⟩, .regular ⟨.polynomial 29,[2, 73],⟨areaIndex (0,4,9),true,(713063/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 112, 99],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 31,[114, 12, 90],⟨areaIndex (0,2,4),true,(374523/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[114, 106, 20],⟨areaIndex (0,3,9),true,(30133/100000)⟩⟩, .regular ⟨.polynomial 33,[13, 107, 74],⟨areaIndex (0,5,9),true,(308283/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 44, 93],⟨areaIndex (1,2,4),true,(83567/250000)⟩⟩, .regular ⟨.polynomial 35,[21, 99, 88],⟨areaIndex (1,2,8),true,(304983/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[105, 100, 18],⟨areaIndex (1,3,8),true,(148533/500000)⟩⟩, .regular ⟨.polynomial 37,[96, 93, 24],⟨areaIndex (2,4,5),true,(162881/500000)⟩⟩,
   .regular ⟨.polynomial 38,[96, 22, 80],⟨areaIndex (2,4,9),true,(349291/1000000)⟩⟩, .regular ⟨.polynomial 39,[95, 92, 28],⟨areaIndex (2,5,8),true,(59821/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(59821/200000)⟩, ⟨areaIndex (2,4,9),true,(349291/1000000)⟩, ⟨areaIndex (2,4,5),true,(162881/500000)⟩,
   ⟨areaIndex (1,3,8),true,(148533/500000)⟩, ⟨areaIndex (1,2,8),true,(304983/1000000)⟩, ⟨areaIndex (1,2,4),true,(83567/250000)⟩,
   ⟨areaIndex (0,5,9),true,(308283/1000000)⟩, ⟨areaIndex (0,3,9),true,(30133/100000)⟩, ⟨areaIndex (0,2,4),true,(374523/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(302991/1000000)⟩, ⟨areaIndex (0,4,9),true,(713063/1000000)⟩, ⟨areaIndex (0,5,8),true,(125501/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[96, 25, 81],⟨areaIndex (2,5,9),true,(30243/100000)⟩⟩, .regular ⟨.polynomial 41,[91, 23, 85],⟨areaIndex (3,4,7),true,(148533/500000)⟩⟩,
   .regular ⟨.polynomial 42,[86, 84, 14],⟨areaIndex (4,7,9),true,(312741/1000000)⟩⟩, .regular ⟨.polynomial 43,[130, 95, 123, 113, 39],⟨areaIndex (1,4,5),true,(130417/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[12, 86, 14, 102, 38],⟨areaIndex (0,4,8),true,(28057/200000)⟩⟩, .regular ⟨.polynomial 44,[10, 95, 115, 103, 35],⟨areaIndex (1,4,8),true,(132633/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[131, 7, 16, 117, 70],⟨areaIndex (0,2,9),true,(112329/1000000)⟩⟩, .regular ⟨.polynomial 7,[132, 4, 121, 113, 79],⟨areaIndex (1,7,9),true,(108063/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 5, 122, 97, 80],⟨areaIndex (3,7,9),true,(116899/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 123, 10, 28, 120, 30, 73],⟨areaIndex (0,2,7),true,(100059/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[94, 135, 114, 20, 4, 124, 26],⟨areaIndex (1,4,7),true,(137127/1000000)⟩⟩, .regular ⟨.polynomial 47,[131, 3, 49, 30, 17, 0, 83],⟨areaIndex (1,5,7),true,(99697/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(99697/1000000)⟩, ⟨areaIndex (1,4,7),true,(137127/1000000)⟩, ⟨areaIndex (0,2,7),true,(100059/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(116899/1000000)⟩, ⟨areaIndex (1,7,9),true,(108063/1000000)⟩, ⟨areaIndex (0,2,9),true,(112329/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(132633/1000000)⟩, ⟨areaIndex (0,4,8),true,(28057/200000)⟩, ⟨areaIndex (1,4,5),true,(130417/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(312741/1000000)⟩, ⟨areaIndex (3,4,7),true,(148533/500000)⟩, ⟨areaIndex (2,5,9),true,(30243/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[122, 37, 101, 38, 44, 111, 76],⟨areaIndex (2,3,7),true,(2839/25000)⟩⟩, .regular ⟨.polynomial 49,[9, 135, 133, 122, 139, 11, 48],⟨areaIndex (3,5,7),true,(79093/500000)⟩⟩,
   .regular ⟨.polynomial 12,[134, 101, 20, 104, 24, 102, 47],⟨areaIndex (0,3,8),true,(17967/125000)⟩⟩, .regular ⟨.polynomial 13,[104, 26, 25, 103, 22, 101, 51],⟨areaIndex (5,8,9),true,(18379/125000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 11, 106],⟨areaIndex (0,3,4),true,(377021/1000000)⟩⟩, .regular ⟨.polynomial 16,[139, 131, 8],⟨areaIndex (0,3,9),true,(302899/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[90, 132, 15],⟨areaIndex (0,4,7),false,(118599/250000)⟩⟩, .regular ⟨.polynomial 21,[105, 101, 3],⟨areaIndex (4,5,9),true,(41629/125000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (0,1,3),false,(622979/1000000)⟩⟩, .regular ⟨.polynomial 22,[30],⟨areaIndex (0,3,4),false,(697009/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[24],⟨areaIndex (2,4,9),false,(337119/500000)⟩⟩, .regular ⟨.polynomial 25,[22],⟨areaIndex (4,5,9),false,(69757/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(69757/100000)⟩, ⟨areaIndex (2,4,9),false,(337119/500000)⟩, ⟨areaIndex (0,3,4),false,(697009/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(622979/1000000)⟩, ⟨areaIndex (4,5,9),true,(41629/125000)⟩, ⟨areaIndex (0,4,7),false,(118599/250000)⟩,
   ⟨areaIndex (0,3,9),true,(302899/1000000)⟩, ⟨areaIndex (0,3,4),true,(377021/1000000)⟩, ⟨areaIndex (5,8,9),true,(18379/125000)⟩,
   ⟨areaIndex (0,3,8),true,(17967/125000)⟩, ⟨areaIndex (3,5,7),true,(79093/500000)⟩, ⟨areaIndex (2,3,7),true,(2839/25000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.support 26 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [6, 3] ⟨areaIndex (1,3,9),true,(118441/1000000)⟩, .support 51 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [29, 40] ⟨areaIndex (1,2,3),true,(28761/250000)⟩,
   .regular ⟨.polynomial 28,[28],⟨areaIndex (2,3,4),false,(337119/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[106, 14, 149, 17, 38, 27, 115],⟨areaIndex (5,7,8),true,(7473/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[45, 121, 41, 18, 10, 129, 115],⟨areaIndex (3,7,9),true,(60369/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[103, 0, 143, 151, 149, 121, 9],⟨areaIndex (4,5,7),true,(28667/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[46, 42, 144, 43, 159, 34, 141],⟨areaIndex (1,2,7),true,(123811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[99, 29, 20, 140, 142, 132, 32],⟨areaIndex (2,7,9),true,(29913/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[100, 122, 26, 35, 143, 133, 33],⟨areaIndex (2,8,9),true,(178133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[96, 114, 25, 21, 36, 121, 120],⟨areaIndex (3,7,8),true,(112821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[48, 46, 26, 138, 161, 29, 44],⟨areaIndex (0,4,7),true,(99059/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[49, 47, 27, 139, 161, 46, 41],⟨areaIndex (0,5,7),true,(32279/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(32279/250000)⟩, ⟨areaIndex (0,4,7),true,(99059/500000)⟩, ⟨areaIndex (3,7,8),true,(112821/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(178133/1000000)⟩, ⟨areaIndex (2,7,9),true,(29913/250000)⟩, ⟨areaIndex (1,2,7),true,(123811/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(28667/200000)⟩, ⟨areaIndex (3,7,9),true,(60369/500000)⟩, ⟨areaIndex (5,7,8),true,(7473/62500)⟩,
   ⟨areaIndex (2,3,4),false,(337119/500000)⟩, ⟨areaIndex (1,2,3),true,(28761/250000)⟩, ⟨areaIndex (1,3,9),true,(118441/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[67, 22, 132, 23, 165, 45, 162],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[68, 23, 133, 24, 14, 126, 13],⟨areaIndex (4,7,9),false,(295239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[15, 120, 5, 136, 116, 114],⟨areaIndex (0,2,8),false,(693853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[16, 121, 6, 137, 32, 111],⟨areaIndex (0,8,9),false,(621843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[17, 122, 7, 138, 14, 108, 15],⟨areaIndex (1,3,8),false,(615391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[18, 123, 8, 139, 152, 105],⟨areaIndex (1,8,9),false,(39673/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[103, 128, 130, 132, 164, 7, 6],⟨areaIndex (0,7,8),true,(57937/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[104, 129, 131, 133, 14, 40, 124],⟨areaIndex (7,8,9),true,(66541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[6, 0, 126, 128, 164, 8, 50],⟨areaIndex (0,5,8),true,(26519/200000)⟩⟩, .regular ⟨.polynomial 29,[2, 129],⟨areaIndex (0,4,9),true,(178931/250000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 168, 155],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩, .regular ⟨.polynomial 31,[37, 12, 146],⟨areaIndex (0,2,4),true,(391177/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(391177/1000000)⟩, ⟨areaIndex (0,1,3),true,(153043/500000)⟩, ⟨areaIndex (0,4,9),true,(178931/250000)⟩,
   ⟨areaIndex (0,5,8),true,(26519/200000)⟩, ⟨areaIndex (7,8,9),true,(66541/500000)⟩, ⟨areaIndex (0,7,8),true,(57937/500000)⟩,
   ⟨areaIndex (1,8,9),false,(39673/62500)⟩, ⟨areaIndex (1,3,8),false,(615391/1000000)⟩, ⟨areaIndex (0,8,9),false,(621843/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(693853/1000000)⟩, ⟨areaIndex (4,7,9),false,(295239/500000)⟩, ⟨areaIndex (0,1,7),true,(60043/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[170, 162, 19],⟨areaIndex (0,3,9),true,(153369/500000)⟩⟩, .regular ⟨.polynomial 33,[13, 163, 130],⟨areaIndex (0,5,9),true,(78779/250000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 39, 149],⟨areaIndex (1,2,4),true,(176969/500000)⟩⟩, .regular ⟨.polynomial 35,[20, 155, 144],⟨areaIndex (1,2,8),true,(309811/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[161, 156, 18],⟨areaIndex (1,3,8),true,(298821/1000000)⟩⟩, .regular ⟨.polynomial 37,[152, 149, 23],⟨areaIndex (2,4,5),true,(65867/200000)⟩⟩,
   .regular ⟨.polynomial 38,[152, 21, 136],⟨areaIndex (2,4,9),true,(364133/1000000)⟩⟩, .regular ⟨.polynomial 39,[151, 148, 27],⟨areaIndex (2,5,8),true,(9549/31250)⟩⟩,
   .regular ⟨.polynomial 40,[152, 24, 137],⟨areaIndex (2,5,9),true,(76413/250000)⟩⟩, .regular ⟨.polynomial 41,[147, 23, 141],⟨areaIndex (3,4,7),true,(298821/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[142, 140, 14],⟨areaIndex (4,7,9),true,(159541/500000)⟩⟩, .regular ⟨.polynomial 43,[186, 151, 179, 169, 37],⟨areaIndex (1,4,5),true,(67453/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(67453/500000)⟩, ⟨areaIndex (4,7,9),true,(159541/500000)⟩, ⟨areaIndex (3,4,7),true,(298821/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(76413/250000)⟩, ⟨areaIndex (2,5,8),true,(9549/31250)⟩, ⟨areaIndex (2,4,9),true,(364133/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(65867/200000)⟩, ⟨areaIndex (1,3,8),true,(298821/1000000)⟩, ⟨areaIndex (1,2,8),true,(309811/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(176969/500000)⟩, ⟨areaIndex (0,5,9),true,(78779/250000)⟩, ⟨areaIndex (0,3,9),true,(153369/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 3,[12, 142, 14, 158, 37],⟨areaIndex (0,4,8),true,(76339/500000)⟩⟩, .regular ⟨.polynomial 44,[10, 151, 171, 159, 34],⟨areaIndex (1,4,8),true,(28909/200000)⟩⟩,
   .regular ⟨.polynomial 5,[184, 3, 176, 4, 43],⟨areaIndex (3,7,9),true,(30283/250000)⟩⟩, .regular ⟨.polynomial 6,[188, 8, 17, 174, 127],⟨areaIndex (0,2,9),true,(28557/250000)⟩⟩,
   .regular ⟨.polynomial 7,[189, 5, 178, 170, 136],⟨areaIndex (1,7,9),true,(3399/31250)⟩⟩, .regular ⟨.polynomial 46,[14, 179, 10, 28, 176, 30, 129],⟨areaIndex (0,2,7),true,(1661/15625)⟩⟩,
   .regular ⟨.polynomial 9,[150, 191, 170, 20, 4, 180, 26],⟨areaIndex (1,4,7),true,(35819/250000)⟩⟩, .regular ⟨.polynomial 47,[187, 2, 47, 30, 17, 0, 139],⟨areaIndex (1,5,7),true,(108229/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[178, 36, 157, 37, 43, 167, 132],⟨areaIndex (2,3,7),true,(29511/250000)⟩⟩, .regular ⟨.polynomial 49,[9, 191, 189, 178, 195, 11, 104],⟨areaIndex (3,5,7),true,(160083/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[190, 157, 20, 160, 24, 158, 46],⟨areaIndex (0,3,8),true,(14983/100000)⟩⟩, .regular ⟨.polynomial 13,[160, 26, 25, 159, 22, 157, 49],⟨areaIndex (5,8,9),true,(38529/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(38529/250000)⟩, ⟨areaIndex (0,3,8),true,(14983/100000)⟩, ⟨areaIndex (3,5,7),true,(160083/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(29511/250000)⟩, ⟨areaIndex (1,5,7),true,(108229/1000000)⟩, ⟨areaIndex (1,4,7),true,(35819/250000)⟩,
   ⟨areaIndex (0,2,7),true,(1661/15625)⟩, ⟨areaIndex (1,7,9),true,(3399/31250)⟩, ⟨areaIndex (0,2,9),true,(28557/250000)⟩,
   ⟨areaIndex (3,7,9),true,(30283/250000)⟩, ⟨areaIndex (1,4,8),true,(28909/200000)⟩, ⟨areaIndex (0,4,8),true,(76339/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 15,[1, 11, 162],⟨areaIndex (0,3,4),true,(98877/250000)⟩⟩, .regular ⟨.polynomial 16,[195, 187, 10],⟨areaIndex (0,3,9),true,(76783/250000)⟩⟩,
   .regular ⟨.polynomial 50,[146, 188, 15],⟨areaIndex (0,4,7),false,(93611/200000)⟩⟩, .regular ⟨.polynomial 21,[161, 157, 3],⟨areaIndex (4,5,9),true,(85029/250000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (0,1,3),false,(151123/250000)⟩⟩, .regular ⟨.polynomial 22,[30],⟨areaIndex (0,3,4),false,(346957/500000)⟩⟩,
   .regular ⟨.polynomial 24,[24],⟨areaIndex (2,4,9),false,(134133/200000)⟩⟩, .regular ⟨.polynomial 24,[24],⟨areaIndex (2,4,5),false,(635867/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[23],⟨areaIndex (4,5,9),false,(173587/250000)⟩⟩, .support 26 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [7, 4] ⟨areaIndex (1,3,9),true,(125647/1000000)⟩,
   .support 51 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [30, 41] ⟨areaIndex (1,2,3),true,(61721/500000)⟩, .regular ⟨.polynomial 28,[29],⟨areaIndex (2,3,4),false,(134133/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(134133/200000)⟩, ⟨areaIndex (1,2,3),true,(61721/500000)⟩, ⟨areaIndex (1,3,9),true,(125647/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(173587/250000)⟩, ⟨areaIndex (2,4,5),false,(635867/1000000)⟩, ⟨areaIndex (2,4,9),false,(134133/200000)⟩,
   ⟨areaIndex (0,3,4),false,(346957/500000)⟩, ⟨areaIndex (0,1,3),false,(151123/250000)⟩, ⟨areaIndex (4,5,9),true,(85029/250000)⟩,
   ⟨areaIndex (0,4,7),false,(93611/200000)⟩, ⟨areaIndex (0,3,9),true,(76783/250000)⟩, ⟨areaIndex (0,3,4),true,(98877/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[163, 15, 206, 18, 39, 28, 172],⟨areaIndex (5,7,8),true,(121409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[46, 178, 42, 19, 11, 186, 172],⟨areaIndex (3,7,9),true,(121701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[160, 0, 200, 208, 206, 178, 10],⟨areaIndex (4,5,7),true,(36043/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[47, 43, 201, 44, 216, 35, 198],⟨areaIndex (1,2,7),true,(5017/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[156, 30, 21, 197, 199, 189, 33],⟨areaIndex (2,7,9),true,(24239/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[157, 179, 27, 36, 200, 190, 34],⟨areaIndex (2,8,9),true,(36719/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[153, 171, 25, 22, 37, 178, 177],⟨areaIndex (3,7,8),true,(3531/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[49, 47, 26, 195, 218, 30, 45],⟨areaIndex (0,4,7),true,(203121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[50, 48, 27, 196, 218, 47, 42],⟨areaIndex (0,5,7),true,(66163/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[124, 23, 189, 24, 222, 46, 219],⟨areaIndex (0,1,7),true,(24097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[14, 7, 190, 193, 15, 13],⟨areaIndex (4,7,9),false,(293713/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[16, 177, 5, 193, 31, 167],⟨areaIndex (0,8,9),false,(620203/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(620203/1000000)⟩, ⟨areaIndex (4,7,9),false,(293713/500000)⟩, ⟨areaIndex (0,1,7),true,(24097/200000)⟩,
   ⟨areaIndex (0,5,7),true,(66163/500000)⟩, ⟨areaIndex (0,4,7),true,(203121/1000000)⟩, ⟨areaIndex (3,7,8),true,(3531/31250)⟩,
   ⟨areaIndex (2,8,9),true,(36719/200000)⟩, ⟨areaIndex (2,7,9),true,(24239/200000)⟩, ⟨areaIndex (1,2,7),true,(5017/40000)⟩,
   ⟨areaIndex (4,5,7),true,(36043/250000)⟩, ⟨areaIndex (3,7,9),true,(121701/1000000)⟩, ⟨areaIndex (5,7,8),true,(121409/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[17, 178, 6, 194, 13, 164, 14],⟨areaIndex (1,3,8),false,(611741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[18, 179, 7, 195, 208, 161],⟨areaIndex (1,8,9),false,(316693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[159, 184, 186, 188, 220, 6, 5],⟨areaIndex (0,7,8),true,(29301/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[160, 185, 187, 189, 13, 40, 180],⟨areaIndex (7,8,9),true,(26853/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[5, 0, 182, 184, 220, 7, 50],⟨areaIndex (0,5,8),true,(13439/100000)⟩⟩, .regular ⟨.polynomial 29,[2, 185],⟨areaIndex (0,4,9),true,(358527/500000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 224, 211],⟨areaIndex (0,1,3),true,(61297/200000)⟩⟩, .regular ⟨.polynomial 31,[37, 11, 202],⟨areaIndex (0,2,4),true,(16097/40000)⟩⟩,
   .regular ⟨.polynomial 32,[226, 218, 18],⟨areaIndex (0,3,9),true,(307701/1000000)⟩⟩, .regular ⟨.polynomial 0,[177, 13, 219],⟨areaIndex (4,7,9),false,(36501/62500)⟩⟩,
   .regular ⟨.polynomial 33,[13, 220, 187],⟨areaIndex (0,5,9),true,(159163/500000)⟩⟩, .regular ⟨.polynomial 34,[19, 40, 206],⟨areaIndex (1,2,4),true,(361701/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(361701/1000000)⟩, ⟨areaIndex (0,5,9),true,(159163/500000)⟩, ⟨areaIndex (4,7,9),false,(36501/62500)⟩,
   ⟨areaIndex (0,3,9),true,(307701/1000000)⟩, ⟨areaIndex (0,2,4),true,(16097/40000)⟩, ⟨areaIndex (0,1,3),true,(61297/200000)⟩,
   ⟨areaIndex (0,4,9),true,(358527/500000)⟩, ⟨areaIndex (0,5,8),true,(13439/100000)⟩, ⟨areaIndex (7,8,9),true,(26853/200000)⟩,
   ⟨areaIndex (0,7,8),true,(29301/250000)⟩, ⟨areaIndex (1,8,9),false,(316693/500000)⟩, ⟨areaIndex (1,3,8),false,(611741/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 35,[20, 212, 201],⟨areaIndex (1,2,8),true,(12457/40000)⟩⟩, .regular ⟨.polynomial 36,[218, 213, 18],⟨areaIndex (1,3,8),true,(18687/62500)⟩⟩,
   .regular ⟨.polynomial 37,[209, 206, 23],⟨areaIndex (2,4,5),true,(82543/250000)⟩⟩, .regular ⟨.polynomial 38,[209, 21, 193],⟨areaIndex (2,4,9),true,(73919/200000)⟩⟩,
   .regular ⟨.polynomial 39,[208, 205, 27],⟨areaIndex (2,5,8),true,(307409/1000000)⟩⟩, .regular ⟨.polynomial 40,[209, 24, 194],⟨areaIndex (2,5,9),true,(61439/200000)⟩⟩,
   .regular ⟨.polynomial 41,[204, 23, 198],⟨areaIndex (3,4,7),true,(18687/62500)⟩⟩, .regular ⟨.polynomial 42,[199, 197, 15],⟨areaIndex (4,7,9),true,(64053/200000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 56, 242, 226, 183],⟨areaIndex (0,1,4),true,(106939/1000000)⟩⟩, .regular ⟨.polynomial 43,[0, 209, 237, 227, 39],⟨areaIndex (1,4,5),true,(17001/125000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 200, 16, 216, 39],⟨areaIndex (0,4,8),true,(38809/250000)⟩⟩, .regular ⟨.polynomial 44,[11, 209, 229, 217, 35],⟨areaIndex (1,4,8),true,(18299/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(18299/125000)⟩, ⟨areaIndex (0,4,8),true,(38809/250000)⟩, ⟨areaIndex (1,4,5),true,(17001/125000)⟩,
   ⟨areaIndex (0,1,4),true,(106939/1000000)⟩, ⟨areaIndex (4,7,9),true,(64053/200000)⟩, ⟨areaIndex (3,4,7),true,(18687/62500)⟩,
   ⟨areaIndex (2,5,9),true,(61439/200000)⟩, ⟨areaIndex (2,5,8),true,(307409/1000000)⟩, ⟨areaIndex (2,4,9),true,(73919/200000)⟩,
   ⟨areaIndex (2,4,5),true,(82543/250000)⟩, ⟨areaIndex (1,3,8),true,(18687/62500)⟩, ⟨areaIndex (1,2,8),true,(12457/40000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 53,[26, 4, 234, 53, 45],⟨areaIndex (1,7,9),true,(110909/1000000)⟩⟩, .regular ⟨.polynomial 5,[243, 5, 235, 6, 46],⟨areaIndex (3,7,9),true,(123043/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[247, 10, 20, 233, 186],⟨areaIndex (0,2,9),true,(114963/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 237, 11, 29, 234, 31, 187],⟨areaIndex (0,2,7),true,(10853/100000)⟩⟩,
   .regular ⟨.polynomial 9,[208, 249, 228, 22, 4, 238, 28],⟨areaIndex (1,4,7),true,(144131/1000000)⟩⟩, .regular ⟨.polynomial 47,[245, 4, 49, 31, 18, 0, 197],⟨areaIndex (1,5,7),true,(110407/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[236, 37, 215, 38, 44, 225, 190],⟨areaIndex (2,3,7),true,(120159/1000000)⟩⟩, .regular ⟨.polynomial 49,[9, 249, 247, 236, 253, 12, 162],⟨areaIndex (3,5,7),true,(16047/100000)⟩⟩,
   .regular ⟨.polynomial 12,[248, 215, 21, 218, 26, 216, 47],⟨areaIndex (0,3,8),true,(151133/1000000)⟩⟩, .regular ⟨.polynomial 13,[218, 28, 27, 217, 24, 215, 51],⟨areaIndex (5,8,9),true,(155351/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 11, 220],⟨areaIndex (0,3,4),true,(399369/1000000)⟩⟩, .regular ⟨.polynomial 16,[253, 245, 9],⟨areaIndex (0,3,9),true,(309043/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(309043/1000000)⟩, ⟨areaIndex (0,3,4),true,(399369/1000000)⟩, ⟨areaIndex (5,8,9),true,(155351/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(151133/1000000)⟩, ⟨areaIndex (3,5,7),true,(16047/100000)⟩, ⟨areaIndex (2,3,7),true,(120159/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(110407/1000000)⟩, ⟨areaIndex (1,4,7),true,(144131/1000000)⟩, ⟨areaIndex (0,2,7),true,(10853/100000)⟩,
   ⟨areaIndex (0,2,9),true,(114963/1000000)⟩, ⟨areaIndex (3,7,9),true,(123043/1000000)⟩, ⟨areaIndex (1,7,9),true,(110909/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 50,[204, 246, 16],⟨areaIndex (0,4,7),false,(58359/125000)⟩⟩, .regular ⟨.polynomial 21,[219, 215, 3],⟨areaIndex (4,5,9),true,(341351/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (0,1,3),false,(600631/1000000)⟩⟩, .regular ⟨.polynomial 22,[32],⟨areaIndex (0,3,4),false,(138703/200000)⟩⟩,
   .regular ⟨.polynomial 23,[19],⟨areaIndex (1,3,4),false,(893061/1000000)⟩⟩, .regular ⟨.polynomial 24,[26],⟨areaIndex (2,4,9),false,(167457/250000)⟩⟩,
   .regular ⟨.polynomial 25,[24],⟨areaIndex (4,5,9),false,(138561/200000)⟩⟩, .support 26 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [7, 4] ⟨areaIndex (1,3,9),true,(25519/200000)⟩,
   .support 51 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [31, 43] ⟨areaIndex (1,2,3),true,(31299/250000)⟩, .regular ⟨.polynomial 28,[30],⟨areaIndex (2,3,4),false,(167457/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[221, 15, 264, 18, 41, 29, 230],⟨areaIndex (5,7,8),true,(30489/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[217, 21, 257, 265, 263, 235, 9],⟨areaIndex (4,5,7),true,(72159/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(72159/500000)⟩, ⟨areaIndex (5,7,8),true,(30489/250000)⟩, ⟨areaIndex (2,3,4),false,(167457/250000)⟩,
   ⟨areaIndex (1,2,3),true,(31299/250000)⟩, ⟨areaIndex (1,3,9),true,(25519/200000)⟩, ⟨areaIndex (4,5,9),false,(138561/200000)⟩,
   ⟨areaIndex (2,4,9),false,(167457/250000)⟩, ⟨areaIndex (1,3,4),false,(893061/1000000)⟩, ⟨areaIndex (0,3,4),false,(138703/200000)⟩,
   ⟨areaIndex (0,1,3),false,(600631/1000000)⟩, ⟨areaIndex (4,5,9),true,(341351/1000000)⟩, ⟨areaIndex (0,4,7),false,(58359/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[48, 44, 258, 45, 273, 35, 255],⟨areaIndex (1,2,7),true,(125753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 30, 20, 254, 256, 246, 33],⟨areaIndex (2,7,9),true,(121803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[9, 236, 26, 36, 257, 247, 34],⟨areaIndex (2,8,9),true,(92801/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[210, 228, 26, 21, 37, 235, 234],⟨areaIndex (3,7,8),true,(7063/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[50, 48, 27, 252, 31, 29, 46],⟨areaIndex (0,4,7),true,(204979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[51, 49, 28, 253, 275, 48, 42],⟨areaIndex (0,5,7),true,(33333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[181, 22, 246, 23, 279, 47, 276],⟨areaIndex (0,1,7),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[13, 233, 4, 249, 28, 223],⟨areaIndex (0,8,9),false,(619777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[14, 234, 5, 250, 11, 15, 12],⟨areaIndex (1,3,8),false,(76247/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[15, 235, 6, 251, 264, 217],⟨areaIndex (1,8,9),false,(31653/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[16, 236, 7, 252, 43, 20],⟨areaIndex (4,5,8),true,(18647/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[216, 0, 243, 245, 277, 6, 5],⟨areaIndex (0,7,8),true,(29417/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(29417/250000)⟩, ⟨areaIndex (4,5,8),true,(18647/200000)⟩, ⟨areaIndex (1,8,9),false,(31653/50000)⟩,
   ⟨areaIndex (1,3,8),false,(76247/125000)⟩, ⟨areaIndex (0,8,9),false,(619777/1000000)⟩, ⟨areaIndex (0,1,7),true,(15067/125000)⟩,
   ⟨areaIndex (0,5,7),true,(33333/250000)⟩, ⟨areaIndex (0,4,7),true,(204979/1000000)⟩, ⟨areaIndex (3,7,8),true,(7063/62500)⟩,
   ⟨areaIndex (2,8,9),true,(92801/500000)⟩, ⟨areaIndex (2,7,9),true,(121803/1000000)⟩, ⟨areaIndex (1,2,7),true,(125753/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[217, 1, 244, 246, 34, 40, 237],⟨areaIndex (7,8,9),true,(67343/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[51, 0, 239, 241, 277, 7, 50],⟨areaIndex (0,5,8),true,(135303/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 242],⟨areaIndex (0,4,9),true,(358759/500000)⟩⟩, .regular ⟨.polynomial 30,[8, 281, 268],⟨areaIndex (0,1,3),true,(38317/125000)⟩⟩,
   .regular ⟨.polynomial 31,[36, 11, 259],⟨areaIndex (0,2,4),true,(406509/1000000)⟩⟩, .regular ⟨.polynomial 0,[233, 12, 275],⟨areaIndex (4,7,9),false,(291079/500000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 276, 243],⟨areaIndex (0,5,9),true,(79833/250000)⟩⟩, .regular ⟨.polynomial 34,[18, 38, 262],⟨areaIndex (1,2,4),true,(90721/250000)⟩⟩,
   .regular ⟨.polynomial 35,[19, 268, 257],⟨areaIndex (1,2,8),true,(311753/1000000)⟩⟩, .regular ⟨.polynomial 36,[274, 269, 17],⟨areaIndex (1,3,8),true,(4672/15625)⟩⟩,
   .regular ⟨.polynomial 37,[265, 262, 22],⟨areaIndex (2,4,5),true,(165159/500000)⟩⟩, .regular ⟨.polynomial 38,[265, 20, 249],⟨areaIndex (2,4,9),true,(185801/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(185801/500000)⟩, ⟨areaIndex (2,4,5),true,(165159/500000)⟩, ⟨areaIndex (1,3,8),true,(4672/15625)⟩,
   ⟨areaIndex (1,2,8),true,(311753/1000000)⟩, ⟨areaIndex (1,2,4),true,(90721/250000)⟩, ⟨areaIndex (0,5,9),true,(79833/250000)⟩,
   ⟨areaIndex (4,7,9),false,(291079/500000)⟩, ⟨areaIndex (0,2,4),true,(406509/1000000)⟩, ⟨areaIndex (0,1,3),true,(38317/125000)⟩,
   ⟨areaIndex (0,4,9),true,(358759/500000)⟩, ⟨areaIndex (0,5,8),true,(135303/1000000)⟩, ⟨areaIndex (7,8,9),true,(67343/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 39,[264, 261, 25],⟨areaIndex (2,5,8),true,(76989/250000)⟩⟩, .regular ⟨.polynomial 40,[265, 23, 250],⟨areaIndex (2,5,9),true,(307803/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[260, 258, 15],⟨areaIndex (3,4,5),true,(55847/200000)⟩⟩, .regular ⟨.polynomial 41,[261, 23, 255],⟨areaIndex (3,4,7),true,(4672/15625)⟩⟩,
   .regular ⟨.polynomial 55,[17, 254, 42],⟨areaIndex (4,5,9),true,(170793/500000)⟩⟩, .regular ⟨.polynomial 42,[257, 255, 16],⟨areaIndex (4,7,9),true,(160343/500000)⟩⟩,
   .regular ⟨.polynomial 52,[14, 56, 300, 284, 241],⟨areaIndex (0,1,4),true,(107287/1000000)⟩⟩, .regular ⟨.polynomial 43,[0, 4, 295, 285, 39],⟨areaIndex (1,4,5),true,(68131/500000)⟩⟩,
   .regular ⟨.polynomial 3,[15, 258, 17, 274, 38],⟨areaIndex (0,4,8),true,(156061/1000000)⟩⟩, .regular ⟨.polynomial 44,[13, 267, 287, 275, 35],⟨areaIndex (1,4,8),true,(146739/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[11, 260, 276, 5, 40],⟨areaIndex (4,5,8),true,(11661/125000)⟩⟩, .regular ⟨.polynomial 53,[28, 5, 293, 54, 46],⟨areaIndex (1,7,9),true,(6969/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(6969/62500)⟩, ⟨areaIndex (4,5,8),true,(11661/125000)⟩, ⟨areaIndex (1,4,8),true,(146739/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(156061/1000000)⟩, ⟨areaIndex (1,4,5),true,(68131/500000)⟩, ⟨areaIndex (0,1,4),true,(107287/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(160343/500000)⟩, ⟨areaIndex (4,5,9),true,(170793/500000)⟩, ⟨areaIndex (3,4,7),true,(4672/15625)⟩,
   ⟨areaIndex (3,4,5),true,(55847/200000)⟩, ⟨areaIndex (2,5,9),true,(307803/1000000)⟩, ⟨areaIndex (2,5,8),true,(76989/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 5,[302, 6, 294, 8, 47],⟨areaIndex (3,7,9),true,(123441/1000000)⟩⟩, .regular ⟨.polynomial 6,[306, 13, 22, 292, 245],⟨areaIndex (0,2,9),true,(11523/100000)⟩⟩,
   .regular ⟨.polynomial 46,[18, 296, 14, 31, 293, 33, 246],⟨areaIndex (0,2,7),true,(54569/500000)⟩⟩, .regular ⟨.polynomial 9,[267, 308, 287, 24, 5, 297, 31],⟨areaIndex (1,4,7),true,(4511/31250)⟩⟩,
   .regular ⟨.polynomial 47,[304, 4, 11, 33, 21, 0, 256],⟨areaIndex (1,5,7),true,(13867/125000)⟩⟩, .regular ⟨.polynomial 48,[295, 39, 274, 40, 45, 284, 249],⟨areaIndex (2,3,7),true,(120867/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 308, 306, 295, 312, 14, 221],⟨areaIndex (3,5,7),true,(20069/125000)⟩⟩, .regular ⟨.polynomial 12,[307, 274, 24, 277, 28, 275, 48],⟨areaIndex (0,3,8),true,(151667/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[277, 30, 29, 276, 56, 9, 52],⟨areaIndex (5,8,9),true,(155933/1000000)⟩⟩, .regular ⟨.polynomial 15,[1, 12, 279],⟨areaIndex (0,3,4),true,(50091/125000)⟩⟩,
   .regular ⟨.polynomial 16,[312, 304, 9],⟨areaIndex (0,3,9),true,(309441/1000000)⟩⟩, .regular ⟨.polynomial 50,[263, 305, 17],⟨areaIndex (0,4,7),false,(466451/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(466451/1000000)⟩, ⟨areaIndex (0,3,9),true,(309441/1000000)⟩, ⟨areaIndex (0,3,4),true,(50091/125000)⟩,
   ⟨areaIndex (5,8,9),true,(155933/1000000)⟩, ⟨areaIndex (0,3,8),true,(151667/1000000)⟩, ⟨areaIndex (3,5,7),true,(20069/125000)⟩,
   ⟨areaIndex (2,3,7),true,(120867/1000000)⟩, ⟨areaIndex (1,5,7),true,(13867/125000)⟩, ⟨areaIndex (1,4,7),true,(4511/31250)⟩,
   ⟨areaIndex (0,2,7),true,(54569/500000)⟩, ⟨areaIndex (0,2,9),true,(11523/100000)⟩, ⟨areaIndex (3,7,9),true,(123441/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 57,[282, 280, 13],⟨areaIndex (3,4,5),true,(34911/125000)⟩⟩, .regular ⟨.polynomial 21,[14, 275, 4],⟨areaIndex (4,5,9),true,(342221/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (0,1,3),false,(74909/125000)⟩⟩, .regular ⟨.polynomial 22,[35],⟨areaIndex (0,3,4),false,(86683/125000)⟩⟩,
   .regular ⟨.polynomial 23,[21],⟨areaIndex (1,3,4),false,(892713/1000000)⟩⟩, .regular ⟨.polynomial 24,[30],⟨areaIndex (2,4,9),false,(334841/500000)⟩⟩,
   .regular ⟨.polynomial 25,[28],⟨areaIndex (4,5,9),false,(692197/1000000)⟩⟩, .support 26 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [8, 4] ⟨areaIndex (1,3,9),true,(12817/100000)⟩,
   .support 51 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [35, 47] ⟨areaIndex (1,2,3),true,(62933/500000)⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (2,3,5),false,(90089/125000)⟩⟩,
   .regular ⟨.polynomial 28,[35],⟨areaIndex (2,3,4),false,(334841/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[282, 17, 325, 20, 45, 34, 291],⟨areaIndex (5,7,8),true,(122177/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(122177/1000000)⟩, ⟨areaIndex (2,3,4),false,(334841/500000)⟩, ⟨areaIndex (2,3,5),false,(90089/125000)⟩,
   ⟨areaIndex (1,2,3),true,(62933/500000)⟩, ⟨areaIndex (1,3,9),true,(12817/100000)⟩, ⟨areaIndex (4,5,9),false,(692197/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(334841/500000)⟩, ⟨areaIndex (1,3,4),false,(892713/1000000)⟩, ⟨areaIndex (0,3,4),false,(86683/125000)⟩,
   ⟨areaIndex (0,1,3),false,(74909/125000)⟩, ⟨areaIndex (4,5,9),true,(342221/1000000)⟩, ⟨areaIndex (3,4,5),true,(34911/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[278, 23, 318, 326, 324, 11, 10],⟨areaIndex (4,5,7),true,(28891/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[53, 48, 319, 49, 334, 40, 316],⟨areaIndex (1,2,7),true,(1966/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 34, 22, 315, 317, 307, 38],⟨areaIndex (2,7,9),true,(122023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[10, 297, 29, 41, 318, 308, 39],⟨areaIndex (2,8,9),true,(37263/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[271, 289, 28, 23, 42, 296, 295],⟨areaIndex (3,7,8),true,(11301/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[55, 52, 29, 313, 34, 32, 50],⟨areaIndex (0,4,7),true,(51381/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[56, 53, 30, 314, 336, 52, 47],⟨areaIndex (0,5,7),true,(1337/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 24, 307, 25, 340, 51, 337],⟨areaIndex (0,1,7),true,(60277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[14, 294, 4, 310, 30, 284],⟨areaIndex (0,8,9),false,(619683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[15, 295, 5, 311, 12, 16, 13],⟨areaIndex (1,3,8),false,(60949/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[16, 296, 6, 312, 325, 278],⟨areaIndex (1,8,9),false,(633003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[17, 297, 7, 313, 48, 21],⟨areaIndex (4,5,8),true,(23349/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(23349/250000)⟩, ⟨areaIndex (1,8,9),false,(633003/1000000)⟩, ⟨areaIndex (1,3,8),false,(60949/100000)⟩,
   ⟨areaIndex (0,8,9),false,(619683/1000000)⟩, ⟨areaIndex (0,1,7),true,(60277/500000)⟩, ⟨areaIndex (0,5,7),true,(1337/10000)⟩,
   ⟨areaIndex (0,4,7),true,(51381/250000)⟩, ⟨areaIndex (3,7,8),true,(11301/100000)⟩, ⟨areaIndex (2,8,9),true,(37263/200000)⟩,
   ⟨areaIndex (2,7,9),true,(122023/1000000)⟩, ⟨areaIndex (1,2,7),true,(1966/15625)⟩, ⟨areaIndex (4,5,7),true,(28891/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[277, 0, 304, 306, 338, 6, 5],⟨areaIndex (0,7,8),true,(14727/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[278, 1, 305, 307, 36, 43, 298],⟨areaIndex (7,8,9),true,(134827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[56, 0, 300, 302, 338, 7, 55],⟨areaIndex (0,5,8),true,(67829/500000)⟩⟩, .regular ⟨.polynomial 29,[2, 303],⟨areaIndex (0,4,9),true,(358833/500000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 342, 329],⟨areaIndex (0,1,3),true,(153277/500000)⟩⟩, .regular ⟨.polynomial 31,[38, 11, 320],⟨areaIndex (0,2,4),true,(203831/500000)⟩⟩,
   .regular ⟨.polynomial 0,[294, 12, 336],⟨areaIndex (4,7,9),false,(581613/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 337, 304],⟨areaIndex (0,5,9),true,(3197/10000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 40, 323],⟨areaIndex (1,2,4),true,(45397/125000)⟩⟩, .regular ⟨.polynomial 35,[19, 329, 318],⟨areaIndex (1,2,8),true,(19489/62500)⟩⟩,
   .regular ⟨.polynomial 36,[335, 330, 17],⟨areaIndex (1,3,8),true,(29901/100000)⟩⟩, .regular ⟨.polynomial 37,[326, 323, 22],⟨areaIndex (2,4,5),true,(66091/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(66091/200000)⟩, ⟨areaIndex (1,3,8),true,(29901/100000)⟩, ⟨areaIndex (1,2,8),true,(19489/62500)⟩,
   ⟨areaIndex (1,2,4),true,(45397/125000)⟩, ⟨areaIndex (0,5,9),true,(3197/10000)⟩, ⟨areaIndex (4,7,9),false,(581613/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(203831/500000)⟩, ⟨areaIndex (0,1,3),true,(153277/500000)⟩, ⟨areaIndex (0,4,9),true,(358833/500000)⟩,
   ⟨areaIndex (0,5,8),true,(67829/500000)⟩, ⟨areaIndex (7,8,9),true,(134827/1000000)⟩, ⟨areaIndex (0,7,8),true,(14727/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 38,[326, 20, 310],⟨areaIndex (2,4,9),true,(74463/200000)⟩⟩, .regular ⟨.polynomial 39,[325, 322, 25],⟨areaIndex (2,5,8),true,(308177/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[326, 23, 311],⟨areaIndex (2,5,9),true,(308023/1000000)⟩⟩, .regular ⟨.polynomial 54,[321, 319, 15],⟨areaIndex (3,4,5),true,(69849/250000)⟩⟩,
   .regular ⟨.polynomial 41,[322, 23, 316],⟨areaIndex (3,4,7),true,(29901/100000)⟩⟩, .regular ⟨.polynomial 55,[17, 315, 44],⟨areaIndex (4,5,9),true,(342329/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[318, 316, 16],⟨areaIndex (4,7,9),true,(320827/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 59, 361, 345, 302],⟨areaIndex (0,1,4),true,(107369/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 4, 356, 346, 40],⟨areaIndex (1,4,5),true,(13633/100000)⟩⟩, .regular ⟨.polynomial 3,[15, 319, 17, 335, 39],⟨areaIndex (0,4,8),true,(39069/250000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 328, 348, 336, 35],⟨areaIndex (1,4,8),true,(36703/250000)⟩⟩, .regular ⟨.polynomial 56,[11, 321, 337, 5, 41],⟨areaIndex (4,5,8),true,(9343/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(9343/100000)⟩, ⟨areaIndex (1,4,8),true,(36703/250000)⟩, ⟨areaIndex (0,4,8),true,(39069/250000)⟩,
   ⟨areaIndex (1,4,5),true,(13633/100000)⟩, ⟨areaIndex (0,1,4),true,(107369/1000000)⟩, ⟨areaIndex (4,7,9),true,(320827/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(342329/1000000)⟩, ⟨areaIndex (3,4,7),true,(29901/100000)⟩, ⟨areaIndex (3,4,5),true,(69849/250000)⟩,
   ⟨areaIndex (2,5,9),true,(308023/1000000)⟩, ⟨areaIndex (2,5,8),true,(308177/1000000)⟩, ⟨areaIndex (2,4,9),true,(74463/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 53,[28, 5, 354, 56, 48],⟨areaIndex (1,7,9),true,(55849/500000)⟩⟩, .regular ⟨.polynomial 5,[363, 6, 355, 8, 49],⟨areaIndex (3,7,9),true,(123581/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[367, 13, 22, 353, 306],⟨areaIndex (0,2,9),true,(28831/250000)⟩⟩, .regular ⟨.polynomial 46,[18, 357, 14, 31, 354, 33, 307],⟨areaIndex (0,2,7),true,(6833/62500)⟩⟩,
   .regular ⟨.polynomial 9,[328, 369, 348, 24, 5, 358, 31],⟨areaIndex (1,4,7),true,(144407/1000000)⟩⟩, .regular ⟨.polynomial 48,[355, 38, 334, 39, 45, 344, 309],⟨areaIndex (2,3,7),true,(24221/200000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 368, 366, 355, 372, 13, 281],⟨areaIndex (3,5,7),true,(160573/1000000)⟩⟩, .regular ⟨.polynomial 12,[367, 334, 23, 337, 27, 335, 48],⟨areaIndex (0,3,8),true,(15187/100000)⟩⟩,
   .regular ⟨.polynomial 13,[337, 29, 28, 336, 57, 8, 52],⟨areaIndex (5,8,9),true,(156129/1000000)⟩⟩, .regular ⟨.polynomial 15,[1, 11, 339],⟨areaIndex (0,3,4),true,(200573/500000)⟩⟩,
   .regular ⟨.polynomial 16,[372, 364, 8],⟨areaIndex (0,3,9),true,(309581/1000000)⟩⟩, .regular ⟨.polynomial 50,[323, 365, 16],⟨areaIndex (0,4,7),false,(46631/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(46631/100000)⟩, ⟨areaIndex (0,3,9),true,(309581/1000000)⟩, ⟨areaIndex (0,3,4),true,(200573/500000)⟩,
   ⟨areaIndex (5,8,9),true,(156129/1000000)⟩, ⟨areaIndex (0,3,8),true,(15187/100000)⟩, ⟨areaIndex (3,5,7),true,(160573/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(24221/200000)⟩, ⟨areaIndex (1,4,7),true,(144407/1000000)⟩, ⟨areaIndex (0,2,7),true,(6833/62500)⟩,
   ⟨areaIndex (0,2,9),true,(28831/250000)⟩, ⟨areaIndex (3,7,9),true,(123581/1000000)⟩, ⟨areaIndex (1,7,9),true,(55849/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 57,[342, 340, 12],⟨areaIndex (3,4,5),true,(27943/100000)⟩⟩, .regular ⟨.polynomial 21,[13, 335, 4],⟨areaIndex (4,5,9),true,(342559/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (0,1,3),false,(299427/500000)⟩⟩, .regular ⟨.polynomial 22,[34],⟨areaIndex (0,3,4),false,(346723/500000)⟩⟩,
   .regular ⟨.polynomial 23,[20],⟨areaIndex (1,3,4),false,(892631/1000000)⟩⟩, .regular ⟨.polynomial 24,[29],⟨areaIndex (2,4,9),false,(133909/200000)⟩⟩,
   .regular ⟨.polynomial 25,[27],⟨areaIndex (4,5,9),false,(691977/1000000)⟩⟩, .support 26 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [8, 4] ⟨areaIndex (1,3,9),true,(25671/200000)⟩,
   .support 51 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [34, 46] ⟨areaIndex (1,2,3),true,(126043/1000000)⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (2,3,5),false,(72057/100000)⟩⟩,
   .regular ⟨.polynomial 28,[34],⟨areaIndex (2,3,4),false,(133909/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[342, 17, 385, 19, 44, 33, 351],⟨areaIndex (5,7,8),true,(122263/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(122263/1000000)⟩, ⟨areaIndex (2,3,4),false,(133909/200000)⟩, ⟨areaIndex (2,3,5),false,(72057/100000)⟩,
   ⟨areaIndex (1,2,3),true,(126043/1000000)⟩, ⟨areaIndex (1,3,9),true,(25671/200000)⟩, ⟨areaIndex (4,5,9),false,(691977/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(133909/200000)⟩, ⟨areaIndex (1,3,4),false,(892631/1000000)⟩, ⟨areaIndex (0,3,4),false,(346723/500000)⟩,
   ⟨areaIndex (0,1,3),false,(299427/500000)⟩, ⟨areaIndex (4,5,9),true,(342559/1000000)⟩, ⟨areaIndex (3,4,5),true,(27943/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[338, 22, 378, 386, 384, 11, 10],⟨areaIndex (4,5,7),true,(144511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[52, 47, 379, 48, 394, 39, 376],⟨areaIndex (1,2,7),true,(1573/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 33, 21, 375, 377, 367, 37],⟨areaIndex (2,7,9),true,(1221/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[10, 357, 28, 40, 378, 368, 38],⟨areaIndex (2,8,9),true,(186563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[53, 50, 27, 372, 32, 30, 48],⟨areaIndex (0,4,7),true,(205663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[54, 51, 28, 373, 395, 50, 45],⟨areaIndex (0,5,7),true,(133833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 23, 366, 24, 399, 49, 396],⟨areaIndex (0,1,7),true,(60281/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[13, 353, 3, 369, 28, 343],⟨areaIndex (0,8,9),false,(19363/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[14, 354, 4, 370, 11, 15, 12],⟨areaIndex (1,3,8),false,(304661/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[15, 355, 5, 371, 384, 337],⟨areaIndex (1,8,9),false,(632949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[16, 356, 6, 372, 46, 20],⟨areaIndex (4,5,8),true,(93481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[336, 0, 363, 365, 397, 6, 5],⟨areaIndex (0,7,8),true,(5893/50000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(5893/50000)⟩, ⟨areaIndex (4,5,8),true,(93481/1000000)⟩, ⟨areaIndex (1,8,9),false,(632949/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(304661/500000)⟩, ⟨areaIndex (0,8,9),false,(19363/31250)⟩, ⟨areaIndex (0,1,7),true,(60281/500000)⟩,
   ⟨areaIndex (0,5,7),true,(133833/1000000)⟩, ⟨areaIndex (0,4,7),true,(205663/1000000)⟩, ⟨areaIndex (2,8,9),true,(186563/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(1221/10000)⟩, ⟨areaIndex (1,2,7),true,(1573/12500)⟩, ⟨areaIndex (4,5,7),true,(144511/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[337, 1, 364, 366, 34, 41, 357],⟨areaIndex (7,8,9),true,(134877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[54, 0, 359, 361, 397, 7, 53],⟨areaIndex (0,5,8),true,(67889/500000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 362],⟨areaIndex (0,4,9),true,(71771/100000)⟩⟩, .regular ⟨.polynomial 30,[8, 401, 388],⟨areaIndex (0,1,3),true,(153281/500000)⟩⟩,
   .regular ⟨.polynomial 31,[36, 11, 379],⟨areaIndex (0,2,4),true,(407991/1000000)⟩⟩, .regular ⟨.polynomial 0,[353, 12, 395],⟨areaIndex (4,7,9),false,(290737/500000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 396, 363],⟨areaIndex (0,5,9),true,(319833/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 38, 382],⟨areaIndex (1,2,4),true,(363247/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 388, 377],⟨areaIndex (1,2,8),true,(1949/6250)⟩⟩, .regular ⟨.polynomial 37,[384, 381, 20],⟨areaIndex (2,4,5),true,(330511/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[384, 18, 368],⟨areaIndex (2,4,9),true,(372563/1000000)⟩⟩, .regular ⟨.polynomial 39,[383, 380, 23],⟨areaIndex (2,5,8),true,(308263/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(308263/1000000)⟩, ⟨areaIndex (2,4,9),true,(372563/1000000)⟩, ⟨areaIndex (2,4,5),true,(330511/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(1949/6250)⟩, ⟨areaIndex (1,2,4),true,(363247/1000000)⟩, ⟨areaIndex (0,5,9),true,(319833/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(290737/500000)⟩, ⟨areaIndex (0,2,4),true,(407991/1000000)⟩, ⟨areaIndex (0,1,3),true,(153281/500000)⟩,
   ⟨areaIndex (0,4,9),true,(71771/100000)⟩, ⟨areaIndex (0,5,8),true,(67889/500000)⟩, ⟨areaIndex (7,8,9),true,(134877/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 40,[384, 21, 369],⟨areaIndex (2,5,9),true,(3081/10000)⟩⟩, .regular ⟨.polynomial 54,[379, 377, 14],⟨areaIndex (3,4,5),true,(279481/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[15, 372, 41],⟨areaIndex (4,5,9),true,(34261/100000)⟩⟩, .regular ⟨.polynomial 42,[375, 373, 14],⟨areaIndex (4,7,9),true,(320877/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 55, 418, 402, 359],⟨areaIndex (0,1,4),true,(107391/1000000)⟩⟩, .regular ⟨.polynomial 43,[0, 3, 413, 403, 37],⟨areaIndex (1,4,5),true,(34089/250000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 376, 15, 392, 36],⟨areaIndex (0,4,8),true,(3909/25000)⟩⟩, .regular ⟨.polynomial 44,[11, 385, 405, 393, 32],⟨areaIndex (1,4,8),true,(146851/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 378, 394, 5, 38],⟨areaIndex (4,5,8),true,(11687/125000)⟩⟩, .regular ⟨.polynomial 53,[26, 5, 411, 52, 45],⟨areaIndex (1,7,9),true,(111761/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[420, 6, 412, 65, 46],⟨areaIndex (3,7,9),true,(123629/1000000)⟩⟩, .regular ⟨.polynomial 6,[424, 12, 20, 410, 363],⟨areaIndex (0,2,9),true,(23071/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(23071/200000)⟩, ⟨areaIndex (3,7,9),true,(123629/1000000)⟩, ⟨areaIndex (1,7,9),true,(111761/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(11687/125000)⟩, ⟨areaIndex (1,4,8),true,(146851/1000000)⟩, ⟨areaIndex (0,4,8),true,(3909/25000)⟩,
   ⟨areaIndex (1,4,5),true,(34089/250000)⟩, ⟨areaIndex (0,1,4),true,(107391/1000000)⟩, ⟨areaIndex (4,7,9),true,(320877/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(34261/100000)⟩, ⟨areaIndex (3,4,5),true,(279481/1000000)⟩, ⟨areaIndex (2,5,9),true,(3081/10000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 46,[16, 414, 13, 29, 411, 31, 364],⟨areaIndex (0,2,7),true,(109387/1000000)⟩⟩, .regular ⟨.polynomial 9,[385, 426, 405, 22, 5, 415, 29],⟨areaIndex (1,4,7),true,(28887/200000)⟩⟩,
   .regular ⟨.polynomial 48,[412, 35, 391, 36, 42, 401, 366],⟨areaIndex (2,3,7),true,(60593/500000)⟩⟩, .regular ⟨.polynomial 49,[9, 425, 423, 412, 429, 70, 338],⟨areaIndex (3,5,7),true,(160581/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[424, 391, 21, 394, 25, 392, 45],⟨areaIndex (0,3,8),true,(75971/500000)⟩⟩, .regular ⟨.polynomial 58,[21, 392, 18, 78, 416, 395, 369],⟨areaIndex (2,3,8),true,(172011/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[395, 28, 27, 394, 55, 9, 50],⟨areaIndex (5,8,9),true,(156203/1000000)⟩⟩, .regular ⟨.polynomial 15,[2, 12, 397],⟨areaIndex (0,3,4),true,(200651/500000)⟩⟩,
   .regular ⟨.polynomial 16,[430, 422, 9],⟨areaIndex (0,3,9),true,(309629/1000000)⟩⟩, .regular ⟨.polynomial 50,[381, 423, 17],⟨areaIndex (0,4,7),false,(23313/50000)⟩⟩,
   .regular ⟨.polynomial 59,[44, 8, 409],⟨areaIndex (1,2,4),true,(14531/40000)⟩⟩, .regular ⟨.polynomial 57,[401, 399, 14],⟨areaIndex (3,4,5),true,(34937/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(34937/125000)⟩, ⟨areaIndex (1,2,4),true,(14531/40000)⟩, ⟨areaIndex (0,4,7),false,(23313/50000)⟩,
   ⟨areaIndex (0,3,9),true,(309629/1000000)⟩, ⟨areaIndex (0,3,4),true,(200651/500000)⟩, ⟨areaIndex (5,8,9),true,(156203/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(172011/1000000)⟩, ⟨areaIndex (0,3,8),true,(75971/500000)⟩, ⟨areaIndex (3,5,7),true,(160581/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(60593/500000)⟩, ⟨areaIndex (1,4,7),true,(28887/200000)⟩, ⟨areaIndex (0,2,7),true,(109387/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 21,[15, 394, 5],⟨areaIndex (4,5,9),true,(342699/1000000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (0,1,3),false,(299349/500000)⟩⟩,
   .regular ⟨.polynomial 22,[34],⟨areaIndex (0,3,4),false,(346719/500000)⟩⟩, .regular ⟨.polynomial 23,[22],⟨areaIndex (1,3,4),false,(892609/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[30],⟨areaIndex (2,4,9),false,(669489/1000000)⟩⟩, .regular ⟨.polynomial 25,[28],⟨areaIndex (4,5,9),false,(6919/10000)⟩⟩,
   .support 26 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [9, 4] ⟨areaIndex (1,3,9),true,(64211/500000)⟩, .support 51 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [34, 46] ⟨areaIndex (1,2,3),true,(126101/1000000)⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (2,3,5),false,(90063/125000)⟩⟩, .regular ⟨.polynomial 28,[35],⟨areaIndex (2,3,4),false,(669489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[401, 19, 444, 21, 44, 34, 410],⟨areaIndex (5,7,8),true,(122293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[397, 24, 437, 445, 443, 11, 10],⟨areaIndex (4,5,7),true,(18067/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(18067/125000)⟩, ⟨areaIndex (5,7,8),true,(122293/1000000)⟩, ⟨areaIndex (2,3,4),false,(669489/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(90063/125000)⟩, ⟨areaIndex (1,2,3),true,(126101/1000000)⟩, ⟨areaIndex (1,3,9),true,(64211/500000)⟩,
   ⟨areaIndex (4,5,9),false,(6919/10000)⟩, ⟨areaIndex (2,4,9),false,(669489/1000000)⟩, ⟨areaIndex (1,3,4),false,(892609/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(346719/500000)⟩, ⟨areaIndex (0,1,3),false,(299349/500000)⟩, ⟨areaIndex (4,5,9),true,(342699/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[52, 47, 438, 48, 453, 39, 435],⟨areaIndex (1,2,7),true,(62923/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 92, 23, 434, 436, 426, 38],⟨areaIndex (2,7,9),true,(122127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[10, 416, 30, 99, 437, 427, 39],⟨areaIndex (2,8,9),true,(186649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[53, 50, 29, 431, 34, 32, 48],⟨areaIndex (0,4,7),true,(12857/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[54, 51, 30, 432, 454, 50, 45],⟨areaIndex (0,5,7),true,(66941/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[7, 419, 427, 23, 18, 439],⟨areaIndex (1,4,8),true,(36717/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 26, 426, 27, 459, 50, 456],⟨areaIndex (0,1,7),true,(24113/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[14, 413, 4, 429, 31, 403],⟨areaIndex (0,8,9),false,(61959/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[15, 414, 5, 430, 12, 16, 13],⟨areaIndex (1,3,8),false,(121853/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[16, 415, 6, 431, 444, 397],⟨areaIndex (1,8,9),false,(632927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[17, 416, 7, 432, 48, 21],⟨areaIndex (4,5,8),true,(23379/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[396, 0, 423, 425, 457, 7, 6],⟨areaIndex (0,7,8),true,(29469/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(29469/250000)⟩, ⟨areaIndex (4,5,8),true,(23379/250000)⟩, ⟨areaIndex (1,8,9),false,(632927/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(121853/200000)⟩, ⟨areaIndex (0,8,9),false,(61959/100000)⟩, ⟨areaIndex (0,1,7),true,(24113/200000)⟩,
   ⟨areaIndex (1,4,8),true,(36717/250000)⟩, ⟨areaIndex (0,5,7),true,(66941/500000)⟩, ⟨areaIndex (0,4,7),true,(12857/62500)⟩,
   ⟨areaIndex (2,8,9),true,(186649/1000000)⟩, ⟨areaIndex (2,7,9),true,(122127/1000000)⟩, ⟨areaIndex (1,2,7),true,(62923/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[397, 1, 424, 426, 37, 44, 417],⟨areaIndex (7,8,9),true,(26979/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[55, 0, 419, 421, 457, 8, 54],⟨areaIndex (0,5,8),true,(135817/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 422],⟨areaIndex (0,4,9),true,(358863/500000)⟩⟩, .regular ⟨.polynomial 30,[8, 461, 448],⟨areaIndex (0,1,3),true,(61313/200000)⟩⟩,
   .regular ⟨.polynomial 31,[39, 12, 439],⟨areaIndex (0,2,4),true,(408099/1000000)⟩⟩, .regular ⟨.polynomial 0,[413, 13, 455],⟨areaIndex (4,7,9),false,(23257/40000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 456, 423],⟨areaIndex (0,5,9),true,(159941/500000)⟩⟩, .regular ⟨.polynomial 34,[18, 41, 442],⟨areaIndex (1,2,4),true,(363281/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[19, 448, 437],⟨areaIndex (1,2,8),true,(155923/500000)⟩⟩, .regular ⟨.polynomial 37,[444, 441, 21],⟨areaIndex (2,4,5),true,(41317/125000)⟩⟩,
   .regular ⟨.polynomial 38,[444, 19, 428],⟨areaIndex (2,4,9),true,(372649/1000000)⟩⟩, .regular ⟨.polynomial 39,[443, 440, 24],⟨areaIndex (2,5,8),true,(308293/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(308293/1000000)⟩, ⟨areaIndex (2,4,9),true,(372649/1000000)⟩, ⟨areaIndex (2,4,5),true,(41317/125000)⟩,
   ⟨areaIndex (1,2,8),true,(155923/500000)⟩, ⟨areaIndex (1,2,4),true,(363281/1000000)⟩, ⟨areaIndex (0,5,9),true,(159941/500000)⟩,
   ⟨areaIndex (4,7,9),false,(23257/40000)⟩, ⟨areaIndex (0,2,4),true,(408099/1000000)⟩, ⟨areaIndex (0,1,3),true,(61313/200000)⟩,
   ⟨areaIndex (0,4,9),true,(358863/500000)⟩, ⟨areaIndex (0,5,8),true,(135817/1000000)⟩, ⟨areaIndex (7,8,9),true,(26979/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 40,[444, 22, 429],⟨areaIndex (2,5,9),true,(308127/1000000)⟩⟩, .regular ⟨.polynomial 54,[439, 437, 14],⟨areaIndex (3,4,5),true,(69879/250000)⟩⟩,
   .regular ⟨.polynomial 55,[15, 432, 43],⟨areaIndex (4,5,9),true,(342719/1000000)⟩⟩, .regular ⟨.polynomial 42,[435, 433, 14],⟨areaIndex (4,7,9),true,(64179/200000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 58, 478, 462, 419],⟨areaIndex (0,1,4),true,(107399/1000000)⟩⟩, .regular ⟨.polynomial 43,[0, 3, 473, 463, 38],⟨areaIndex (1,4,5),true,(68183/500000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 436, 15, 452, 37],⟨areaIndex (0,4,8),true,(15639/100000)⟩⟩, .regular ⟨.polynomial 56,[9, 437, 453, 4, 38],⟨areaIndex (4,5,8),true,(93523/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 4, 470, 54, 46],⟨areaIndex (1,7,9),true,(22357/200000)⟩⟩, .regular ⟨.polynomial 5,[479, 5, 471, 124, 47],⟨areaIndex (3,7,9),true,(24729/200000)⟩⟩,
   .regular ⟨.polynomial 6,[483, 11, 19, 469, 422],⟨areaIndex (0,2,9),true,(115367/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 473, 12, 28, 470, 31, 423],⟨areaIndex (0,2,7),true,(3419/31250)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(3419/31250)⟩, ⟨areaIndex (0,2,9),true,(115367/1000000)⟩, ⟨areaIndex (3,7,9),true,(24729/200000)⟩,
   ⟨areaIndex (1,7,9),true,(22357/200000)⟩, ⟨areaIndex (4,5,8),true,(93523/1000000)⟩, ⟨areaIndex (0,4,8),true,(15639/100000)⟩,
   ⟨areaIndex (1,4,5),true,(68183/500000)⟩, ⟨areaIndex (0,1,4),true,(107399/1000000)⟩, ⟨areaIndex (4,7,9),true,(64179/200000)⟩,
   ⟨areaIndex (4,5,9),true,(342719/1000000)⟩, ⟨areaIndex (3,4,5),true,(69879/250000)⟩, ⟨areaIndex (2,5,9),true,(308127/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 9,[444, 485, 464, 21, 30, 474, 28],⟨areaIndex (1,4,7),true,(72223/500000)⟩⟩, .regular ⟨.polynomial 48,[471, 35, 450, 36, 42, 460, 425],⟨areaIndex (2,3,7),true,(60607/500000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 484, 482, 471, 488, 129, 397],⟨areaIndex (3,5,7),true,(20073/125000)⟩⟩, .regular ⟨.polynomial 12,[483, 450, 20, 453, 24, 451, 45],⟨areaIndex (0,3,8),true,(151967/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[453, 26, 25, 452, 55, 8, 49],⟨areaIndex (5,8,9),true,(156231/1000000)⟩⟩, .regular ⟨.polynomial 15,[1, 10, 455],⟨areaIndex (0,3,4),true,(401357/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[488, 480, 8],⟨areaIndex (0,3,9),true,(61929/200000)⟩⟩, .regular ⟨.polynomial 50,[439, 481, 15],⟨areaIndex (0,4,7),false,(233121/500000)⟩⟩,
   .regular ⟨.polynomial 57,[458, 456, 12],⟨areaIndex (3,4,5),true,(279523/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 451, 4],⟨areaIndex (4,5,9),true,(171377/500000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (0,1,3),false,(598643/1000000)⟩⟩, .regular ⟨.polynomial 22,[31],⟨areaIndex (0,3,4),false,(138687/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(138687/200000)⟩, ⟨areaIndex (0,1,3),false,(598643/1000000)⟩, ⟨areaIndex (4,5,9),true,(171377/500000)⟩,
   ⟨areaIndex (3,4,5),true,(279523/1000000)⟩, ⟨areaIndex (0,4,7),false,(233121/500000)⟩, ⟨areaIndex (0,3,9),true,(61929/200000)⟩,
   ⟨areaIndex (0,3,4),true,(401357/1000000)⟩, ⟨areaIndex (5,8,9),true,(156231/1000000)⟩, ⟨areaIndex (0,3,8),true,(151967/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(20073/125000)⟩, ⟨areaIndex (2,3,7),true,(60607/500000)⟩, ⟨areaIndex (1,4,7),true,(72223/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 23,[19],⟨areaIndex (1,3,4),false,(892601/1000000)⟩⟩, .regular ⟨.polynomial 24,[27],⟨areaIndex (2,4,9),false,(83683/125000)⟩⟩,
   .regular ⟨.polynomial 25,[25],⟨areaIndex (4,5,9),false,(691873/1000000)⟩⟩, .support 26 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [8, 4] ⟨areaIndex (1,3,9),true,(25689/200000)⟩,
   .support 51 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [31, 43] ⟨areaIndex (1,2,3),true,(3153/25000)⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (2,3,5),false,(720477/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[32],⟨areaIndex (2,3,4),false,(83683/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[458, 17, 501, 19, 41, 31, 467],⟨areaIndex (5,7,8),true,(122303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[454, 22, 494, 502, 500, 11, 10],⟨areaIndex (4,5,7),true,(28909/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[49, 44, 495, 45, 510, 36, 492],⟨areaIndex (1,2,7),true,(15731/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 149, 21, 491, 493, 483, 35],⟨areaIndex (2,7,9),true,(15267/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[10, 473, 53, 156, 494, 484, 36],⟨areaIndex (2,8,9),true,(93339/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(93339/500000)⟩, ⟨areaIndex (2,7,9),true,(15267/125000)⟩, ⟨areaIndex (1,2,7),true,(15731/125000)⟩,
   ⟨areaIndex (4,5,7),true,(28909/200000)⟩, ⟨areaIndex (5,7,8),true,(122303/1000000)⟩, ⟨areaIndex (2,3,4),false,(83683/125000)⟩,
   ⟨areaIndex (2,3,5),false,(720477/1000000)⟩, ⟨areaIndex (1,2,3),true,(3153/25000)⟩, ⟨areaIndex (1,3,9),true,(25689/200000)⟩,
   ⟨areaIndex (4,5,9),false,(691873/1000000)⟩, ⟨areaIndex (2,4,9),false,(83683/125000)⟩, ⟨areaIndex (1,3,4),false,(892601/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[50, 47, 27, 488, 31, 29, 45],⟨areaIndex (0,4,7),true,(20573/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[51, 48, 28, 489, 511, 47, 42],⟨areaIndex (0,5,7),true,(133899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 23, 482, 24, 515, 46, 512],⟨areaIndex (0,1,7),true,(120567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[13, 469, 3, 485, 28, 459],⟨areaIndex (0,8,9),false,(619579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[14, 470, 4, 486, 11, 15, 12],⟨areaIndex (1,3,8),false,(609243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[15, 471, 5, 487, 500, 453],⟨areaIndex (1,8,9),false,(316459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[16, 472, 6, 488, 44, 20],⟨areaIndex (4,5,8),true,(93531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[452, 0, 479, 481, 513, 6, 5],⟨areaIndex (0,7,8),true,(58941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[453, 1, 480, 482, 34, 40, 473],⟨areaIndex (7,8,9),true,(134901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[51, 0, 475, 477, 513, 7, 50],⟨areaIndex (0,5,8),true,(16979/125000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 478],⟨areaIndex (0,4,9),true,(179433/250000)⟩⟩, .regular ⟨.polynomial 30,[8, 517, 504],⟨areaIndex (0,1,3),true,(306567/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(306567/1000000)⟩, ⟨areaIndex (0,4,9),true,(179433/250000)⟩, ⟨areaIndex (0,5,8),true,(16979/125000)⟩,
   ⟨areaIndex (7,8,9),true,(134901/1000000)⟩, ⟨areaIndex (0,7,8),true,(58941/500000)⟩, ⟨areaIndex (4,5,8),true,(93531/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(316459/500000)⟩, ⟨areaIndex (1,3,8),false,(609243/1000000)⟩, ⟨areaIndex (0,8,9),false,(619579/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(120567/1000000)⟩, ⟨areaIndex (0,5,7),true,(133899/1000000)⟩, ⟨areaIndex (0,4,7),true,(20573/100000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 31,[36, 11, 495],⟨areaIndex (0,2,4),true,(204069/500000)⟩⟩, .regular ⟨.polynomial 0,[469, 12, 511],⟨areaIndex (4,7,9),false,(581407/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 512, 479],⟨areaIndex (0,5,9),true,(319899/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 38, 498],⟨areaIndex (1,2,4),true,(181647/500000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 504, 493],⟨areaIndex (1,2,8),true,(38981/125000)⟩⟩, .regular ⟨.polynomial 37,[500, 497, 20],⟨areaIndex (2,4,5),true,(66109/200000)⟩⟩,
   .regular ⟨.polynomial 38,[500, 18, 484],⟨areaIndex (2,4,9),true,(186339/500000)⟩⟩, .regular ⟨.polynomial 39,[499, 496, 23],⟨areaIndex (2,5,8),true,(308303/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[500, 21, 485],⟨areaIndex (2,5,9),true,(38517/125000)⟩⟩, .regular ⟨.polynomial 54,[495, 493, 14],⟨areaIndex (3,4,5),true,(279531/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[15, 488, 41],⟨areaIndex (4,5,9),true,(171381/500000)⟩⟩, .regular ⟨.polynomial 42,[491, 489, 14],⟨areaIndex (4,7,9),true,(320901/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(320901/1000000)⟩, ⟨areaIndex (4,5,9),true,(171381/500000)⟩, ⟨areaIndex (3,4,5),true,(279531/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(38517/125000)⟩, ⟨areaIndex (2,5,8),true,(308303/1000000)⟩, ⟨areaIndex (2,4,9),true,(186339/500000)⟩,
   ⟨areaIndex (2,4,5),true,(66109/200000)⟩, ⟨areaIndex (1,2,8),true,(38981/125000)⟩, ⟨areaIndex (1,2,4),true,(181647/500000)⟩,
   ⟨areaIndex (0,5,9),true,(319899/1000000)⟩, ⟨areaIndex (4,7,9),false,(581407/1000000)⟩, ⟨areaIndex (0,2,4),true,(204069/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 52,[12, 54, 534, 518, 475],⟨areaIndex (0,1,4),true,(107403/1000000)⟩⟩, .regular ⟨.polynomial 43,[0, 3, 529, 519, 37],⟨areaIndex (1,4,5),true,(136371/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 492, 15, 508, 36],⟨areaIndex (0,4,8),true,(78201/500000)⟩⟩, .regular ⟨.polynomial 44,[11, 501, 521, 509, 32],⟨areaIndex (1,4,8),true,(36719/250000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 494, 510, 5, 38],⟨areaIndex (4,5,8),true,(93533/1000000)⟩⟩, .regular ⟨.polynomial 53,[26, 5, 527, 52, 45],⟨areaIndex (1,7,9),true,(22359/200000)⟩⟩,
   .regular ⟨.polynomial 5,[536, 6, 528, 181, 46],⟨areaIndex (3,7,9),true,(123651/1000000)⟩⟩, .regular ⟨.polynomial 6,[540, 12, 20, 526, 479],⟨areaIndex (0,2,9),true,(11537/100000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 530, 13, 29, 527, 31, 480],⟨areaIndex (0,2,7),true,(13677/125000)⟩⟩, .regular ⟨.polynomial 9,[501, 542, 521, 22, 5, 531, 29],⟨areaIndex (1,4,7),true,(144451/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[528, 35, 507, 36, 42, 517, 482],⟨areaIndex (2,3,7),true,(15153/125000)⟩⟩, .regular ⟨.polynomial 49,[9, 541, 539, 528, 545, 186, 454],⟨areaIndex (3,5,7),true,(80293/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(80293/500000)⟩, ⟨areaIndex (2,3,7),true,(15153/125000)⟩, ⟨areaIndex (1,4,7),true,(144451/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(13677/125000)⟩, ⟨areaIndex (0,2,9),true,(11537/100000)⟩, ⟨areaIndex (3,7,9),true,(123651/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(22359/200000)⟩, ⟨areaIndex (4,5,8),true,(93533/1000000)⟩, ⟨areaIndex (1,4,8),true,(36719/250000)⟩,
   ⟨areaIndex (0,4,8),true,(78201/500000)⟩, ⟨areaIndex (1,4,5),true,(136371/1000000)⟩, ⟨areaIndex (0,1,4),true,(107403/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 12,[540, 507, 21, 510, 25, 508, 45],⟨areaIndex (0,3,8),true,(18997/125000)⟩⟩, .regular ⟨.polynomial 13,[510, 27, 26, 509, 54, 8, 49],⟨areaIndex (5,8,9),true,(156241/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[5, 37, 521],⟨areaIndex (0,2,4),true,(204073/500000)⟩⟩, .regular ⟨.polynomial 15,[2, 12, 513],⟨areaIndex (0,3,4),true,(200689/500000)⟩⟩,
   .regular ⟨.polynomial 16,[546, 538, 9],⟨areaIndex (0,3,9),true,(309651/1000000)⟩⟩, .regular ⟨.polynomial 50,[497, 539, 17],⟨areaIndex (0,4,7),false,(116559/250000)⟩⟩,
   .regular ⟨.polynomial 57,[516, 514, 13],⟨areaIndex (3,4,5),true,(279533/1000000)⟩⟩, .regular ⟨.polynomial 21,[14, 509, 5],⟨areaIndex (4,5,9),true,(171387/500000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (0,1,3),false,(299311/500000)⟩⟩, .regular ⟨.polynomial 22,[33],⟨areaIndex (0,3,4),false,(693433/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[21],⟨areaIndex (1,3,4),false,(892597/1000000)⟩⟩, .regular ⟨.polynomial 24,[29],⟨areaIndex (2,4,9),false,(133891/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(133891/200000)⟩, ⟨areaIndex (1,3,4),false,(892597/1000000)⟩, ⟨areaIndex (0,3,4),false,(693433/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(299311/500000)⟩, ⟨areaIndex (4,5,9),true,(171387/500000)⟩, ⟨areaIndex (3,4,5),true,(279533/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(116559/250000)⟩, ⟨areaIndex (0,3,9),true,(309651/1000000)⟩, ⟨areaIndex (0,3,4),true,(200689/500000)⟩,
   ⟨areaIndex (0,2,4),true,(204073/500000)⟩, ⟨areaIndex (5,8,9),true,(156241/1000000)⟩, ⟨areaIndex (0,3,8),true,(18997/125000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 25,[27],⟨areaIndex (4,5,9),false,(86483/125000)⟩⟩, .support 26 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [8, 4] ⟨areaIndex (1,3,9),true,(64227/500000)⟩,
   .support 51 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [33, 45] ⟨areaIndex (1,2,3),true,(7883/62500)⟩, .regular ⟨.polynomial 28,[33],⟨areaIndex (2,3,4),false,(133891/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[515, 17, 558, 19, 42, 32, 524],⟨areaIndex (5,7,8),true,(122307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[511, 22, 551, 559, 557, 10, 9],⟨areaIndex (4,5,7),true,(144549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[50, 45, 552, 46, 567, 37, 549],⟨areaIndex (1,2,7),true,(125849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 206, 21, 548, 550, 540, 36],⟨areaIndex (2,7,9),true,(122139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[9, 530, 28, 213, 551, 541, 37],⟨areaIndex (2,8,9),true,(2917/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[51, 48, 27, 545, 32, 30, 46],⟨areaIndex (0,4,7),true,(102869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[52, 49, 28, 546, 568, 48, 43],⟨areaIndex (0,5,7),true,(26781/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[11, 525, 2, 541, 20, 48],⟨areaIndex (0,4,8),true,(31281/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(31281/200000)⟩, ⟨areaIndex (0,5,7),true,(26781/200000)⟩, ⟨areaIndex (0,4,7),true,(102869/500000)⟩,
   ⟨areaIndex (2,8,9),true,(2917/15625)⟩, ⟨areaIndex (2,7,9),true,(122139/1000000)⟩, ⟨areaIndex (1,2,7),true,(125849/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(144549/1000000)⟩, ⟨areaIndex (5,7,8),true,(122307/1000000)⟩, ⟨areaIndex (2,3,4),false,(133891/200000)⟩,
   ⟨areaIndex (1,2,3),true,(7883/62500)⟩, ⟨areaIndex (1,3,9),true,(64227/500000)⟩, ⟨areaIndex (4,5,9),false,(86483/125000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[12, 526, 3, 542, 28, 516],⟨areaIndex (0,8,9),false,(24783/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[13, 527, 4, 543, 10, 14, 11],⟨areaIndex (1,3,8),false,(304617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[14, 528, 5, 544, 557, 510],⟨areaIndex (1,8,9),false,(316457/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[15, 529, 6, 545, 15],⟨areaIndex (2,8,9),false,(96691/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[16, 530, 7, 546, 46, 20],⟨areaIndex (4,5,8),true,(2923/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[510, 0, 537, 539, 571, 7, 6],⟨areaIndex (0,7,8),true,(29471/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[511, 1, 538, 540, 25, 55, 51],⟨areaIndex (0,8,9),true,(94351/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[512, 2, 539, 541, 36, 43, 532],⟨areaIndex (7,8,9),true,(16863/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[54, 0, 534, 536, 572, 9, 53],⟨areaIndex (0,5,8),true,(135837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,5,9, true⟩,[55, 1, 535, 537, 20, 534],⟨areaIndex (5,8,9),false,(113913/250000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 538],⟨areaIndex (0,4,9),true,(358867/500000)⟩⟩, .regular ⟨.polynomial 31,[38, 13, 554],⟨areaIndex (0,2,4),true,(204077/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(204077/500000)⟩, ⟨areaIndex (0,4,9),true,(358867/500000)⟩, ⟨areaIndex (5,8,9),false,(113913/250000)⟩,
   ⟨areaIndex (0,5,8),true,(135837/1000000)⟩, ⟨areaIndex (7,8,9),true,(16863/125000)⟩, ⟨areaIndex (0,8,9),true,(94351/250000)⟩,
   ⟨areaIndex (0,7,8),true,(29471/250000)⟩, ⟨areaIndex (4,5,8),true,(2923/31250)⟩, ⟨areaIndex (2,8,9),false,(96691/200000)⟩,
   ⟨areaIndex (1,8,9),false,(316457/500000)⟩, ⟨areaIndex (1,3,8),false,(304617/500000)⟩, ⟨areaIndex (0,8,9),false,(24783/40000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 61,[35, 12, 546],⟨areaIndex (0,3,4),true,(401381/1000000)⟩⟩, .regular ⟨.polynomial 0,[529, 15, 571],⟨areaIndex (4,7,9),false,(581399/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[530, 7, 540],⟨areaIndex (0,4,8),false,(409733/1000000)⟩⟩, .regular ⟨.polynomial 33,[16, 573, 540],⟨areaIndex (0,5,9),true,(63981/200000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 42, 559],⟨areaIndex (1,2,4),true,(3633/10000)⟩⟩, .regular ⟨.polynomial 35,[22, 565, 554],⟨areaIndex (1,2,8),true,(311849/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[561, 558, 24],⟨areaIndex (2,4,5),true,(330549/1000000)⟩⟩, .regular ⟨.polynomial 38,[561, 22, 545],⟨areaIndex (2,4,9),true,(23293/62500)⟩⟩,
   .regular ⟨.polynomial 39,[560, 557, 27],⟨areaIndex (2,5,8),true,(308307/1000000)⟩⟩, .regular ⟨.polynomial 40,[561, 25, 546],⟨areaIndex (2,5,9),true,(308139/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[17, 548, 44],⟨areaIndex (4,5,9),true,(342777/1000000)⟩⟩, .regular ⟨.polynomial 42,[551, 549, 15],⟨areaIndex (4,7,9),true,(40113/125000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(40113/125000)⟩, ⟨areaIndex (4,5,9),true,(342777/1000000)⟩, ⟨areaIndex (2,5,9),true,(308139/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(308307/1000000)⟩, ⟨areaIndex (2,4,9),true,(23293/62500)⟩, ⟨areaIndex (2,4,5),true,(330549/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(311849/1000000)⟩, ⟨areaIndex (1,2,4),true,(3633/10000)⟩, ⟨areaIndex (0,5,9),true,(63981/200000)⟩,
   ⟨areaIndex (0,4,8),false,(409733/1000000)⟩, ⟨areaIndex (4,7,9),false,(581399/1000000)⟩, ⟨areaIndex (0,3,4),true,(401381/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 62,[72, 588, 594, 11, 503],⟨areaIndex (0,3,5),true,(5379/25000)⟩⟩, .regular ⟨.polynomial 52,[73, 59, 595, 579, 536],⟨areaIndex (0,1,4),true,(26851/250000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 552, 15, 568, 38],⟨areaIndex (0,4,8),true,(156407/1000000)⟩⟩, .regular ⟨.polynomial 44,[10, 561, 581, 569, 35],⟨areaIndex (1,4,8),true,(146879/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[9, 554, 570, 5, 40],⟨areaIndex (4,5,8),true,(93537/1000000)⟩⟩, .regular ⟨.polynomial 53,[86, 5, 587, 55, 47],⟨areaIndex (1,7,9),true,(55899/500000)⟩⟩,
   .regular ⟨.polynomial 5,[596, 6, 588, 241, 48],⟨areaIndex (3,7,9),true,(61827/500000)⟩⟩, .regular ⟨.polynomial 63,[50, 8, 15, 564, 547],⟨areaIndex (3,5,9),true,(154399/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 590, 12, 89, 587, 34, 540],⟨areaIndex (0,2,7),true,(109419/1000000)⟩⟩, .regular ⟨.polynomial 9,[561, 602, 581, 22, 5, 591, 32],⟨areaIndex (1,4,7),true,(36113/250000)⟩⟩,
   .regular ⟨.polynomial 48,[588, 38, 567, 39, 44, 577, 542],⟨areaIndex (2,3,7),true,(121227/1000000)⟩⟩, .regular ⟨.polynomial 12,[599, 566, 19, 569, 24, 567, 46],⟨areaIndex (0,3,8),true,(151979/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(151979/1000000)⟩, ⟨areaIndex (2,3,7),true,(121227/1000000)⟩, ⟨areaIndex (1,4,7),true,(36113/250000)⟩,
   ⟨areaIndex (0,2,7),true,(109419/1000000)⟩, ⟨areaIndex (3,5,9),true,(154399/1000000)⟩, ⟨areaIndex (3,7,9),true,(61827/500000)⟩,
   ⟨areaIndex (1,7,9),true,(55899/500000)⟩, ⟨areaIndex (4,5,8),true,(93537/1000000)⟩, ⟨areaIndex (1,4,8),true,(146879/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(156407/1000000)⟩, ⟨areaIndex (0,1,4),true,(26851/250000)⟩, ⟨areaIndex (0,3,5),true,(5379/25000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 64,[84, 7, 590, 27, 10, 568, 50],⟨areaIndex (1,5,8),true,(38341/200000)⟩⟩, .regular ⟨.polynomial 13,[570, 28, 26, 569, 56, 8, 51],⟨areaIndex (5,8,9),true,(31249/200000)⟩⟩,
   .regular ⟨.polynomial 65,[517, 27, 546],⟨areaIndex (0,1,9),false,(482571/1000000)⟩⟩, .regular ⟨.polynomial 60,[6, 41, 582],⟨areaIndex (0,2,4),true,(408157/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 13, 574],⟨areaIndex (0,3,4),true,(200693/500000)⟩⟩, .regular ⟨.polynomial 16,[607, 599, 10],⟨areaIndex (0,3,9),true,(154827/500000)⟩⟩,
   .regular ⟨.polynomial 50,[558, 600, 18],⟨areaIndex (0,4,7),false,(466233/1000000)⟩⟩, .regular ⟨.polynomial 59,[48, 9, 586],⟨areaIndex (1,2,4),true,(363301/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[578, 576, 15],⟨areaIndex (3,4,5),true,(279537/1000000)⟩⟩, .regular ⟨.polynomial 21,[16, 571, 7],⟨areaIndex (4,5,9),true,(171391/500000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (0,1,3),false,(299307/500000)⟩⟩, .regular ⟨.polynomial 23,[21],⟨areaIndex (1,3,4),false,(223149/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(223149/250000)⟩, ⟨areaIndex (0,1,3),false,(299307/500000)⟩, ⟨areaIndex (4,5,9),true,(171391/500000)⟩,
   ⟨areaIndex (3,4,5),true,(279537/1000000)⟩, ⟨areaIndex (1,2,4),true,(363301/1000000)⟩, ⟨areaIndex (0,4,7),false,(466233/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(154827/500000)⟩, ⟨areaIndex (0,3,4),true,(200693/500000)⟩, ⟨areaIndex (0,2,4),true,(408157/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(482571/1000000)⟩, ⟨areaIndex (5,8,9),true,(31249/200000)⟩, ⟨areaIndex (1,5,8),true,(38341/200000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 24,[29],⟨areaIndex (2,4,9),false,(669451/1000000)⟩⟩, .regular ⟨.polynomial 24,[29],⟨areaIndex (2,4,5),false,(39207/62500)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,5,9),false,(328609/500000)⟩⟩, .regular ⟨.polynomial 25,[29],⟨areaIndex (4,5,9),false,(691861/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[6],⟨areaIndex (3,4,9),false,(107471/200000)⟩⟩, .support 26 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [11, 6] ⟨areaIndex (1,3,9),true,(64229/500000)⟩,
   .support 51 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [36, 52] ⟨areaIndex (1,2,3),true,(126131/1000000)⟩, .regular ⟨.polynomial 27,[10],⟨areaIndex (2,3,5),false,(720463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[579, 21, 622, 23, 47, 35, 588],⟨areaIndex (5,7,8),true,(30577/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[575, 26, 615, 623, 621, 12, 11],⟨areaIndex (4,5,7),true,(2891/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,5, false⟩,[574, 584, 51, 31, 575, 573],⟨areaIndex (0,5,8),false,(631359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[575, 585, 52, 32, 629, 568, 566],⟨areaIndex (1,5,8),false,(687703/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(687703/1000000)⟩, ⟨areaIndex (0,5,8),false,(631359/1000000)⟩, ⟨areaIndex (4,5,7),true,(2891/20000)⟩,
   ⟨areaIndex (5,7,8),true,(30577/250000)⟩, ⟨areaIndex (2,3,5),false,(720463/1000000)⟩, ⟨areaIndex (1,2,3),true,(126131/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(64229/500000)⟩, ⟨areaIndex (3,4,9),false,(107471/200000)⟩, ⟨areaIndex (4,5,9),false,(691861/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(328609/500000)⟩, ⟨areaIndex (2,4,5),false,(39207/62500)⟩, ⟨areaIndex (2,4,9),false,(669451/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,4,5, true⟩,[576, 586, 53, 33, 577, 8],⟨areaIndex (4,5,8),false,(188349/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[13, 272, 27, 614, 616, 606, 41],⟨areaIndex (2,7,9),true,(6107/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[14, 596, 34, 279, 617, 607, 42],⟨areaIndex (2,8,9),true,(46673/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,2, true⟩,[571, 39, 33, 29, 636, 585, 583],⟨areaIndex (0,2,7),false,(46743/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[61, 56, 34, 612, 38, 37, 53],⟨areaIndex (0,4,7),true,(205741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[62, 57, 35, 613, 635, 56, 49],⟨areaIndex (0,5,7),true,(33477/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,1,3, true⟩,[63, 58, 36, 614, 64, 12],⟨areaIndex (1,3,7),false,(185491/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,2,9, true⟩,[64, 59, 37, 615, 580, 63],⟨areaIndex (2,7,9),false,(408157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 92, 608, 33, 641, 116, 638],⟨areaIndex (0,1,7),true,(15071/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[19, 11, 609, 612, 18, 23],⟨areaIndex (5,7,9),false,(411533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, false⟩,[20, 12, 610, 613, 66, 596, 60],⟨areaIndex (7,8,9),false,(393873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[22, 597, 8, 613, 16, 23, 17],⟨areaIndex (1,3,8),false,(609231/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(609231/1000000)⟩, ⟨areaIndex (7,8,9),false,(393873/1000000)⟩, ⟨areaIndex (5,7,9),false,(411533/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(15071/125000)⟩, ⟨areaIndex (2,7,9),false,(408157/1000000)⟩, ⟨areaIndex (1,3,7),false,(185491/500000)⟩,
   ⟨areaIndex (0,5,7),true,(33477/250000)⟩, ⟨areaIndex (0,4,7),true,(205741/1000000)⟩, ⟨areaIndex (0,2,7),false,(46743/100000)⟩,
   ⟨areaIndex (2,8,9),true,(46673/250000)⟩, ⟨areaIndex (2,7,9),true,(6107/50000)⟩, ⟨areaIndex (4,5,8),false,(188349/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,2,5, false⟩,[23, 598, 9, 614, 22, 21],⟨areaIndex (2,5,8),false,(278789/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[24, 599, 10, 615, 54, 27],⟨areaIndex (4,5,8),true,(93539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[1, 17, 611, 614, 18, 606],⟨areaIndex (3,5,7),false,(58077/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[580, 1, 607, 609, 44, 51, 600],⟨areaIndex (7,8,9),true,(26981/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,3, true⟩,[62, 0, 602, 604, 90, 642, 34],⟨areaIndex (0,3,8),false,(25449/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[63, 1, 603, 605, 641, 11, 61],⟨areaIndex (0,5,8),true,(135839/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(135839/1000000)⟩, ⟨areaIndex (0,3,8),false,(25449/62500)⟩, ⟨areaIndex (7,8,9),true,(26981/200000)⟩,
   ⟨areaIndex (3,5,7),false,(58077/125000)⟩, ⟨areaIndex (4,5,8),true,(93539/1000000)⟩, ⟨areaIndex (2,5,8),false,(278789/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(306567/1000000)⟩, ⟨areaIndex (0,1,4),true,(26851/250000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(15071/125000)⟩, ⟨areaIndex (0,1,9),true,(48872819757/500000000000)⟩,
   ⟨areaIndex (0,1,9),false,(482571/1000000)⟩, ⟨areaIndex (0,2,4),true,(408157/1000000)⟩, ⟨areaIndex (0,2,7),true,(109419/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(46743/100000)⟩, ⟨areaIndex (0,3,4),true,(200693/500000)⟩, ⟨areaIndex (0,3,4),false,(693433/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(5379/25000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(151979/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(25449/62500)⟩, ⟨areaIndex (0,3,9),true,(154827/500000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(258424945803/500000000000)⟩, ⟨areaIndex (0,4,7),true,(205741/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(466233/1000000)⟩, ⟨areaIndex (0,4,8),false,(409733/1000000)⟩, ⟨areaIndex (0,4,9),true,(358867/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(33477/250000)⟩, ⟨areaIndex (0,5,8),true,(135839/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(631359/1000000)⟩, ⟨areaIndex (0,5,9),true,(63981/200000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(363301/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(125849/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(231735392527/500000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),false,(223149/250000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),false,(185491/500000)⟩,
   ⟨areaIndex (1,3,8),true,(29901/100000)⟩, ⟨areaIndex (1,3,8),false,(609231/1000000)⟩, ⟨areaIndex (1,3,9),true,(64229/500000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,5,8),true,(38341/200000)⟩, ⟨areaIndex (1,5,8),false,(687703/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,9),true,(55899/500000)⟩, ⟨areaIndex (2,3,7),true,(121227/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(23293/62500)⟩, ⟨areaIndex (2,7,9),true,(6107/50000)⟩, ⟨areaIndex (2,7,9),false,(408157/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(279537/1000000)⟩, ⟨areaIndex (3,4,5),false,(287105013057/500000000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(107471/200000)⟩, ⟨areaIndex (3,5,7),true,(80293/500000)⟩, ⟨areaIndex (3,5,7),false,(58077/125000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(154399/1000000)⟩, ⟨areaIndex (3,7,8),true,(11301/100000)⟩,
   ⟨areaIndex (3,7,9),true,(61827/500000)⟩, ⟨areaIndex (4,5,8),true,(93539/1000000)⟩, ⟨areaIndex (4,5,8),false,(188349/500000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(40113/125000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(30577/250000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),false,(411533/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(26981/200000)⟩, ⟨areaIndex (7,8,9),false,(393873/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmppStage2
