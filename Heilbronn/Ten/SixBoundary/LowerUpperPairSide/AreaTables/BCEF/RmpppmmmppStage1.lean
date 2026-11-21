module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmmmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(257199/500000)), ((21139/200000),(64773/125000)), ((468757/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((439723/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((31239/125000),(181481/250000)), ((212863/1000000),(667273/1000000)), ((252537/1000000),(907/1000)), ((255587/500000),(907/1000)), ((814973/1000000),(1)), ((119863/1000000),(23911/40000))]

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
  [⟨areaIndex (4,5,9),false,(18702773667/25000000000)⟩, ⟨areaIndex (3,4,5),false,(143557150101/250000000000)⟩, ⟨areaIndex (2,4,9),false,(14965447741/20000000000)⟩,
   ⟨areaIndex (1,5,9),false,(7659894629/8000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(587901245529/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(406333939677/500000000000)⟩,
   ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(209389246817/500000000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(70499658331/250000000000)⟩, ⟨areaIndex (0,1,9),true,(97685108699/1000000000000)⟩,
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
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (18702773667/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (143557150101/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (14965447741/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (7659894629/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (587901245529/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (406333939677/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (209389246817/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (70499658331/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (97685108699/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation2 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 7 3 4 5 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 9 1 4 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 3 5 2 4 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 7 0 4 5 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 8 0 4 5 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 5 8 0 3 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 0 1 4 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,4,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,7,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,4,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (4,5,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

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

def terms23 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,1,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,2,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,3,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,5,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,2,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,2,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,3,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,4,5) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,4,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,5,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (3,4,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (4,7,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨9,0,3,4,7⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 0 7 1 2 4 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 1 7 0 4 5 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 7 1 3 4 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 3 7 0 1 4 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,4,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (3,4,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (4,5,9) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (3,4,5,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 3 8 1 2 4 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (1,2,4,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 45, 16],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 51, 16],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[57, 17, 51, 32, 4],⟨areaIndex (0,4,8),true,(121303/1000000)⟩⟩, .regular ⟨.polynomial 3,[47, 18, 41, 33, 5],⟨areaIndex (1,4,8),true,(12093/100000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 20, 49, 28, 3],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 5,[61, 34, 54, 47, 9],⟨areaIndex (0,2,9),true,(20529/200000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 22, 51, 44, 13],⟨areaIndex (1,7,9),true,(104297/1000000)⟩⟩, .regular ⟨.polynomial 7,[32, 52, 25, 60, 29, 55, 6],⟨areaIndex (3,5,9),true,(119147/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[25, 64, 44, 57, 4, 53, 6],⟨areaIndex (1,4,7),true,(122271/1000000)⟩⟩, .regular ⟨.polynomial 9,[39, 1, 24, 44, 38, 30, 10],⟨areaIndex (2,8,9),true,(66153/500000)⟩⟩,
   .regular ⟨.polynomial 10,[61, 5, 28, 63, 56, 34, 17],⟨areaIndex (3,5,7),true,(128713/1000000)⟩⟩, .regular ⟨.polynomial 11,[62, 31, 57, 34, 60, 32, 11],⟨areaIndex (0,3,8),true,(132517/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(132517/1000000)⟩, ⟨areaIndex (3,5,7),true,(128713/1000000)⟩, ⟨areaIndex (2,8,9),true,(66153/500000)⟩,
   ⟨areaIndex (1,4,7),true,(122271/1000000)⟩, ⟨areaIndex (3,5,9),true,(119147/1000000)⟩, ⟨areaIndex (1,7,9),true,(104297/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(20529/200000)⟩, ⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (1,4,8),true,(12093/100000)⟩,
   ⟨areaIndex (0,4,8),true,(121303/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34, 59, 61, 33, 64, 31, 21],⟨areaIndex (5,8,9),true,(14599/125000)⟩⟩, .regular ⟨.polynomial 13,[71, 26, 62, 49, 69, 30, 17],⟨areaIndex (0,7,8),true,(93319/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 11, 37],⟨areaIndex (0,3,4),true,(17341/50000)⟩⟩, .regular ⟨.polynomial 15,[68, 60, 10],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 23, 31],⟨areaIndex (0,8,9),false,(332917/500000)⟩⟩, .regular ⟨.polynomial 17,[13, 21, 32],⟨areaIndex (1,8,9),false,(5443/8000)⟩⟩,
   .regular ⟨.polynomial 18,[54, 11, 31],⟨areaIndex (1,8,9),true,(290297/1000000)⟩⟩, .regular ⟨.polynomial 19,[49, 9, 34],⟨areaIndex (2,4,9),true,(159153/500000)⟩⟩,
   .regular ⟨.polynomial 20,[39, 35, 7],⟨areaIndex (4,5,9),true,(37849/125000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (0,1,3),false,(32659/50000)⟩⟩,
   .regular ⟨.polynomial 21,[81],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 22,[64],⟨areaIndex (0,1,4),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(32659/50000)⟩,
   ⟨areaIndex (4,5,9),true,(37849/125000)⟩, ⟨areaIndex (2,4,9),true,(159153/500000)⟩, ⟨areaIndex (1,8,9),true,(290297/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(5443/8000)⟩, ⟨areaIndex (0,8,9),false,(332917/500000)⟩, ⟨areaIndex (0,3,9),true,(144063/500000)⟩,
   ⟨areaIndex (0,3,4),true,(17341/50000)⟩, ⟨areaIndex (0,7,8),true,(93319/1000000)⟩, ⟨areaIndex (5,8,9),true,(14599/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[56],⟨areaIndex (2,4,9),false,(721/1000)⟩⟩, .regular ⟨.polynomial 24,[52],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩,
   .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [10, 4] ⟨areaIndex (1,3,9),true,(104159/1000000)⟩, .regular ⟨.polynomial 26,[52],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 27,[60],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[40, 55, 15, 83, 13, 62, 49],⟨areaIndex (3,7,9),true,(115329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[38, 0, 75, 83, 81, 55, 9],⟨areaIndex (4,5,7),true,(69881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[14, 44, 76, 17, 91, 74, 73],⟨areaIndex (1,2,7),true,(118979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[38, 56, 23, 72, 74, 65, 12],⟨areaIndex (2,7,9),true,(116429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[39, 56, 29, 72, 75, 66, 13],⟨areaIndex (2,8,9),true,(163289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[38, 49, 15, 30, 91, 85, 80],⟨areaIndex (0,5,8),true,(118151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[38, 49, 28, 72, 74, 56, 55],⟨areaIndex (3,7,8),true,(55533/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(55533/500000)⟩, ⟨areaIndex (0,5,8),true,(118151/1000000)⟩, ⟨areaIndex (2,8,9),true,(163289/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(116429/1000000)⟩, ⟨areaIndex (1,2,7),true,(118979/1000000)⟩, ⟨areaIndex (4,5,7),true,(69881/500000)⟩,
   ⟨areaIndex (3,7,9),true,(115329/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (1,3,9),true,(104159/1000000)⟩, ⟨areaIndex (4,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[18, 49, 29, 72, 94, 33, 85],⟨areaIndex (0,4,7),true,(94251/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[19, 50, 30, 73, 94, 2, 83],⟨areaIndex (0,5,7),true,(122279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 27, 66, 72, 98, 97, 95],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[11, 28, 67, 73, 14, 61, 13],⟨areaIndex (4,7,9),false,(123201/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[15, 55, 6, 70, 52, 50],⟨areaIndex (0,2,8),false,(351903/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[16, 56, 7, 71, 35, 48],⟨areaIndex (0,8,9),false,(159961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[17, 57, 8, 72, 84, 46],⟨areaIndex (1,8,9),false,(651601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[44, 62, 64, 66, 96, 6, 5],⟨areaIndex (0,7,8),true,(113209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[45, 63, 65, 67, 14, 60, 58],⟨areaIndex (7,8,9),true,(6337/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[5, 0, 60, 62, 96, 7, 91],⟨areaIndex (0,5,8),true,(125501/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 63],⟨areaIndex (0,4,9),true,(713059/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 100, 87],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(302991/1000000)⟩, ⟨areaIndex (0,4,9),true,(713059/1000000)⟩, ⟨areaIndex (0,5,8),true,(125501/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(6337/50000)⟩, ⟨areaIndex (0,7,8),true,(113209/1000000)⟩, ⟨areaIndex (1,8,9),false,(651601/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(159961/250000)⟩, ⟨areaIndex (0,2,8),false,(351903/500000)⟩, ⟨areaIndex (4,7,9),false,(123201/200000)⟩,
   ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (0,5,7),true,(122279/1000000)⟩, ⟨areaIndex (0,4,7),true,(94251/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[102, 11, 79],⟨areaIndex (0,2,4),true,(187251/500000)⟩⟩, .regular ⟨.polynomial 31,[102, 94, 19],⟨areaIndex (0,3,9),true,(301329/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 95, 64],⟨areaIndex (0,5,9),true,(308279/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 42, 82],⟨areaIndex (1,2,4),true,(1337/4000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 88, 78],⟨areaIndex (1,2,8),true,(304979/1000000)⟩⟩, .regular ⟨.polynomial 35,[93, 89, 17],⟨areaIndex (1,3,8),true,(148533/500000)⟩⟩,
   .regular ⟨.polynomial 36,[85, 82, 23],⟨areaIndex (2,4,5),true,(162881/500000)⟩⟩, .regular ⟨.polynomial 37,[85, 21, 70],⟨areaIndex (2,4,9),true,(349289/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[84, 23, 70],⟨areaIndex (2,5,9),true,(302429/1000000)⟩⟩, .regular ⟨.polynomial 39,[80, 21, 74],⟨areaIndex (3,4,7),true,(148533/500000)⟩⟩,
   .regular ⟨.polynomial 40,[75, 73, 13],⟨areaIndex (4,7,9),true,(15637/50000)⟩⟩, .regular ⟨.polynomial 41,[117, 84, 110, 100, 36],⟨areaIndex (1,4,5),true,(130417/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(130417/1000000)⟩, ⟨areaIndex (4,7,9),true,(15637/50000)⟩, ⟨areaIndex (3,4,7),true,(148533/500000)⟩,
   ⟨areaIndex (2,5,9),true,(302429/1000000)⟩, ⟨areaIndex (2,4,9),true,(349289/1000000)⟩, ⟨areaIndex (2,4,5),true,(162881/500000)⟩,
   ⟨areaIndex (1,3,8),true,(148533/500000)⟩, ⟨areaIndex (1,2,8),true,(304979/1000000)⟩, ⟨areaIndex (1,2,4),true,(1337/4000)⟩,
   ⟨areaIndex (0,5,9),true,(308279/1000000)⟩, ⟨areaIndex (0,3,9),true,(301329/1000000)⟩, ⟨areaIndex (0,2,4),true,(187251/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[11, 75, 13, 90, 35],⟨areaIndex (0,4,8),true,(140281/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 84, 102, 91, 32],⟨areaIndex (1,4,8),true,(132631/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[118, 6, 15, 104, 66],⟨areaIndex (0,2,9),true,(7019/62500)⟩⟩, .regular ⟨.polynomial 6,[119, 4, 108, 101, 70],⟨areaIndex (1,7,9),true,(54021/500000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 5, 109, 86, 71],⟨areaIndex (3,7,9),true,(58449/500000)⟩⟩, .regular ⟨.polynomial 44,[13, 110, 9, 26, 107, 28, 69],⟨areaIndex (0,2,7),true,(50027/500000)⟩⟩,
   .regular ⟨.polynomial 8,[83, 122, 102, 19, 4, 111, 24],⟨areaIndex (1,4,7),true,(137117/1000000)⟩⟩, .regular ⟨.polynomial 45,[118, 3, 46, 28, 16, 0, 74],⟨areaIndex (1,5,7),true,(99691/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[109, 35, 90, 36, 41, 99, 72],⟨areaIndex (2,3,7),true,(22711/200000)⟩⟩, .regular ⟨.polynomial 47,[9, 122, 120, 109, 126, 11, 45],⟨areaIndex (3,5,7),true,(79093/500000)⟩⟩,
   .regular ⟨.polynomial 11,[121, 90, 19, 93, 23, 91, 44],⟨areaIndex (0,3,8),true,(28747/200000)⟩⟩, .regular ⟨.polynomial 12,[93, 25, 24, 92, 21, 90, 48],⟨areaIndex (5,8,9),true,(147031/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(147031/1000000)⟩, ⟨areaIndex (0,3,8),true,(28747/200000)⟩, ⟨areaIndex (3,5,7),true,(79093/500000)⟩,
   ⟨areaIndex (2,3,7),true,(22711/200000)⟩, ⟨areaIndex (1,5,7),true,(99691/1000000)⟩, ⟨areaIndex (1,4,7),true,(137117/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(50027/500000)⟩, ⟨areaIndex (3,7,9),true,(58449/500000)⟩, ⟨areaIndex (1,7,9),true,(54021/500000)⟩,
   ⟨areaIndex (0,2,9),true,(7019/62500)⟩, ⟨areaIndex (1,4,8),true,(132631/1000000)⟩, ⟨areaIndex (0,4,8),true,(140281/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[1, 11, 95],⟨areaIndex (0,3,4),true,(47127/125000)⟩⟩, .regular ⟨.polynomial 15,[126, 118, 8],⟨areaIndex (0,3,9),true,(151449/500000)⟩⟩,
   .regular ⟨.polynomial 48,[81, 119, 15],⟨areaIndex (0,4,7),false,(474397/1000000)⟩⟩, .regular ⟨.polynomial 20,[94, 90, 3],⟨areaIndex (4,5,9),true,(333031/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (0,1,3),false,(77873/125000)⟩⟩, .regular ⟨.polynomial 21,[29],⟨areaIndex (0,3,4),false,(697009/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[23],⟨areaIndex (2,4,9),false,(337119/500000)⟩⟩, .regular ⟨.polynomial 24,[22],⟨areaIndex (4,5,9),false,(697571/1000000)⟩⟩,
   .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [6, 3] ⟨areaIndex (1,3,9),true,(118439/1000000)⟩, .regular ⟨.polynomial 27,[26],⟨areaIndex (2,3,4),false,(337119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[41, 108, 38, 16, 8, 115, 102],⟨areaIndex (3,7,9),true,(24147/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[91, 0, 128, 136, 134, 108, 7],⟨areaIndex (4,5,7),true,(28667/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(28667/200000)⟩, ⟨areaIndex (3,7,9),true,(24147/200000)⟩, ⟨areaIndex (2,3,4),false,(337119/500000)⟩,
   ⟨areaIndex (1,3,9),true,(118439/1000000)⟩, ⟨areaIndex (4,5,9),false,(697571/1000000)⟩, ⟨areaIndex (2,4,9),false,(337119/500000)⟩,
   ⟨areaIndex (0,3,4),false,(697009/1000000)⟩, ⟨areaIndex (0,1,3),false,(77873/125000)⟩, ⟨areaIndex (4,5,9),true,(333031/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(474397/1000000)⟩, ⟨areaIndex (0,3,9),true,(151449/500000)⟩, ⟨areaIndex (0,3,4),true,(47127/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[42, 39, 129, 40, 144, 31, 126],⟨areaIndex (1,2,7),true,(12381/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[91, 27, 18, 125, 127, 118, 29],⟨areaIndex (2,7,9),true,(119651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[92, 109, 24, 32, 128, 119, 30],⟨areaIndex (2,8,9),true,(44533/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[90, 101, 23, 19, 33, 108, 107],⟨areaIndex (3,7,8),true,(5641/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[45, 43, 24, 124, 146, 27, 41],⟨areaIndex (0,4,7),true,(39623/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[46, 44, 25, 125, 146, 43, 38],⟨areaIndex (0,5,7),true,(64557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[62, 20, 118, 21, 150, 42, 147],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[63, 21, 119, 22, 12, 113, 11],⟨areaIndex (4,7,9),false,(295239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[13, 107, 5, 122, 104, 102],⟨areaIndex (0,2,8),false,(693923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[14, 108, 6, 123, 30, 100],⟨areaIndex (0,8,9),false,(310923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[15, 109, 7, 124, 136, 98],⟨areaIndex (1,8,9),false,(39673/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[96, 114, 116, 118, 148, 6, 5],⟨areaIndex (0,7,8),true,(3621/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(3621/31250)⟩, ⟨areaIndex (1,8,9),false,(39673/62500)⟩, ⟨areaIndex (0,8,9),false,(310923/500000)⟩,
   ⟨areaIndex (0,2,8),false,(693923/1000000)⟩, ⟨areaIndex (4,7,9),false,(295239/500000)⟩, ⟨areaIndex (0,1,7),true,(60043/500000)⟩,
   ⟨areaIndex (0,5,7),true,(64557/500000)⟩, ⟨areaIndex (0,4,7),true,(39623/200000)⟩, ⟨areaIndex (3,7,8),true,(5641/50000)⟩,
   ⟨areaIndex (2,8,9),true,(44533/250000)⟩, ⟨areaIndex (2,7,9),true,(119651/1000000)⟩, ⟨areaIndex (1,2,7),true,(12381/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[97, 115, 117, 119, 13, 37, 110],⟨areaIndex (7,8,9),true,(3327/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[5, 0, 112, 114, 148, 7, 46],⟨areaIndex (0,5,8),true,(66297/500000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 115],⟨areaIndex (0,4,9),true,(357861/500000)⟩⟩, .regular ⟨.polynomial 29,[8, 152, 139],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩,
   .regular ⟨.polynomial 30,[34, 11, 131],⟨areaIndex (0,2,4),true,(391169/1000000)⟩⟩, .regular ⟨.polynomial 31,[154, 146, 18],⟨areaIndex (0,3,9),true,(61347/200000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 147, 116],⟨areaIndex (0,5,9),true,(157557/500000)⟩⟩, .regular ⟨.polynomial 33,[18, 36, 134],⟨areaIndex (1,2,4),true,(353927/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 140, 130],⟨areaIndex (1,2,8),true,(30981/100000)⟩⟩, .regular ⟨.polynomial 35,[145, 141, 17],⟨areaIndex (1,3,8),true,(14941/50000)⟩⟩,
   .regular ⟨.polynomial 36,[137, 134, 22],⟨areaIndex (2,4,5),true,(65867/200000)⟩⟩, .regular ⟨.polynomial 37,[137, 20, 122],⟨areaIndex (2,4,9),true,(91033/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(91033/250000)⟩, ⟨areaIndex (2,4,5),true,(65867/200000)⟩, ⟨areaIndex (1,3,8),true,(14941/50000)⟩,
   ⟨areaIndex (1,2,8),true,(30981/100000)⟩, ⟨areaIndex (1,2,4),true,(353927/1000000)⟩, ⟨areaIndex (0,5,9),true,(157557/500000)⟩,
   ⟨areaIndex (0,3,9),true,(61347/200000)⟩, ⟨areaIndex (0,2,4),true,(391169/1000000)⟩, ⟨areaIndex (0,1,3),true,(153043/500000)⟩,
   ⟨areaIndex (0,4,9),true,(357861/500000)⟩, ⟨areaIndex (0,5,8),true,(66297/500000)⟩, ⟨areaIndex (7,8,9),true,(3327/25000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[136, 22, 122],⟨areaIndex (2,5,9),true,(305651/1000000)⟩⟩, .regular ⟨.polynomial 39,[132, 21, 126],⟨areaIndex (3,4,7),true,(14941/50000)⟩⟩,
   .regular ⟨.polynomial 40,[127, 125, 13],⟨areaIndex (4,7,9),true,(7977/25000)⟩⟩, .regular ⟨.polynomial 41,[169, 136, 162, 152, 33],⟨areaIndex (1,4,5),true,(67453/500000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 127, 13, 142, 33],⟨areaIndex (0,4,8),true,(152677/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 136, 154, 143, 31],⟨areaIndex (1,4,8),true,(4517/31250)⟩⟩,
   .regular ⟨.polynomial 4,[167, 3, 159, 4, 39],⟨areaIndex (3,7,9),true,(30283/250000)⟩⟩, .regular ⟨.polynomial 5,[171, 7, 16, 157, 119],⟨areaIndex (0,2,9),true,(114203/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[172, 5, 161, 154, 123],⟨areaIndex (1,7,9),true,(21749/200000)⟩⟩, .regular ⟨.polynomial 44,[13, 162, 9, 26, 159, 28, 121],⟨areaIndex (0,2,7),true,(53151/500000)⟩⟩,
   .regular ⟨.polynomial 8,[135, 174, 154, 19, 4, 163, 24],⟨areaIndex (1,4,7),true,(71633/500000)⟩⟩, .regular ⟨.polynomial 45,[170, 2, 43, 28, 16, 0, 126],⟨areaIndex (1,5,7),true,(54111/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(54111/500000)⟩, ⟨areaIndex (1,4,7),true,(71633/500000)⟩, ⟨areaIndex (0,2,7),true,(53151/500000)⟩,
   ⟨areaIndex (1,7,9),true,(21749/200000)⟩, ⟨areaIndex (0,2,9),true,(114203/1000000)⟩, ⟨areaIndex (3,7,9),true,(30283/250000)⟩,
   ⟨areaIndex (1,4,8),true,(4517/31250)⟩, ⟨areaIndex (0,4,8),true,(152677/1000000)⟩, ⟨areaIndex (1,4,5),true,(67453/500000)⟩,
   ⟨areaIndex (4,7,9),true,(7977/25000)⟩, ⟨areaIndex (3,4,7),true,(14941/50000)⟩, ⟨areaIndex (2,5,9),true,(305651/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 46,[161, 34, 142, 35, 39, 151, 124],⟨areaIndex (2,3,7),true,(118043/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 174, 172, 161, 178, 11, 97],⟨areaIndex (3,5,7),true,(160083/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[173, 142, 19, 145, 23, 143, 42],⟨areaIndex (0,3,8),true,(149829/1000000)⟩⟩, .regular ⟨.polynomial 12,[145, 25, 24, 144, 21, 142, 45],⟨areaIndex (5,8,9),true,(30823/200000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 11, 147],⟨areaIndex (0,3,4),true,(197753/500000)⟩⟩, .regular ⟨.polynomial 15,[178, 170, 10],⟨areaIndex (0,3,9),true,(76783/250000)⟩⟩,
   .regular ⟨.polynomial 48,[133, 171, 15],⟨areaIndex (0,4,7),false,(468057/1000000)⟩⟩, .regular ⟨.polynomial 20,[146, 142, 3],⟨areaIndex (4,5,9),true,(68023/200000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (0,1,3),false,(302247/500000)⟩⟩, .regular ⟨.polynomial 21,[29],⟨areaIndex (0,3,4),false,(346957/500000)⟩⟩,
   .regular ⟨.polynomial 23,[23],⟨areaIndex (2,4,9),false,(134133/200000)⟩⟩, .regular ⟨.polynomial 23,[23],⟨areaIndex (2,4,5),false,(158967/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(158967/250000)⟩, ⟨areaIndex (2,4,9),false,(134133/200000)⟩, ⟨areaIndex (0,3,4),false,(346957/500000)⟩,
   ⟨areaIndex (0,1,3),false,(302247/500000)⟩, ⟨areaIndex (4,5,9),true,(68023/200000)⟩, ⟨areaIndex (0,4,7),false,(468057/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(76783/250000)⟩, ⟨areaIndex (0,3,4),true,(197753/500000)⟩, ⟨areaIndex (5,8,9),true,(30823/200000)⟩,
   ⟨areaIndex (0,3,8),true,(149829/1000000)⟩, ⟨areaIndex (3,5,7),true,(160083/1000000)⟩, ⟨areaIndex (2,3,7),true,(118043/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[23],⟨areaIndex (4,5,9),false,(694349/1000000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [7, 4] ⟨areaIndex (1,3,9),true,(62823/500000)⟩,
   .regular ⟨.polynomial 27,[27],⟨areaIndex (2,3,4),false,(134133/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[42, 161, 39, 17, 9, 168, 155],⟨areaIndex (3,7,9),true,(60849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[144, 0, 181, 189, 187, 161, 8],⟨areaIndex (4,5,7),true,(36043/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[43, 40, 182, 41, 197, 32, 179],⟨areaIndex (1,2,7),true,(7839/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[144, 28, 19, 178, 180, 171, 30],⟨areaIndex (2,7,9),true,(24239/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[145, 162, 25, 33, 181, 172, 31],⟨areaIndex (2,8,9),true,(36719/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[143, 154, 23, 20, 34, 161, 160],⟨areaIndex (3,7,8),true,(112991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[46, 44, 24, 177, 199, 28, 42],⟨areaIndex (0,4,7),true,(101559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[47, 45, 25, 178, 199, 44, 39],⟨areaIndex (0,5,7),true,(33081/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[115, 21, 171, 22, 203, 43, 200],⟨areaIndex (0,1,7),true,(24097/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(24097/200000)⟩, ⟨areaIndex (0,5,7),true,(33081/250000)⟩, ⟨areaIndex (0,4,7),true,(101559/500000)⟩,
   ⟨areaIndex (3,7,8),true,(112991/1000000)⟩, ⟨areaIndex (2,8,9),true,(36719/200000)⟩, ⟨areaIndex (2,7,9),true,(24239/200000)⟩,
   ⟨areaIndex (1,2,7),true,(7839/62500)⟩, ⟨areaIndex (4,5,7),true,(36043/250000)⟩, ⟨areaIndex (3,7,9),true,(60849/500000)⟩,
   ⟨areaIndex (2,3,4),false,(134133/200000)⟩, ⟨areaIndex (1,3,9),true,(62823/500000)⟩, ⟨areaIndex (4,5,9),false,(694349/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[12, 7, 172, 175, 13, 11],⟨areaIndex (4,7,9),false,(293713/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[14, 160, 5, 175, 29, 152],⟨areaIndex (0,8,9),false,(620207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[15, 161, 6, 176, 188, 150],⟨areaIndex (1,8,9),false,(316693/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[148, 166, 168, 170, 200, 5, 4],⟨areaIndex (0,7,8),true,(117203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[149, 167, 169, 171, 12, 37, 162],⟨areaIndex (7,8,9),true,(67131/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[4, 0, 164, 166, 200, 6, 46],⟨areaIndex (0,5,8),true,(13439/100000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 167],⟨areaIndex (0,4,9),true,(717053/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 204, 191],⟨areaIndex (0,1,3),true,(61297/200000)⟩⟩,
   .regular ⟨.polynomial 30,[34, 10, 183],⟨areaIndex (0,2,4),true,(20121/50000)⟩⟩, .regular ⟨.polynomial 31,[206, 198, 17],⟨areaIndex (0,3,9),true,(153849/500000)⟩⟩,
   .regular ⟨.polynomial 0,[161, 12, 199],⟨areaIndex (4,7,9),false,(584019/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 200, 169],⟨areaIndex (0,5,9),true,(79581/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(79581/250000)⟩, ⟨areaIndex (4,7,9),false,(584019/1000000)⟩, ⟨areaIndex (0,3,9),true,(153849/500000)⟩,
   ⟨areaIndex (0,2,4),true,(20121/50000)⟩, ⟨areaIndex (0,1,3),true,(61297/200000)⟩, ⟨areaIndex (0,4,9),true,(717053/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(13439/100000)⟩, ⟨areaIndex (7,8,9),true,(67131/500000)⟩, ⟨areaIndex (0,7,8),true,(117203/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(316693/500000)⟩, ⟨areaIndex (0,8,9),false,(620207/1000000)⟩, ⟨areaIndex (4,7,9),false,(293713/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[18, 37, 187],⟨areaIndex (1,2,4),true,(36169/100000)⟩⟩, .regular ⟨.polynomial 34,[19, 193, 183],⟨areaIndex (1,2,8),true,(4866/15625)⟩⟩,
   .regular ⟨.polynomial 35,[198, 194, 17],⟨areaIndex (1,3,8),true,(298991/1000000)⟩⟩, .regular ⟨.polynomial 36,[190, 187, 22],⟨areaIndex (2,4,5),true,(82543/250000)⟩⟩,
   .regular ⟨.polynomial 37,[190, 20, 175],⟨areaIndex (2,4,9),true,(73919/200000)⟩⟩, .regular ⟨.polynomial 38,[189, 22, 175],⟨areaIndex (2,5,9),true,(61439/200000)⟩⟩,
   .regular ⟨.polynomial 39,[185, 21, 179],⟨areaIndex (3,4,7),true,(298991/1000000)⟩⟩, .regular ⟨.polynomial 40,[180, 178, 14],⟨areaIndex (4,7,9),true,(160131/500000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 52, 221, 205, 169],⟨areaIndex (0,1,4),true,(106939/1000000)⟩⟩, .regular ⟨.polynomial 41,[0, 190, 216, 206, 35],⟨areaIndex (1,4,5),true,(17001/125000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 181, 15, 196, 35],⟨areaIndex (0,4,8),true,(31047/200000)⟩⟩, .regular ⟨.polynomial 42,[10, 190, 208, 197, 32],⟨areaIndex (1,4,8),true,(14639/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(14639/100000)⟩, ⟨areaIndex (0,4,8),true,(31047/200000)⟩, ⟨areaIndex (1,4,5),true,(17001/125000)⟩,
   ⟨areaIndex (0,1,4),true,(106939/1000000)⟩, ⟨areaIndex (4,7,9),true,(160131/500000)⟩, ⟨areaIndex (3,4,7),true,(298991/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(61439/200000)⟩, ⟨areaIndex (2,4,9),true,(73919/200000)⟩, ⟨areaIndex (2,4,5),true,(82543/250000)⟩,
   ⟨areaIndex (1,3,8),true,(298991/1000000)⟩, ⟨areaIndex (1,2,8),true,(4866/15625)⟩, ⟨areaIndex (1,2,4),true,(36169/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 50,[24, 4, 213, 49, 41],⟨areaIndex (1,7,9),true,(55453/500000)⟩⟩, .regular ⟨.polynomial 4,[222, 5, 214, 6, 42],⟨areaIndex (3,7,9),true,(123041/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[226, 9, 19, 212, 174],⟨areaIndex (0,2,9),true,(57469/500000)⟩⟩, .regular ⟨.polynomial 44,[14, 216, 10, 27, 213, 29, 175],⟨areaIndex (0,2,7),true,(6783/62500)⟩⟩,
   .regular ⟨.polynomial 8,[189, 228, 208, 21, 4, 217, 26],⟨areaIndex (1,4,7),true,(144121/1000000)⟩⟩, .regular ⟨.polynomial 45,[224, 4, 45, 29, 17, 0, 180],⟨areaIndex (1,5,7),true,(110403/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[215, 35, 196, 36, 40, 205, 178],⟨areaIndex (2,3,7),true,(120159/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 228, 226, 215, 232, 12, 151],⟨areaIndex (3,5,7),true,(16047/100000)⟩⟩,
   .regular ⟨.polynomial 11,[227, 196, 20, 199, 25, 197, 43],⟨areaIndex (0,3,8),true,(151133/1000000)⟩⟩, .regular ⟨.polynomial 12,[199, 27, 26, 198, 23, 196, 47],⟨areaIndex (5,8,9),true,(3107/20000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 11, 201],⟨areaIndex (0,3,4),true,(49921/125000)⟩⟩, .regular ⟨.polynomial 15,[232, 224, 9],⟨areaIndex (0,3,9),true,(309041/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(309041/1000000)⟩, ⟨areaIndex (0,3,4),true,(49921/125000)⟩, ⟨areaIndex (5,8,9),true,(3107/20000)⟩,
   ⟨areaIndex (0,3,8),true,(151133/1000000)⟩, ⟨areaIndex (3,5,7),true,(16047/100000)⟩, ⟨areaIndex (2,3,7),true,(120159/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(110403/1000000)⟩, ⟨areaIndex (1,4,7),true,(144121/1000000)⟩, ⟨areaIndex (0,2,7),true,(6783/62500)⟩,
   ⟨areaIndex (0,2,9),true,(57469/500000)⟩, ⟨areaIndex (3,7,9),true,(123041/1000000)⟩, ⟨areaIndex (1,7,9),true,(55453/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 48,[187, 225, 16],⟨areaIndex (0,4,7),false,(747/1600)⟩⟩, .regular ⟨.polynomial 20,[200, 196, 3],⟨areaIndex (4,5,9),true,(6827/20000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (0,1,3),false,(75079/125000)⟩⟩, .regular ⟨.polynomial 21,[31],⟨areaIndex (0,3,4),false,(138703/200000)⟩⟩,
   .regular ⟨.polynomial 22,[19],⟨areaIndex (1,3,4),false,(893061/1000000)⟩⟩, .regular ⟨.polynomial 23,[25],⟨areaIndex (2,4,9),false,(167457/250000)⟩⟩,
   .regular ⟨.polynomial 24,[24],⟨areaIndex (4,5,9),false,(138561/200000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [7, 4] ⟨areaIndex (1,3,9),true,(63797/500000)⟩,
   .regular ⟨.polynomial 27,[28],⟨areaIndex (2,3,4),false,(167457/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[197, 19, 234, 242, 240, 214, 7],⟨areaIndex (4,5,7),true,(72159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[44, 41, 235, 42, 250, 32, 232],⟨areaIndex (1,2,7),true,(15719/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[6, 28, 18, 231, 233, 224, 30],⟨areaIndex (2,7,9),true,(121803/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(121803/1000000)⟩, ⟨areaIndex (1,2,7),true,(15719/125000)⟩, ⟨areaIndex (4,5,7),true,(72159/500000)⟩,
   ⟨areaIndex (2,3,4),false,(167457/250000)⟩, ⟨areaIndex (1,3,9),true,(63797/500000)⟩, ⟨areaIndex (4,5,9),false,(138561/200000)⟩,
   ⟨areaIndex (2,4,9),false,(167457/250000)⟩, ⟨areaIndex (1,3,4),false,(893061/1000000)⟩, ⟨areaIndex (0,3,4),false,(138703/200000)⟩,
   ⟨areaIndex (0,1,3),false,(75079/125000)⟩, ⟨areaIndex (4,5,9),true,(6827/20000)⟩, ⟨areaIndex (0,4,7),false,(747/1600)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[7, 215, 24, 33, 234, 225, 31],⟨areaIndex (2,8,9),true,(92801/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[196, 207, 24, 19, 34, 214, 213],⟨areaIndex (3,7,8),true,(113007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[47, 45, 25, 230, 29, 27, 43],⟨areaIndex (0,4,7),true,(102489/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[48, 46, 26, 231, 252, 45, 39],⟨areaIndex (0,5,7),true,(133331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[168, 20, 224, 21, 256, 44, 253],⟨areaIndex (0,1,7),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[11, 212, 4, 227, 26, 204],⟨areaIndex (0,8,9),false,(30989/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[12, 213, 5, 228, 240, 202],⟨areaIndex (1,8,9),false,(31653/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[13, 214, 6, 229, 39, 17],⟨areaIndex (4,5,8),true,(18647/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[201, 0, 221, 223, 253, 5, 4],⟨areaIndex (0,7,8),true,(117667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[202, 1, 222, 224, 31, 37, 215],⟨areaIndex (7,8,9),true,(33671/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[47, 0, 217, 219, 253, 6, 46],⟨areaIndex (0,5,8),true,(135303/1000000)⟩⟩, .regular ⟨.polynomial 28,[2, 220],⟨areaIndex (0,4,9),true,(717517/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(717517/1000000)⟩, ⟨areaIndex (0,5,8),true,(135303/1000000)⟩, ⟨areaIndex (7,8,9),true,(33671/250000)⟩,
   ⟨areaIndex (0,7,8),true,(117667/1000000)⟩, ⟨areaIndex (4,5,8),true,(18647/200000)⟩, ⟨areaIndex (1,8,9),false,(31653/50000)⟩,
   ⟨areaIndex (0,8,9),false,(30989/50000)⟩, ⟨areaIndex (0,1,7),true,(15067/125000)⟩, ⟨areaIndex (0,5,7),true,(133331/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(102489/500000)⟩, ⟨areaIndex (3,7,8),true,(113007/1000000)⟩, ⟨areaIndex (2,8,9),true,(92801/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 29,[7, 257, 244],⟨areaIndex (0,1,3),true,(38317/125000)⟩⟩, .regular ⟨.polynomial 30,[33, 10, 236],⟨areaIndex (0,2,4),true,(203253/500000)⟩⟩,
   .regular ⟨.polynomial 0,[213, 11, 251],⟨areaIndex (4,7,9),false,(582159/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 252, 221],⟨areaIndex (0,5,9),true,(319331/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[17, 35, 239],⟨areaIndex (1,2,4),true,(362873/1000000)⟩⟩, .regular ⟨.polynomial 34,[18, 245, 235],⟨areaIndex (1,2,8),true,(38969/125000)⟩⟩,
   .regular ⟨.polynomial 35,[250, 246, 16],⟨areaIndex (1,3,8),true,(299007/1000000)⟩⟩, .regular ⟨.polynomial 36,[242, 239, 21],⟨areaIndex (2,4,5),true,(165159/500000)⟩⟩,
   .regular ⟨.polynomial 37,[242, 19, 227],⟨areaIndex (2,4,9),true,(185801/500000)⟩⟩, .regular ⟨.polynomial 38,[241, 21, 227],⟨areaIndex (2,5,9),true,(307803/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[237, 235, 14],⟨areaIndex (3,4,5),true,(55847/200000)⟩⟩, .regular ⟨.polynomial 39,[238, 21, 232],⟨areaIndex (3,4,7),true,(299007/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(299007/1000000)⟩, ⟨areaIndex (3,4,5),true,(55847/200000)⟩, ⟨areaIndex (2,5,9),true,(307803/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(185801/500000)⟩, ⟨areaIndex (2,4,5),true,(165159/500000)⟩, ⟨areaIndex (1,3,8),true,(299007/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(38969/125000)⟩, ⟨areaIndex (1,2,4),true,(362873/1000000)⟩, ⟨areaIndex (0,5,9),true,(319331/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(582159/1000000)⟩, ⟨areaIndex (0,2,4),true,(203253/500000)⟩, ⟨areaIndex (0,1,3),true,(38317/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 52,[16, 231, 38],⟨areaIndex (4,5,9),true,(68317/200000)⟩⟩, .regular ⟨.polynomial 40,[234, 232, 15],⟨areaIndex (4,7,9),true,(80171/250000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 52, 275, 259, 223],⟨areaIndex (0,1,4),true,(107287/1000000)⟩⟩, .regular ⟨.polynomial 41,[0, 4, 270, 260, 35],⟨areaIndex (1,4,5),true,(68131/500000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 235, 16, 250, 34],⟨areaIndex (0,4,8),true,(156061/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 244, 262, 251, 32],⟨areaIndex (1,4,8),true,(146737/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 237, 252, 5, 36],⟨areaIndex (4,5,8),true,(11661/125000)⟩⟩, .regular ⟨.polynomial 50,[26, 5, 268, 50, 42],⟨areaIndex (1,7,9),true,(111501/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[277, 6, 269, 8, 43],⟨areaIndex (3,7,9),true,(1543/12500)⟩⟩, .regular ⟨.polynomial 5,[281, 12, 21, 267, 229],⟨areaIndex (0,2,9),true,(23041/200000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 271, 13, 29, 268, 31, 230],⟨areaIndex (0,2,7),true,(6821/62500)⟩⟩, .regular ⟨.polynomial 8,[244, 283, 263, 23, 5, 272, 29],⟨areaIndex (1,4,7),true,(72171/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(72171/500000)⟩, ⟨areaIndex (0,2,7),true,(6821/62500)⟩, ⟨areaIndex (0,2,9),true,(23041/200000)⟩,
   ⟨areaIndex (3,7,9),true,(1543/12500)⟩, ⟨areaIndex (1,7,9),true,(111501/1000000)⟩, ⟨areaIndex (4,5,8),true,(11661/125000)⟩,
   ⟨areaIndex (1,4,8),true,(146737/1000000)⟩, ⟨areaIndex (0,4,8),true,(156061/1000000)⟩, ⟨areaIndex (1,4,5),true,(68131/500000)⟩,
   ⟨areaIndex (0,1,4),true,(107287/1000000)⟩, ⟨areaIndex (4,7,9),true,(80171/250000)⟩, ⟨areaIndex (4,5,9),true,(68317/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 45,[279, 4, 11, 31, 20, 0, 235],⟨areaIndex (1,5,7),true,(27733/250000)⟩⟩, .regular ⟨.polynomial 46,[270, 37, 251, 38, 41, 260, 233],⟨areaIndex (2,3,7),true,(120867/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 283, 281, 270, 287, 14, 206],⟨areaIndex (3,5,7),true,(20069/125000)⟩⟩, .regular ⟨.polynomial 11,[282, 251, 23, 254, 27, 252, 44],⟨areaIndex (0,3,8),true,(151667/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[254, 29, 28, 253, 52, 9, 48],⟨areaIndex (5,8,9),true,(155933/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 12, 256],⟨areaIndex (0,3,4),true,(50091/125000)⟩⟩,
   .regular ⟨.polynomial 15,[287, 279, 9],⟨areaIndex (0,3,9),true,(967/3125)⟩⟩, .regular ⟨.polynomial 48,[242, 280, 17],⟨areaIndex (0,4,7),false,(466453/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[259, 257, 13],⟨areaIndex (3,4,5),true,(34911/125000)⟩⟩, .regular ⟨.polynomial 20,[14, 252, 4],⟨areaIndex (4,5,9),true,(342221/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (0,1,3),false,(74909/125000)⟩⟩, .regular ⟨.polynomial 21,[34],⟨areaIndex (0,3,4),false,(86683/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(86683/125000)⟩, ⟨areaIndex (0,1,3),false,(74909/125000)⟩, ⟨areaIndex (4,5,9),true,(342221/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(34911/125000)⟩, ⟨areaIndex (0,4,7),false,(466453/1000000)⟩, ⟨areaIndex (0,3,9),true,(967/3125)⟩,
   ⟨areaIndex (0,3,4),true,(50091/125000)⟩, ⟨areaIndex (5,8,9),true,(155933/1000000)⟩, ⟨areaIndex (0,3,8),true,(151667/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(20069/125000)⟩, ⟨areaIndex (2,3,7),true,(120867/1000000)⟩, ⟨areaIndex (1,5,7),true,(27733/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[21],⟨areaIndex (1,3,4),false,(892713/1000000)⟩⟩, .regular ⟨.polynomial 23,[29],⟨areaIndex (2,4,9),false,(334841/500000)⟩⟩,
   .regular ⟨.polynomial 24,[28],⟨areaIndex (4,5,9),false,(692197/1000000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [8, 4] ⟨areaIndex (1,3,9),true,(12817/100000)⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (2,3,5),false,(90089/125000)⟩⟩, .regular ⟨.polynomial 27,[33],⟨areaIndex (2,3,4),false,(334841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[254, 21, 291, 299, 297, 9, 8],⟨areaIndex (4,5,7),true,(28891/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[49, 45, 292, 46, 307, 37, 289],⟨areaIndex (1,2,7),true,(1966/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[7, 32, 20, 288, 290, 281, 35],⟨areaIndex (2,7,9),true,(122023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[8, 272, 27, 38, 291, 282, 36],⟨areaIndex (2,8,9),true,(37263/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[253, 264, 26, 21, 39, 271, 270],⟨areaIndex (3,7,8),true,(113009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[52, 49, 27, 287, 32, 30, 47],⟨areaIndex (0,4,7),true,(205523/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(205523/1000000)⟩, ⟨areaIndex (3,7,8),true,(113009/1000000)⟩, ⟨areaIndex (2,8,9),true,(37263/200000)⟩,
   ⟨areaIndex (2,7,9),true,(122023/1000000)⟩, ⟨areaIndex (1,2,7),true,(1966/15625)⟩, ⟨areaIndex (4,5,7),true,(28891/200000)⟩,
   ⟨areaIndex (2,3,4),false,(334841/500000)⟩, ⟨areaIndex (2,3,5),false,(90089/125000)⟩, ⟨areaIndex (1,3,9),true,(12817/100000)⟩,
   ⟨areaIndex (4,5,9),false,(692197/1000000)⟩, ⟨areaIndex (2,4,9),false,(334841/500000)⟩, ⟨areaIndex (1,3,4),false,(892713/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[53, 50, 28, 288, 309, 49, 44],⟨areaIndex (0,5,7),true,(1337/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 22, 281, 23, 313, 48, 310],⟨areaIndex (0,1,7),true,(60277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[12, 269, 4, 284, 28, 261],⟨areaIndex (0,8,9),false,(309843/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[13, 270, 5, 285, 297, 259],⟨areaIndex (1,8,9),false,(633003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[14, 271, 6, 286, 44, 18],⟨areaIndex (4,5,8),true,(23349/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[258, 0, 278, 280, 310, 5, 4],⟨areaIndex (0,7,8),true,(23563/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[259, 1, 279, 281, 33, 40, 272],⟨areaIndex (7,8,9),true,(5393/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[52, 0, 274, 276, 310, 6, 51],⟨areaIndex (0,5,8),true,(67829/500000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 277],⟨areaIndex (0,4,9),true,(143533/200000)⟩⟩, .regular ⟨.polynomial 29,[7, 314, 301],⟨areaIndex (0,1,3),true,(153277/500000)⟩⟩,
   .regular ⟨.polynomial 30,[35, 10, 293],⟨areaIndex (0,2,4),true,(407659/1000000)⟩⟩, .regular ⟨.polynomial 0,[270, 11, 308],⟨areaIndex (4,7,9),false,(290807/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(290807/500000)⟩, ⟨areaIndex (0,2,4),true,(407659/1000000)⟩, ⟨areaIndex (0,1,3),true,(153277/500000)⟩,
   ⟨areaIndex (0,4,9),true,(143533/200000)⟩, ⟨areaIndex (0,5,8),true,(67829/500000)⟩, ⟨areaIndex (7,8,9),true,(5393/40000)⟩,
   ⟨areaIndex (0,7,8),true,(23563/200000)⟩, ⟨areaIndex (4,5,8),true,(23349/250000)⟩, ⟨areaIndex (1,8,9),false,(633003/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(309843/500000)⟩, ⟨areaIndex (0,1,7),true,(60277/500000)⟩, ⟨areaIndex (0,5,7),true,(1337/10000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 32,[11, 309, 278],⟨areaIndex (0,5,9),true,(3197/10000)⟩⟩, .regular ⟨.polynomial 33,[17, 37, 296],⟨areaIndex (1,2,4),true,(181583/500000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 302, 292],⟨areaIndex (1,2,8),true,(19489/62500)⟩⟩, .regular ⟨.polynomial 35,[307, 303, 16],⟨areaIndex (1,3,8),true,(299009/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[299, 296, 21],⟨areaIndex (2,4,5),true,(66091/200000)⟩⟩, .regular ⟨.polynomial 37,[299, 19, 284],⟨areaIndex (2,4,9),true,(74463/200000)⟩⟩,
   .regular ⟨.polynomial 38,[298, 21, 284],⟨areaIndex (2,5,9),true,(308023/1000000)⟩⟩, .regular ⟨.polynomial 51,[294, 292, 14],⟨areaIndex (3,4,5),true,(69849/250000)⟩⟩,
   .regular ⟨.polynomial 39,[295, 21, 289],⟨areaIndex (3,4,7),true,(299009/1000000)⟩⟩, .regular ⟨.polynomial 52,[16, 288, 40],⟨areaIndex (4,5,9),true,(342329/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[291, 289, 15],⟨areaIndex (4,7,9),true,(12833/40000)⟩⟩, .regular ⟨.polynomial 49,[13, 55, 332, 316, 280],⟨areaIndex (0,1,4),true,(107369/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(107369/1000000)⟩, ⟨areaIndex (4,7,9),true,(12833/40000)⟩, ⟨areaIndex (4,5,9),true,(342329/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(299009/1000000)⟩, ⟨areaIndex (3,4,5),true,(69849/250000)⟩, ⟨areaIndex (2,5,9),true,(308023/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(74463/200000)⟩, ⟨areaIndex (2,4,5),true,(66091/200000)⟩, ⟨areaIndex (1,3,8),true,(299009/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(19489/62500)⟩, ⟨areaIndex (1,2,4),true,(181583/500000)⟩, ⟨areaIndex (0,5,9),true,(3197/10000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 41,[0, 4, 327, 317, 36],⟨areaIndex (1,4,5),true,(13633/100000)⟩⟩, .regular ⟨.polynomial 2,[14, 292, 16, 307, 35],⟨areaIndex (0,4,8),true,(6251/40000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 301, 319, 308, 32],⟨areaIndex (1,4,8),true,(14681/100000)⟩⟩, .regular ⟨.polynomial 53,[10, 294, 309, 5, 37],⟨areaIndex (4,5,8),true,(9343/100000)⟩⟩,
   .regular ⟨.polynomial 50,[26, 5, 325, 52, 44],⟨areaIndex (1,7,9),true,(22339/200000)⟩⟩, .regular ⟨.polynomial 4,[334, 6, 326, 8, 45],⟨areaIndex (3,7,9),true,(6179/50000)⟩⟩,
   .regular ⟨.polynomial 5,[338, 12, 21, 324, 286],⟨areaIndex (0,2,9),true,(115299/1000000)⟩⟩, .regular ⟨.polynomial 44,[17, 328, 13, 29, 325, 31, 287],⟨areaIndex (0,2,7),true,(109327/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[301, 340, 320, 23, 5, 329, 29],⟨areaIndex (1,4,7),true,(144397/1000000)⟩⟩, .regular ⟨.polynomial 46,[326, 36, 307, 37, 41, 316, 289],⟨areaIndex (2,3,7),true,(24221/200000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 339, 337, 326, 343, 13, 262],⟨areaIndex (3,5,7),true,(160573/1000000)⟩⟩, .regular ⟨.polynomial 11,[338, 307, 22, 310, 26, 308, 44],⟨areaIndex (0,3,8),true,(151869/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(151869/1000000)⟩, ⟨areaIndex (3,5,7),true,(160573/1000000)⟩, ⟨areaIndex (2,3,7),true,(24221/200000)⟩,
   ⟨areaIndex (1,4,7),true,(144397/1000000)⟩, ⟨areaIndex (0,2,7),true,(109327/1000000)⟩, ⟨areaIndex (0,2,9),true,(115299/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(6179/50000)⟩, ⟨areaIndex (1,7,9),true,(22339/200000)⟩, ⟨areaIndex (4,5,8),true,(9343/100000)⟩,
   ⟨areaIndex (1,4,8),true,(14681/100000)⟩, ⟨areaIndex (0,4,8),true,(6251/40000)⟩, ⟨areaIndex (1,4,5),true,(13633/100000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 12,[310, 28, 27, 309, 53, 8, 48],⟨areaIndex (5,8,9),true,(156129/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 11, 312],⟨areaIndex (0,3,4),true,(50143/125000)⟩⟩,
   .regular ⟨.polynomial 15,[343, 335, 8],⟨areaIndex (0,3,9),true,(15479/50000)⟩⟩, .regular ⟨.polynomial 48,[298, 336, 16],⟨areaIndex (0,4,7),false,(58289/125000)⟩⟩,
   .regular ⟨.polynomial 54,[315, 313, 12],⟨areaIndex (3,4,5),true,(27943/100000)⟩⟩, .regular ⟨.polynomial 20,[13, 308, 4],⟨areaIndex (4,5,9),true,(342559/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (0,1,3),false,(74857/125000)⟩⟩, .regular ⟨.polynomial 21,[33],⟨areaIndex (0,3,4),false,(346723/500000)⟩⟩,
   .regular ⟨.polynomial 22,[20],⟨areaIndex (1,3,4),false,(892631/1000000)⟩⟩, .regular ⟨.polynomial 23,[28],⟨areaIndex (2,4,9),false,(133909/200000)⟩⟩,
   .regular ⟨.polynomial 24,[27],⟨areaIndex (4,5,9),false,(691977/1000000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [8, 4] ⟨areaIndex (1,3,9),true,(64177/500000)⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(64177/500000)⟩, ⟨areaIndex (4,5,9),false,(691977/1000000)⟩, ⟨areaIndex (2,4,9),false,(133909/200000)⟩,
   ⟨areaIndex (1,3,4),false,(892631/1000000)⟩, ⟨areaIndex (0,3,4),false,(346723/500000)⟩, ⟨areaIndex (0,1,3),false,(74857/125000)⟩,
   ⟨areaIndex (4,5,9),true,(342559/1000000)⟩, ⟨areaIndex (3,4,5),true,(27943/100000)⟩, ⟨areaIndex (0,4,7),false,(58289/125000)⟩,
   ⟨areaIndex (0,3,9),true,(15479/50000)⟩, ⟨areaIndex (0,3,4),true,(50143/125000)⟩, ⟨areaIndex (5,8,9),true,(156129/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 26,[7],⟨areaIndex (2,3,5),false,(72057/100000)⟩⟩, .regular ⟨.polynomial 27,[32],⟨areaIndex (2,3,4),false,(133909/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[310, 20, 347, 355, 353, 9, 8],⟨areaIndex (4,5,7),true,(144511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[48, 44, 348, 45, 363, 36, 345],⟨areaIndex (1,2,7),true,(1573/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[7, 31, 19, 344, 346, 337, 34],⟨areaIndex (2,7,9),true,(1221/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[8, 328, 26, 37, 347, 338, 35],⟨areaIndex (2,8,9),true,(186563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[50, 47, 25, 342, 30, 28, 45],⟨areaIndex (0,4,7),true,(102831/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[51, 48, 26, 343, 364, 47, 42],⟨areaIndex (0,5,7),true,(133833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 21, 336, 22, 368, 46, 365],⟨areaIndex (0,1,7),true,(60281/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[11, 324, 3, 339, 26, 316],⟨areaIndex (0,8,9),false,(30981/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[12, 325, 4, 340, 352, 314],⟨areaIndex (1,8,9),false,(632949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[13, 326, 5, 341, 42, 17],⟨areaIndex (4,5,8),true,(93481/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(93481/1000000)⟩, ⟨areaIndex (1,8,9),false,(632949/1000000)⟩, ⟨areaIndex (0,8,9),false,(30981/50000)⟩,
   ⟨areaIndex (0,1,7),true,(60281/500000)⟩, ⟨areaIndex (0,5,7),true,(133833/1000000)⟩, ⟨areaIndex (0,4,7),true,(102831/500000)⟩,
   ⟨areaIndex (2,8,9),true,(186563/1000000)⟩, ⟨areaIndex (2,7,9),true,(1221/10000)⟩, ⟨areaIndex (1,2,7),true,(1573/12500)⟩,
   ⟨areaIndex (4,5,7),true,(144511/1000000)⟩, ⟨areaIndex (2,3,4),false,(133909/200000)⟩, ⟨areaIndex (2,3,5),false,(72057/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[313, 0, 333, 335, 365, 5, 4],⟨areaIndex (0,7,8),true,(117859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[314, 1, 334, 336, 31, 38, 327],⟨areaIndex (7,8,9),true,(1079/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[50, 0, 329, 331, 365, 6, 49],⟨areaIndex (0,5,8),true,(67889/500000)⟩⟩, .regular ⟨.polynomial 28,[2, 332],⟨areaIndex (0,4,9),true,(717709/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 369, 356],⟨areaIndex (0,1,3),true,(153281/500000)⟩⟩, .regular ⟨.polynomial 30,[33, 10, 348],⟨areaIndex (0,2,4),true,(407989/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[325, 11, 363],⟨areaIndex (4,7,9),false,(23259/40000)⟩⟩, .regular ⟨.polynomial 32,[11, 364, 333],⟨areaIndex (0,5,9),true,(319833/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 35, 351],⟨areaIndex (1,2,4),true,(363237/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 357, 347],⟨areaIndex (1,2,8),true,(1949/6250)⟩⟩,
   .regular ⟨.polynomial 36,[353, 350, 19],⟨areaIndex (2,4,5),true,(330511/1000000)⟩⟩, .regular ⟨.polynomial 37,[353, 17, 338],⟨areaIndex (2,4,9),true,(372563/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(372563/1000000)⟩, ⟨areaIndex (2,4,5),true,(330511/1000000)⟩, ⟨areaIndex (1,2,8),true,(1949/6250)⟩,
   ⟨areaIndex (1,2,4),true,(363237/1000000)⟩, ⟨areaIndex (0,5,9),true,(319833/1000000)⟩, ⟨areaIndex (4,7,9),false,(23259/40000)⟩,
   ⟨areaIndex (0,2,4),true,(407989/1000000)⟩, ⟨areaIndex (0,1,3),true,(153281/500000)⟩, ⟨areaIndex (0,4,9),true,(717709/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(67889/500000)⟩, ⟨areaIndex (7,8,9),true,(1079/8000)⟩, ⟨areaIndex (0,7,8),true,(117859/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 51,[347, 345, 12],⟨areaIndex (3,4,5),true,(279481/1000000)⟩⟩, .regular ⟨.polynomial 52,[13, 340, 36],⟨areaIndex (4,5,9),true,(34261/100000)⟩⟩,
   .regular ⟨.polynomial 40,[343, 341, 12],⟨areaIndex (4,7,9),true,(2567/8000)⟩⟩, .regular ⟨.polynomial 49,[10, 50, 384, 368, 332],⟨areaIndex (0,1,4),true,(107391/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 3, 379, 369, 32],⟨areaIndex (1,4,5),true,(34089/250000)⟩⟩, .regular ⟨.polynomial 2,[11, 344, 13, 359, 31],⟨areaIndex (0,4,8),true,(156359/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 353, 371, 360, 28],⟨areaIndex (1,4,8),true,(2937/20000)⟩⟩, .regular ⟨.polynomial 53,[8, 346, 361, 5, 33],⟨areaIndex (4,5,8),true,(11687/125000)⟩⟩,
   .regular ⟨.polynomial 50,[23, 5, 377, 47, 40],⟨areaIndex (1,7,9),true,(55879/500000)⟩⟩, .regular ⟨.polynomial 4,[386, 6, 378, 60, 41],⟨areaIndex (3,7,9),true,(123627/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[390, 10, 18, 376, 338],⟨areaIndex (0,2,9),true,(11533/100000)⟩⟩, .regular ⟨.polynomial 44,[14, 380, 11, 26, 377, 28, 339],⟨areaIndex (0,2,7),true,(54693/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(54693/500000)⟩, ⟨areaIndex (0,2,9),true,(11533/100000)⟩, ⟨areaIndex (3,7,9),true,(123627/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(55879/500000)⟩, ⟨areaIndex (4,5,8),true,(11687/125000)⟩, ⟨areaIndex (1,4,8),true,(2937/20000)⟩,
   ⟨areaIndex (0,4,8),true,(156359/1000000)⟩, ⟨areaIndex (1,4,5),true,(34089/250000)⟩, ⟨areaIndex (0,1,4),true,(107391/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(2567/8000)⟩, ⟨areaIndex (4,5,9),true,(34261/100000)⟩, ⟨areaIndex (3,4,5),true,(279481/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 8,[353, 392, 372, 20, 5, 381, 26],⟨areaIndex (1,4,7),true,(5777/40000)⟩⟩, .regular ⟨.polynomial 46,[378, 32, 359, 33, 37, 368, 341],⟨areaIndex (2,3,7),true,(60593/500000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 391, 389, 378, 395, 65, 314],⟨areaIndex (3,5,7),true,(160581/1000000)⟩⟩, .regular ⟨.polynomial 11,[390, 359, 19, 362, 23, 360, 40],⟨areaIndex (0,3,8),true,(75971/500000)⟩⟩,
   .regular ⟨.polynomial 12,[362, 25, 24, 361, 49, 8, 44],⟨areaIndex (5,8,9),true,(156203/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 11, 364],⟨areaIndex (0,3,4),true,(401301/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[395, 387, 8],⟨areaIndex (0,3,9),true,(309627/1000000)⟩⟩, .regular ⟨.polynomial 48,[350, 388, 16],⟨areaIndex (0,4,7),false,(233131/500000)⟩⟩,
   .regular ⟨.polynomial 54,[367, 365, 12],⟨areaIndex (3,4,5),true,(34937/125000)⟩⟩, .regular ⟨.polynomial 20,[13, 360, 4],⟨areaIndex (4,5,9),true,(342699/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (0,1,3),false,(598699/1000000)⟩⟩, .regular ⟨.polynomial 21,[30],⟨areaIndex (0,3,4),false,(346719/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(346719/500000)⟩, ⟨areaIndex (0,1,3),false,(598699/1000000)⟩, ⟨areaIndex (4,5,9),true,(342699/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(34937/125000)⟩, ⟨areaIndex (0,4,7),false,(233131/500000)⟩, ⟨areaIndex (0,3,9),true,(309627/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(401301/1000000)⟩, ⟨areaIndex (5,8,9),true,(156203/1000000)⟩, ⟨areaIndex (0,3,8),true,(75971/500000)⟩,
   ⟨areaIndex (3,5,7),true,(160581/1000000)⟩, ⟨areaIndex (2,3,7),true,(60593/500000)⟩, ⟨areaIndex (1,4,7),true,(5777/40000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 22,[20],⟨areaIndex (1,3,4),false,(892609/1000000)⟩⟩, .regular ⟨.polynomial 23,[26],⟨areaIndex (2,4,9),false,(669489/1000000)⟩⟩,
   .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [7, 3] ⟨areaIndex (1,3,9),true,(128421/1000000)⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,5),false,(90063/125000)⟩⟩,
   .regular ⟨.polynomial 27,[29],⟨areaIndex (2,3,4),false,(669489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[361, 19, 398, 406, 404, 8, 7],⟨areaIndex (4,5,7),true,(18067/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[44, 40, 399, 41, 414, 32, 396],⟨areaIndex (1,2,7),true,(62923/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[6, 82, 18, 395, 397, 388, 31],⟨areaIndex (2,7,9),true,(122127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[7, 379, 25, 88, 398, 389, 32],⟨areaIndex (2,8,9),true,(23331/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[46, 43, 24, 393, 29, 27, 41],⟨areaIndex (0,4,7),true,(205711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[47, 44, 25, 394, 415, 43, 38],⟨areaIndex (0,5,7),true,(66941/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 20, 387, 21, 419, 42, 416],⟨areaIndex (0,1,7),true,(24113/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(24113/200000)⟩, ⟨areaIndex (0,5,7),true,(66941/500000)⟩, ⟨areaIndex (0,4,7),true,(205711/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(23331/125000)⟩, ⟨areaIndex (2,7,9),true,(122127/1000000)⟩, ⟨areaIndex (1,2,7),true,(62923/500000)⟩,
   ⟨areaIndex (4,5,7),true,(18067/125000)⟩, ⟨areaIndex (2,3,4),false,(669489/1000000)⟩, ⟨areaIndex (2,3,5),false,(90063/125000)⟩,
   ⟨areaIndex (1,3,9),true,(128421/1000000)⟩, ⟨areaIndex (2,4,9),false,(669489/1000000)⟩, ⟨areaIndex (1,3,4),false,(892609/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[10, 375, 3, 390, 25, 367],⟨areaIndex (0,8,9),false,(309797/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[11, 376, 4, 391, 403, 365],⟨areaIndex (1,8,9),false,(632927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[12, 377, 5, 392, 39, 16],⟨areaIndex (4,5,8),true,(23379/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[364, 0, 384, 386, 416, 5, 4],⟨areaIndex (0,7,8),true,(943/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[365, 1, 385, 387, 30, 37, 378],⟨areaIndex (7,8,9),true,(134893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[46, 0, 380, 382, 416, 6, 45],⟨areaIndex (0,5,8),true,(135817/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 383],⟨areaIndex (0,4,9),true,(28709/40000)⟩⟩, .regular ⟨.polynomial 29,[7, 420, 407],⟨areaIndex (0,1,3),true,(61313/200000)⟩⟩,
   .regular ⟨.polynomial 30,[32, 10, 399],⟨areaIndex (0,2,4),true,(408097/1000000)⟩⟩, .regular ⟨.polynomial 0,[376, 11, 414],⟨areaIndex (4,7,9),false,(290713/500000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 415, 384],⟨areaIndex (0,5,9),true,(159941/500000)⟩⟩, .regular ⟨.polynomial 33,[16, 34, 402],⟨areaIndex (1,2,4),true,(363271/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(363271/1000000)⟩, ⟨areaIndex (0,5,9),true,(159941/500000)⟩, ⟨areaIndex (4,7,9),false,(290713/500000)⟩,
   ⟨areaIndex (0,2,4),true,(408097/1000000)⟩, ⟨areaIndex (0,1,3),true,(61313/200000)⟩, ⟨areaIndex (0,4,9),true,(28709/40000)⟩,
   ⟨areaIndex (0,5,8),true,(135817/1000000)⟩, ⟨areaIndex (7,8,9),true,(134893/1000000)⟩, ⟨areaIndex (0,7,8),true,(943/8000)⟩,
   ⟨areaIndex (4,5,8),true,(23379/250000)⟩, ⟨areaIndex (1,8,9),false,(632927/1000000)⟩, ⟨areaIndex (0,8,9),false,(309797/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 34,[17, 408, 398],⟨areaIndex (1,2,8),true,(155923/500000)⟩⟩, .regular ⟨.polynomial 36,[404, 401, 19],⟨areaIndex (2,4,5),true,(41317/125000)⟩⟩,
   .regular ⟨.polynomial 37,[404, 17, 389],⟨areaIndex (2,4,9),true,(46581/125000)⟩⟩, .regular ⟨.polynomial 51,[398, 396, 12],⟨areaIndex (3,4,5),true,(69879/250000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 391, 35],⟨areaIndex (4,5,9),true,(342719/1000000)⟩⟩, .regular ⟨.polynomial 40,[394, 392, 12],⟨areaIndex (4,7,9),true,(320893/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 49, 435, 419, 383],⟨areaIndex (0,1,4),true,(107399/1000000)⟩⟩, .regular ⟨.polynomial 41,[0, 3, 430, 420, 31],⟨areaIndex (1,4,5),true,(68183/500000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 395, 13, 410, 30],⟨areaIndex (0,4,8),true,(15639/100000)⟩⟩, .regular ⟨.polynomial 42,[9, 404, 422, 411, 28],⟨areaIndex (1,4,8),true,(146867/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 397, 412, 5, 32],⟨areaIndex (4,5,8),true,(93523/1000000)⟩⟩, .regular ⟨.polynomial 50,[23, 5, 428, 46, 39],⟨areaIndex (1,7,9),true,(55891/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(55891/500000)⟩, ⟨areaIndex (4,5,8),true,(93523/1000000)⟩, ⟨areaIndex (1,4,8),true,(146867/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(15639/100000)⟩, ⟨areaIndex (1,4,5),true,(68183/500000)⟩, ⟨areaIndex (0,1,4),true,(107399/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(320893/1000000)⟩, ⟨areaIndex (4,5,9),true,(342719/1000000)⟩, ⟨areaIndex (3,4,5),true,(69879/250000)⟩,
   ⟨areaIndex (2,4,9),true,(46581/125000)⟩, ⟨areaIndex (2,4,5),true,(41317/125000)⟩, ⟨areaIndex (1,2,8),true,(155923/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 4,[437, 6, 429, 111, 40],⟨areaIndex (3,7,9),true,(30911/250000)⟩⟩, .regular ⟨.polynomial 5,[441, 10, 18, 427, 389],⟨areaIndex (0,2,9),true,(115341/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 431, 11, 26, 428, 28, 390],⟨areaIndex (0,2,7),true,(109407/1000000)⟩⟩, .regular ⟨.polynomial 8,[404, 443, 423, 20, 5, 432, 26],⟨areaIndex (1,4,7),true,(36109/250000)⟩⟩,
   .regular ⟨.polynomial 46,[429, 32, 410, 33, 37, 419, 392],⟨areaIndex (2,3,7),true,(60607/500000)⟩⟩, .regular ⟨.polynomial 47,[9, 442, 440, 429, 446, 116, 365],⟨areaIndex (3,5,7),true,(20073/125000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 410, 15, 122, 432, 413, 394],⟨areaIndex (2,3,8),true,(86021/500000)⟩⟩, .regular ⟨.polynomial 12,[413, 25, 24, 412, 48, 8, 43],⟨areaIndex (5,8,9),true,(156231/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[445, 437, 7],⟨areaIndex (0,3,9),true,(77411/250000)⟩⟩, .regular ⟨.polynomial 48,[400, 438, 15],⟨areaIndex (0,4,7),false,(116561/250000)⟩⟩,
   .regular ⟨.polynomial 56,[39, 6, 425],⟨areaIndex (1,2,4),true,(181641/500000)⟩⟩, .regular ⟨.polynomial 54,[418, 416, 12],⟨areaIndex (3,4,5),true,(279523/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(279523/1000000)⟩, ⟨areaIndex (1,2,4),true,(181641/500000)⟩, ⟨areaIndex (0,4,7),false,(116561/250000)⟩,
   ⟨areaIndex (0,3,9),true,(77411/250000)⟩, ⟨areaIndex (5,8,9),true,(156231/1000000)⟩, ⟨areaIndex (2,3,8),true,(86021/500000)⟩,
   ⟨areaIndex (3,5,7),true,(20073/125000)⟩, ⟨areaIndex (2,3,7),true,(60607/500000)⟩, ⟨areaIndex (1,4,7),true,(36109/250000)⟩,
   ⟨areaIndex (0,2,7),true,(109407/1000000)⟩, ⟨areaIndex (0,2,9),true,(115341/1000000)⟩, ⟨areaIndex (3,7,9),true,(30911/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 20,[13, 411, 4],⟨areaIndex (4,5,9),true,(171377/500000)⟩⟩, .regular ⟨.polynomial 21,[29],⟨areaIndex (0,3,4),false,(138687/200000)⟩⟩,
   .regular ⟨.polynomial 22,[19],⟨areaIndex (1,3,4),false,(892601/1000000)⟩⟩, .regular ⟨.polynomial 23,[25],⟨areaIndex (2,4,9),false,(83683/125000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,5),false,(720477/1000000)⟩⟩, .regular ⟨.polynomial 27,[27],⟨areaIndex (2,3,4),false,(83683/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[410, 17, 447, 455, 453, 6, 5],⟨areaIndex (4,5,7),true,(28909/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[42, 38, 448, 39, 463, 30, 445],⟨areaIndex (1,2,7),true,(15731/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[5, 427, 22, 136, 446, 437, 29],⟨areaIndex (2,8,9),true,(93339/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[43, 40, 21, 441, 26, 24, 38],⟨areaIndex (0,4,7),true,(20573/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[44, 41, 22, 442, 463, 40, 35],⟨areaIndex (0,5,7),true,(133899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[5, 430, 437, 16, 12, 448],⟨areaIndex (1,4,8),true,(73437/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(73437/500000)⟩, ⟨areaIndex (0,5,7),true,(133899/1000000)⟩, ⟨areaIndex (0,4,7),true,(20573/100000)⟩,
   ⟨areaIndex (2,8,9),true,(93339/500000)⟩, ⟨areaIndex (1,2,7),true,(15731/125000)⟩, ⟨areaIndex (4,5,7),true,(28909/200000)⟩,
   ⟨areaIndex (2,3,4),false,(83683/125000)⟩, ⟨areaIndex (2,3,5),false,(720477/1000000)⟩, ⟨areaIndex (2,4,9),false,(83683/125000)⟩,
   ⟨areaIndex (1,3,4),false,(892601/1000000)⟩, ⟨areaIndex (0,3,4),false,(138687/200000)⟩, ⟨areaIndex (4,5,9),true,(171377/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 18, 436, 19, 468, 40, 465],⟨areaIndex (0,1,7),true,(120567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[9, 424, 4, 439, 23, 416],⟨areaIndex (0,8,9),false,(309791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[10, 425, 5, 440, 452, 414],⟨areaIndex (1,8,9),false,(316459/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[11, 426, 6, 441, 37, 14],⟨areaIndex (4,5,8),true,(93531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[413, 0, 433, 435, 465, 6, 5],⟨areaIndex (0,7,8),true,(117881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[414, 1, 434, 436, 28, 35, 427],⟨areaIndex (7,8,9),true,(1349/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[44, 0, 429, 431, 465, 7, 43],⟨areaIndex (0,5,8),true,(135831/1000000)⟩⟩, .regular ⟨.polynomial 28,[2, 432],⟨areaIndex (0,4,9),true,(717731/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 469, 456],⟨areaIndex (0,1,3),true,(306567/1000000)⟩⟩, .regular ⟨.polynomial 30,[30, 11, 448],⟨areaIndex (0,2,4),true,(408137/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 463, 432],⟨areaIndex (0,5,9),true,(319899/1000000)⟩⟩, .regular ⟨.polynomial 33,[15, 31, 450],⟨areaIndex (1,2,4),true,(90821/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(90821/250000)⟩, ⟨areaIndex (0,5,9),true,(319899/1000000)⟩, ⟨areaIndex (0,2,4),true,(408137/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(306567/1000000)⟩, ⟨areaIndex (0,4,9),true,(717731/1000000)⟩, ⟨areaIndex (0,5,8),true,(135831/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(1349/10000)⟩, ⟨areaIndex (0,7,8),true,(117881/1000000)⟩, ⟨areaIndex (4,5,8),true,(93531/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(316459/500000)⟩, ⟨areaIndex (0,8,9),false,(309791/500000)⟩, ⟨areaIndex (0,1,7),true,(120567/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 34,[16, 456, 446],⟨areaIndex (1,2,8),true,(38981/125000)⟩⟩, .regular ⟨.polynomial 36,[452, 449, 18],⟨areaIndex (2,4,5),true,(66109/200000)⟩⟩,
   .regular ⟨.polynomial 37,[452, 17, 437],⟨areaIndex (2,4,9),true,(186339/500000)⟩⟩, .regular ⟨.polynomial 52,[11, 438, 31],⟨areaIndex (4,5,9),true,(171381/500000)⟩⟩,
   .regular ⟨.polynomial 40,[441, 439, 10],⟨areaIndex (4,7,9),true,(3209/10000)⟩⟩, .regular ⟨.polynomial 49,[8, 45, 482, 466, 430],⟨areaIndex (0,1,4),true,(107403/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 441, 10, 456, 26],⟨areaIndex (0,4,8),true,(78201/500000)⟩⟩, .regular ⟨.polynomial 53,[5, 442, 457, 3, 27],⟨areaIndex (4,5,8),true,(93533/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 3, 473, 40, 34],⟨areaIndex (1,7,9),true,(6987/62500)⟩⟩, .regular ⟨.polynomial 4,[482, 4, 474, 156, 35],⟨areaIndex (3,7,9),true,(123651/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[486, 7, 14, 472, 434],⟨areaIndex (0,2,9),true,(23069/200000)⟩⟩, .regular ⟨.polynomial 8,[448, 487, 467, 15, 23, 476, 21],⟨areaIndex (1,4,7),true,(3611/25000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(3611/25000)⟩, ⟨areaIndex (0,2,9),true,(23069/200000)⟩, ⟨areaIndex (3,7,9),true,(123651/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(6987/62500)⟩, ⟨areaIndex (4,5,8),true,(93533/1000000)⟩, ⟨areaIndex (0,4,8),true,(78201/500000)⟩,
   ⟨areaIndex (0,1,4),true,(107403/1000000)⟩, ⟨areaIndex (4,7,9),true,(3209/10000)⟩, ⟨areaIndex (4,5,9),true,(171381/500000)⟩,
   ⟨areaIndex (2,4,9),true,(186339/500000)⟩, ⟨areaIndex (2,4,5),true,(66109/200000)⟩, ⟨areaIndex (1,2,8),true,(38981/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 55,[12, 452, 9, 164, 474, 455, 436],⟨areaIndex (2,3,8),true,(172053/1000000)⟩⟩, .regular ⟨.polynomial 12,[455, 18, 17, 454, 40, 5, 35],⟨areaIndex (5,8,9),true,(156241/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[441, 479, 9],⟨areaIndex (0,4,7),false,(466237/1000000)⟩⟩, .regular ⟨.polynomial 56,[31, 3, 466],⟨areaIndex (1,2,4),true,(45411/125000)⟩⟩,
   .regular ⟨.polynomial 54,[459, 457, 8],⟨areaIndex (3,4,5),true,(279533/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 452, 3],⟨areaIndex (4,5,9),true,(171387/500000)⟩⟩,
   .regular ⟨.polynomial 22,[12],⟨areaIndex (1,3,4),false,(892597/1000000)⟩⟩, .regular ⟨.polynomial 23,[17],⟨areaIndex (2,4,9),false,(133891/200000)⟩⟩,
   .regular ⟨.polynomial 27,[18],⟨areaIndex (2,3,4),false,(133891/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[449, 11, 486, 494, 492, 4, 3],⟨areaIndex (4,5,7),true,(144549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[32, 28, 487, 29, 502, 21, 484],⟨areaIndex (1,2,7),true,(125849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[4, 466, 35, 175, 485, 476, 20],⟨areaIndex (2,8,9),true,(2917/15625)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(2917/15625)⟩, ⟨areaIndex (1,2,7),true,(125849/1000000)⟩, ⟨areaIndex (4,5,7),true,(144549/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(133891/200000)⟩, ⟨areaIndex (2,4,9),false,(133891/200000)⟩, ⟨areaIndex (1,3,4),false,(892597/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(171387/500000)⟩, ⟨areaIndex (3,4,5),true,(279533/1000000)⟩, ⟨areaIndex (1,2,4),true,(45411/125000)⟩,
   ⟨areaIndex (0,4,7),false,(466237/1000000)⟩, ⟨areaIndex (5,8,9),true,(156241/1000000)⟩, ⟨areaIndex (2,3,8),true,(172053/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[33, 30, 15, 480, 18, 17, 28],⟨areaIndex (0,4,7),true,(102869/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[34, 31, 16, 481, 502, 30, 26],⟨areaIndex (0,5,7),true,(26781/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[5, 469, 476, 13, 10, 487],⟨areaIndex (1,4,8),true,(146877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[7, 462, 3, 477, 16, 454],⟨areaIndex (0,8,9),false,(309789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[8, 463, 4, 478, 26, 10],⟨areaIndex (4,5,8),true,(2923/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[450, 0, 470, 472, 502, 4, 3],⟨areaIndex (0,7,8),true,(117883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[451, 1, 471, 473, 20, 25, 464],⟨areaIndex (7,8,9),true,(67451/500000)⟩⟩, .regular ⟨.polynomial 28,[1, 468],⟨areaIndex (0,4,9),true,(717733/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 497, 466],⟨areaIndex (0,5,9),true,(63981/200000)⟩⟩, .regular ⟨.polynomial 33,[10, 21, 484],⟨areaIndex (1,2,4),true,(363289/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[485, 482, 12],⟨areaIndex (2,4,5),true,(330549/1000000)⟩⟩, .regular ⟨.polynomial 37,[485, 11, 470],⟨areaIndex (2,4,9),true,(23293/62500)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(23293/62500)⟩, ⟨areaIndex (2,4,5),true,(330549/1000000)⟩, ⟨areaIndex (1,2,4),true,(363289/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(63981/200000)⟩, ⟨areaIndex (0,4,9),true,(717733/1000000)⟩, ⟨areaIndex (7,8,9),true,(67451/500000)⟩,
   ⟨areaIndex (0,7,8),true,(117883/1000000)⟩, ⟨areaIndex (4,5,8),true,(2923/31250)⟩, ⟨areaIndex (0,8,9),false,(309789/500000)⟩,
   ⟨areaIndex (1,4,8),true,(146877/1000000)⟩, ⟨areaIndex (0,5,7),true,(26781/200000)⟩, ⟨areaIndex (0,4,7),true,(102869/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 40,[473, 471, 5],⟨areaIndex (4,7,9),true,(160451/500000)⟩⟩, .regular ⟨.polynomial 4,[510, 0, 502, 184, 22],⟨areaIndex (3,7,9),true,(123653/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[475, 514, 494, 6, 11, 503, 10],⟨areaIndex (1,4,7),true,(72221/500000)⟩⟩, .regular ⟨.polynomial 55,[5, 479, 3, 191, 501, 482, 463],⟨areaIndex (2,3,8),true,(172057/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[513, 505, 2],⟨areaIndex (0,3,9),true,(309653/1000000)⟩⟩, .regular ⟨.polynomial 56,[18, 2, 492],⟨areaIndex (1,2,4),true,(363291/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7],⟨areaIndex (2,3,4),false,(669451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[0, 486, 493, 3, 1, 504],⟨areaIndex (1,4,8),true,(73439/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(73439/500000)⟩, ⟨areaIndex (2,3,4),false,(669451/1000000)⟩, ⟨areaIndex (1,2,4),true,(363291/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(309653/1000000)⟩, ⟨areaIndex (2,3,8),true,(172057/1000000)⟩, ⟨areaIndex (1,4,7),true,(72221/500000)⟩,
   ⟨areaIndex (3,7,9),true,(123653/1000000)⟩, ⟨areaIndex (4,7,9),true,(160451/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,9),true,(309653/1000000)⟩, ⟨areaIndex (0,4,9),true,(717733/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(63981/200000)⟩, ⟨areaIndex (1,2,4),true,(363291/1000000)⟩, ⟨areaIndex (1,4,7),true,(72221/500000)⟩,
   ⟨areaIndex (1,4,8),true,(73439/500000)⟩]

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
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmppStage1
