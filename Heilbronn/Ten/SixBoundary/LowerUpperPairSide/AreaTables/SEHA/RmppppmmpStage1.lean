module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppppmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppppmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(125079/250000)), ((21139/200000),(101931/200000)), ((63789/100000),(881577/1000000)), ((67043/125000),(907/1000)), ((63789/100000),(881577/1000000)), ((619547/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((410747/1000000),(788577/1000000)), ((158187/500000),(364009/500000)), ((84751/500000),(31579/62500)), ((19729/50000),(789259/1000000)), ((19707/25000),(1)), ((119863/1000000),(505981/1000000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(68487022009/100000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(94067623/100000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(15221635123/25000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(214709815167/250000000000)⟩, ⟨areaIndex (0,1,4),false,(86966690919/125000000000)⟩,
   ⟨areaIndex (0,1,3),false,(35379226701/50000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(31512977991/100000000000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(87082963133/200000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(176700823137/500000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(35290184833/250000000000)⟩, ⟨areaIndex (0,2,4),true,(63789/100000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(33897097857/200000000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (68487022009/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (94067623/100000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (15221635123/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (214709815167/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (86966690919/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (35379226701/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (31512977991/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (87082963133/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (176700823137/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (35290184833/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (63789/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (33897097857/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 1 2 3 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 3 2 4 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 4 2 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 4 2 5 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 7 1 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 8 1 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 0 3 5 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 4 0 5 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,1,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,5,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,5,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (4,5,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (0,4,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,5,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,2,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,5,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,5,9) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,8,9) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (4,5,9) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 4 3 5 7 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 5 0 1 3 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 5 0 3 4 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 5 0 3 8 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 5 1 3 8 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 3 8 2 4 5 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 5 9 1 2 4 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 5 9 2 3 4 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 7 9 0 2 4 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,5,8,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,5,7,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (0,3,5) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (0,5,9) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (1,5,9) 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (2,4,8) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 4 7 2 3 5 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 5 9 2 4 7 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 3 7 0 2 4 5

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (1,3,5,7)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (0,2,3) 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 7 9 0 2 3 5

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 2 5 0 3 4 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 2 5 0 4 7 8

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (0,3,7,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,5,7,8)

def clause79 : Clause := [(relation79.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 31, 30],⟨areaIndex (4,5,7),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[59, 50, 56, 54, 12],⟨areaIndex (0,2,5),true,(61281/500000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 32, 0, 33, 3],⟨areaIndex (0,2,7),true,(214807/1000000)⟩⟩, .regular ⟨.polynomial 3,[38, 33, 37, 34, 4],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 32, 37, 36, 6],⟨areaIndex (2,4,9),true,(12967/125000)⟩⟩, .regular ⟨.polynomial 5,[56, 45, 55, 46, 17],⟨areaIndex (3,5,7),true,(31971/250000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 37, 59, 44, 12],⟨areaIndex (0,4,7),true,(48387/500000)⟩⟩, .regular ⟨.polynomial 7,[41, 21, 36, 30, 7],⟨areaIndex (3,5,8),true,(1057/8000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 22, 37, 27, 8],⟨areaIndex (4,5,8),true,(137031/1000000)⟩⟩, .regular ⟨.polynomial 9,[47, 39, 46, 40, 8],⟨areaIndex (1,2,7),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 68, 40, 67, 6, 65, 12],⟨areaIndex (0,1,7),true,(3323/31250)⟩⟩, .regular ⟨.polynomial 11,[43, 61, 41, 63, 42, 62, 21],⟨areaIndex (4,5,7),true,(151219/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(151219/1000000)⟩, ⟨areaIndex (0,1,7),true,(3323/31250)⟩, ⟨areaIndex (1,2,7),true,(101837/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(137031/1000000)⟩, ⟨areaIndex (3,5,8),true,(1057/8000)⟩, ⟨areaIndex (0,4,7),true,(48387/500000)⟩,
   ⟨areaIndex (3,5,7),true,(31971/250000)⟩, ⟨areaIndex (2,4,9),true,(12967/125000)⟩, ⟨areaIndex (2,3,7),true,(11069/100000)⟩,
   ⟨areaIndex (0,2,7),true,(214807/1000000)⟩, ⟨areaIndex (0,2,5),true,(61281/500000)⟩, ⟨areaIndex (4,5,7),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[42, 60, 28, 65, 41, 5, 19],⟨areaIndex (2,7,8),true,(121497/1000000)⟩⟩, .regular ⟨.polynomial 13,[42, 60, 27, 66, 41, 61, 20],⟨areaIndex (2,8,9),true,(2379/15625)⟩⟩,
   .regular ⟨.polynomial 14,[56, 60, 41, 3, 53, 64, 18],⟨areaIndex (0,4,7),true,(16187/125000)⟩⟩, .regular ⟨.polynomial 15,[57, 60, 42, 69, 56, 63, 18],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩,
   .regular ⟨.polynomial 16,[67, 47, 62, 51, 66, 48, 25],⟨areaIndex (3,5,7),true,(70061/500000)⟩⟩, .regular ⟨.polynomial 17,[63, 12, 32, 70, 61, 48, 18],⟨areaIndex (0,7,9),true,(25911/200000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 68, 58],⟨areaIndex (0,1,3),true,(18271/62500)⟩⟩, .regular ⟨.polynomial 19,[67, 64, 10],⟨areaIndex (0,4,5),true,(323031/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 58, 51],⟨areaIndex (1,2,4),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 8, 43],⟨areaIndex (2,3,8),true,(325187/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[53, 9, 40],⟨areaIndex (2,4,8),true,(307497/1000000)⟩⟩, .regular ⟨.polynomial 23,[52, 10, 39],⟨areaIndex (2,5,7),true,(307497/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(307497/1000000)⟩, ⟨areaIndex (2,4,8),true,(307497/1000000)⟩, ⟨areaIndex (2,3,8),true,(325187/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(287837/1000000)⟩, ⟨areaIndex (0,4,5),true,(323031/1000000)⟩, ⟨areaIndex (0,1,3),true,(18271/62500)⟩,
   ⟨areaIndex (0,7,9),true,(25911/200000)⟩, ⟨areaIndex (3,5,7),true,(70061/500000)⟩, ⟨areaIndex (0,3,8),true,(22491/200000)⟩,
   ⟨areaIndex (0,4,7),true,(16187/125000)⟩, ⟨areaIndex (2,8,9),true,(2379/15625)⟩, ⟨areaIndex (2,7,8),true,(121497/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[53, 10, 38],⟨areaIndex (2,5,9),true,(21141/62500)⟩⟩, .regular ⟨.polynomial 25,[8, 46, 40],⟨areaIndex (3,5,9),true,(163061/500000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 43, 41],⟨areaIndex (4,5,9),true,(337219/1000000)⟩⟩, .regular ⟨.polynomial 27,[59],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(662781/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (4,5,9),false,(41359/62500)⟩⟩,
   .support 29 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [9, 35] ⟨areaIndex (1,2,3),true,(116523/1000000)⟩, .regular ⟨.polynomial 30,[0],⟨areaIndex (1,2,5),true,(116523/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[12],⟨areaIndex (0,2,5),true,(323031/1000000)⟩⟩, .regular ⟨.polynomial 32,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 33,[66],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[47, 75, 85, 24, 90, 39],⟨areaIndex (1,5,7),false,(143533/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(143533/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(323031/1000000)⟩, ⟨areaIndex (1,2,5),true,(116523/1000000)⟩, ⟨areaIndex (1,2,3),true,(116523/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(41359/62500)⟩, ⟨areaIndex (2,5,9),false,(662781/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (4,5,9),true,(337219/1000000)⟩, ⟨areaIndex (3,5,9),true,(163061/500000)⟩, ⟨areaIndex (2,5,9),true,(21141/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[46, 32, 86, 33, 16, 68, 63],⟨areaIndex (4,5,7),true,(93863/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[47, 33, 87, 34, 85, 14, 62],⟨areaIndex (4,7,8),true,(58113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[45, 29, 83, 86, 96, 17, 6],⟨areaIndex (1,2,8),true,(29793/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[46, 30, 84, 87, 20, 81, 80],⟨areaIndex (1,3,8),true,(41387/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[47, 31, 85, 88, 29, 78, 77],⟨areaIndex (1,7,8),true,(117649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[48, 32, 86, 89, 91, 67, 24],⟨areaIndex (3,7,8),true,(12331/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[47, 68, 80, 82, 96, 26, 90],⟨areaIndex (0,7,8),true,(95971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[47, 26, 80, 83, 86, 76, 18],⟨areaIndex (2,7,9),true,(23207/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[48, 36, 80, 4, 87, 77, 19],⟨areaIndex (2,8,9),true,(175009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[9, 61, 4, 81, 87, 72, 71],⟨areaIndex (3,4,8),true,(117103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 29, 22, 42, 104, 27, 101],⟨areaIndex (0,1,7),true,(8029/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[13, 39, 76, 25, 82, 48],⟨areaIndex (2,4,8),false,(32531/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(32531/50000)⟩, ⟨areaIndex (0,1,7),true,(8029/50000)⟩, ⟨areaIndex (3,4,8),true,(117103/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(175009/1000000)⟩, ⟨areaIndex (2,7,9),true,(23207/200000)⟩, ⟨areaIndex (0,7,8),true,(95971/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(12331/125000)⟩, ⟨areaIndex (1,7,8),true,(117649/1000000)⟩, ⟨areaIndex (1,3,8),true,(41387/125000)⟩,
   ⟨areaIndex (1,2,8),true,(29793/250000)⟩, ⟨areaIndex (4,7,8),true,(58113/500000)⟩, ⟨areaIndex (4,5,7),true,(93863/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[49, 11, 24, 79, 101, 15],⟨areaIndex (0,2,7),true,(10263/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[50, 12, 25, 80, 50],⟨areaIndex (2,5,7),false,(600851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[2, 12, 37, 81, 83, 74, 70],⟨areaIndex (3,7,9),true,(59793/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 67, 38, 80, 18, 97],⟨areaIndex (0,5,8),true,(46591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[23, 66, 7, 81, 18, 85],⟨areaIndex (2,3,8),false,(319707/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[24, 67, 8, 82, 54, 48],⟨areaIndex (2,4,8),false,(30981/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[25, 68, 9, 83, 88, 28],⟨areaIndex (3,5,8),true,(143141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[26, 69, 10, 84, 87, 28],⟨areaIndex (4,5,8),true,(72349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[27, 70, 11, 85, 28, 26],⟨areaIndex (4,8,9),false,(518973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[0, 70, 74, 19, 36, 18, 100],⟨areaIndex (1,2,7),true,(33151/250000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 74],⟨areaIndex (1,3,5),true,(349249/500000)⟩⟩, .regular ⟨.polynomial 35,[17, 75],⟨areaIndex (2,3,5),true,(349249/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(349249/500000)⟩, ⟨areaIndex (1,3,5),true,(349249/500000)⟩, ⟨areaIndex (1,2,7),true,(33151/250000)⟩,
   ⟨areaIndex (4,8,9),false,(518973/1000000)⟩, ⟨areaIndex (4,5,8),true,(72349/500000)⟩, ⟨areaIndex (3,5,8),true,(143141/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(30981/50000)⟩, ⟨areaIndex (2,3,8),false,(319707/500000)⟩, ⟨areaIndex (0,5,8),true,(46591/500000)⟩,
   ⟨areaIndex (3,7,9),true,(59793/500000)⟩, ⟨areaIndex (2,5,7),false,(600851/1000000)⟩, ⟨areaIndex (0,2,7),true,(10263/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[22, 76],⟨areaIndex (2,4,5),true,(179019/250000)⟩⟩, .regular ⟨.polynomial 37,[14, 111, 101],⟨areaIndex (0,1,3),true,(17329/50000)⟩⟩,
   .regular ⟨.polynomial 38,[112, 44, 11],⟨areaIndex (0,3,9),true,(342141/1000000)⟩⟩, .regular ⟨.polynomial 39,[111, 11, 7],⟨areaIndex (0,4,5),true,(1034/3125)⟩⟩,
   .regular ⟨.polynomial 40,[12, 21, 80],⟨areaIndex (0,5,7),true,(282153/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 103, 96],⟨areaIndex (1,2,4),true,(79651/250000)⟩⟩,
   .regular ⟨.polynomial 42,[95, 21, 80],⟨areaIndex (2,5,9),true,(361009/1000000)⟩⟩, .regular ⟨.polynomial 43,[50, 16, 82],⟨areaIndex (3,5,9),true,(88177/250000)⟩⟩,
   .regular ⟨.polynomial 44,[26, 17, 81],⟨areaIndex (3,8,9),true,(155617/500000)⟩⟩, .regular ⟨.polynomial 45,[32, 86, 84],⟨areaIndex (4,5,9),true,(186863/500000)⟩⟩,
   .regular ⟨.polynomial 46,[128, 9, 37, 4, 79],⟨areaIndex (1,2,5),true,(38457/200000)⟩⟩, .regular ⟨.polynomial 47,[5, 104, 114, 106, 43],⟨areaIndex (1,2,3),true,(132821/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(132821/1000000)⟩, ⟨areaIndex (1,2,5),true,(38457/200000)⟩, ⟨areaIndex (4,5,9),true,(186863/500000)⟩,
   ⟨areaIndex (3,8,9),true,(155617/500000)⟩, ⟨areaIndex (3,5,9),true,(88177/250000)⟩, ⟨areaIndex (2,5,9),true,(361009/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(79651/250000)⟩, ⟨areaIndex (0,5,7),true,(282153/1000000)⟩, ⟨areaIndex (0,4,5),true,(1034/3125)⟩,
   ⟨areaIndex (0,3,9),true,(342141/1000000)⟩, ⟨areaIndex (0,1,3),true,(17329/50000)⟩, ⟨areaIndex (2,4,5),true,(179019/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 4,[107, 5, 105, 11, 38],⟨areaIndex (2,4,9),true,(60279/500000)⟩⟩, .regular ⟨.polynomial 48,[1, 97, 115, 106, 38],⟨areaIndex (1,3,9),true,(125161/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[41, 90, 9, 103, 24],⟨areaIndex (0,5,8),true,(9367/100000)⟩⟩, .regular ⟨.polynomial 50,[4, 20, 16, 104, 41],⟨areaIndex (1,5,8),true,(101967/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 8, 17, 9, 42],⟨areaIndex (1,5,9),true,(176397/500000)⟩⟩, .regular ⟨.polynomial 7,[17, 91, 106, 9, 48],⟨areaIndex (3,5,8),true,(73751/500000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 92, 107, 8, 49],⟨areaIndex (4,5,8),true,(76459/500000)⟩⟩, .regular ⟨.polynomial 12,[55, 127, 95, 132, 108, 64, 86],⟨areaIndex (2,7,8),true,(64417/500000)⟩⟩,
   .regular ⟨.polynomial 52,[96, 115, 38, 19, 2, 111, 26],⟨areaIndex (3,5,7),true,(153917/1000000)⟩⟩, .regular ⟨.polynomial 53,[19, 57, 121, 48, 131, 10, 47],⟨areaIndex (0,1,7),true,(85169/500000)⟩⟩,
   .regular ⟨.polynomial 54,[134, 111, 36, 49, 130, 22, 83],⟨areaIndex (0,3,8),true,(131487/1000000)⟩⟩, .regular ⟨.polynomial 55,[0, 16, 14, 50, 20, 112, 49],⟨areaIndex (0,8,9),true,(198263/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(198263/1000000)⟩, ⟨areaIndex (0,3,8),true,(131487/1000000)⟩, ⟨areaIndex (0,1,7),true,(85169/500000)⟩,
   ⟨areaIndex (3,5,7),true,(153917/1000000)⟩, ⟨areaIndex (2,7,8),true,(64417/500000)⟩, ⟨areaIndex (4,5,8),true,(76459/500000)⟩,
   ⟨areaIndex (3,5,8),true,(73751/500000)⟩, ⟨areaIndex (1,5,9),true,(176397/500000)⟩, ⟨areaIndex (1,5,8),true,(101967/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(9367/100000)⟩, ⟨areaIndex (1,3,9),true,(125161/1000000)⟩, ⟨areaIndex (2,4,9),true,(60279/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[44, 17, 15, 13, 10, 113, 50],⟨areaIndex (1,8,9),true,(1053/5000)⟩⟩, .regular ⟨.polynomial 57,[24, 43, 61, 39, 116, 7, 32],⟨areaIndex (4,5,7),true,(47061/250000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 101, 117, 9, 124, 19, 56],⟨areaIndex (1,2,7),true,(36273/250000)⟩⟩, .regular ⟨.polynomial 59,[122, 102, 113, 20, 118, 19, 57],⟨areaIndex (2,3,7),true,(116947/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[141, 103, 24, 44, 55, 105, 89],⟨areaIndex (0,7,9),true,(144921/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 139, 129],⟨areaIndex (0,1,3),true,(178169/500000)⟩⟩,
   .regular ⟨.polynomial 19,[138, 15, 11],⟨areaIndex (0,4,5),true,(84897/250000)⟩⟩, .regular ⟨.polynomial 61,[16, 7, 105],⟨areaIndex (0,5,9),true,(384933/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 130, 123],⟨areaIndex (1,2,4),true,(82773/250000)⟩⟩, .regular ⟨.polynomial 62,[17, 52, 109],⟨areaIndex (1,5,7),true,(39077/125000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 14, 52],⟨areaIndex (2,3,8),true,(344429/1000000)⟩⟩, .regular ⟨.polynomial 22,[126, 15, 57],⟨areaIndex (2,4,8),true,(16903/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(16903/50000)⟩, ⟨areaIndex (2,3,8),true,(344429/1000000)⟩, ⟨areaIndex (1,5,7),true,(39077/125000)⟩,
   ⟨areaIndex (1,2,4),true,(82773/250000)⟩, ⟨areaIndex (0,5,9),true,(384933/1000000)⟩, ⟨areaIndex (0,4,5),true,(84897/250000)⟩,
   ⟨areaIndex (0,1,3),true,(178169/500000)⟩, ⟨areaIndex (0,7,9),true,(144921/1000000)⟩, ⟨areaIndex (2,3,7),true,(116947/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(36273/250000)⟩, ⟨areaIndex (4,5,7),true,(47061/250000)⟩, ⟨areaIndex (1,8,9),true,(1053/5000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[125, 16, 112],⟨areaIndex (2,5,7),true,(157417/500000)⟩⟩, .regular ⟨.polynomial 25,[16, 46, 112],⟨areaIndex (3,5,9),true,(366503/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 115, 113],⟨areaIndex (4,5,9),true,(93561/250000)⟩⟩, .regular ⟨.polynomial 27,[38],⟨areaIndex (2,4,9),false,(70981/250000)⟩⟩,
   .regular ⟨.polynomial 27,[27],⟨areaIndex (2,4,5),false,(439721/500000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,5,9),false,(156439/250000)⟩⟩,
   .regular ⟨.polynomial 28,[35],⟨areaIndex (4,5,9),false,(638991/1000000)⟩⟩, .regular ⟨.polynomial 31,[12],⟨areaIndex (0,2,5),true,(84897/250000)⟩⟩,
   .regular ⟨.polynomial 33,[43],⟨areaIndex (2,3,4),false,(70981/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[115, 17, 155, 56, 153, 9, 59],⟨areaIndex (4,7,8),true,(126737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[113, 27, 31, 154, 164, 13, 35],⟨areaIndex (1,2,8),true,(133643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[114, 28, 32, 155, 17, 149, 48],⟨areaIndex (1,3,8),true,(172261/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(172261/500000)⟩, ⟨areaIndex (1,2,8),true,(133643/1000000)⟩, ⟨areaIndex (4,7,8),true,(126737/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(70981/250000)⟩, ⟨areaIndex (0,2,5),true,(84897/250000)⟩, ⟨areaIndex (4,5,9),false,(638991/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(156439/250000)⟩, ⟨areaIndex (2,4,5),false,(439721/500000)⟩, ⟨areaIndex (2,4,9),false,(70981/250000)⟩,
   ⟨areaIndex (4,5,9),true,(93561/250000)⟩, ⟨areaIndex (3,5,9),true,(366503/1000000)⟩, ⟨areaIndex (2,5,7),true,(157417/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[115, 29, 33, 156, 26, 146, 14],⟨areaIndex (1,7,8),true,(26913/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[116, 30, 34, 157, 159, 135, 28],⟨areaIndex (3,7,8),true,(100301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[114, 29, 16, 150, 153, 143, 43],⟨areaIndex (2,7,9),true,(29543/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[115, 33, 35, 3, 154, 144, 44],⟨areaIndex (2,8,9),true,(186251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[78, 31, 15, 24, 170, 22, 167],⟨areaIndex (0,1,7),true,(23051/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[79, 35, 142, 18, 42, 54],⟨areaIndex (1,5,8),true,(102891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[61, 4, 34, 26, 53, 141, 35],⟨areaIndex (4,5,7),true,(6303/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[14, 0, 18, 146, 168, 11],⟨areaIndex (0,2,7),true,(264271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[62, 10, 36, 147, 149, 140, 47],⟨areaIndex (3,7,9),true,(25151/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 131, 5, 146, 13, 25],⟨areaIndex (0,5,8),true,(53839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[16, 132, 6, 147, 84, 151],⟨areaIndex (2,3,8),false,(311791/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 133, 7, 148, 18, 46],⟨areaIndex (2,4,8),false,(600119/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(600119/1000000)⟩, ⟨areaIndex (2,3,8),false,(311791/500000)⟩, ⟨areaIndex (0,5,8),true,(53839/500000)⟩,
   ⟨areaIndex (3,7,9),true,(25151/200000)⟩, ⟨areaIndex (0,2,7),true,(264271/1000000)⟩, ⟨areaIndex (4,5,7),true,(6303/31250)⟩,
   ⟨areaIndex (1,5,8),true,(102891/1000000)⟩, ⟨areaIndex (0,1,7),true,(23051/125000)⟩, ⟨areaIndex (2,8,9),true,(186251/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(29543/250000)⟩, ⟨areaIndex (3,7,8),true,(100301/1000000)⟩, ⟨areaIndex (1,7,8),true,(26913/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 134, 8, 149, 60, 22],⟨areaIndex (3,5,8),true,(3957/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 135, 9, 150, 60, 22],⟨areaIndex (4,5,8),true,(162043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[20, 136, 10, 151, 22, 19],⟨areaIndex (4,8,9),false,(245627/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[0, 136, 140, 17, 30, 16, 166],⟨areaIndex (1,2,7),true,(145767/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 140],⟨areaIndex (1,3,5),true,(700151/1000000)⟩⟩, .regular ⟨.polynomial 35,[15, 141],⟨areaIndex (2,3,5),true,(700151/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 142],⟨areaIndex (2,4,5),true,(726587/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 177, 167],⟨areaIndex (0,1,3),true,(46301/125000)⟩⟩,
   .regular ⟨.polynomial 63,[45, 10, 7],⟨areaIndex (0,3,5),true,(79489/200000)⟩⟩, .regular ⟨.polynomial 38,[179, 40, 12],⟨areaIndex (0,3,9),true,(90919/250000)⟩⟩,
   .regular ⟨.polynomial 39,[178, 12, 8],⟨areaIndex (0,4,5),true,(362721/1000000)⟩⟩, .regular ⟨.polynomial 64,[13, 47, 145],⟨areaIndex (0,5,9),true,(398941/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(398941/1000000)⟩, ⟨areaIndex (0,4,5),true,(362721/1000000)⟩, ⟨areaIndex (0,3,9),true,(90919/250000)⟩,
   ⟨areaIndex (0,3,5),true,(79489/200000)⟩, ⟨areaIndex (0,1,3),true,(46301/125000)⟩, ⟨areaIndex (2,4,5),true,(726587/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(700151/1000000)⟩, ⟨areaIndex (1,3,5),true,(700151/1000000)⟩, ⟨areaIndex (1,2,7),true,(145767/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(245627/500000)⟩, ⟨areaIndex (4,5,8),true,(162043/1000000)⟩, ⟨areaIndex (3,5,8),true,(3957/25000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 41,[8, 170, 163],⟨areaIndex (1,2,4),true,(331767/1000000)⟩⟩, .regular ⟨.polynomial 65,[19, 48, 147],⟨areaIndex (1,5,9),true,(406491/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[165, 54, 28],⟨areaIndex (2,4,8),true,(348571/1000000)⟩⟩, .regular ⟨.polynomial 42,[164, 23, 149],⟨areaIndex (2,5,9),true,(372251/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[55, 19, 151],⟨areaIndex (3,5,9),true,(5823/15625)⟩⟩, .regular ⟨.polynomial 44,[27, 20, 150],⟨areaIndex (3,8,9),true,(19941/62500)⟩⟩,
   .regular ⟨.polynomial 45,[23, 155, 153],⟨areaIndex (4,5,9),true,(24231/62500)⟩⟩, .regular ⟨.polynomial 46,[197, 12, 35, 6, 148],⟨areaIndex (1,2,5),true,(6389/31250)⟩⟩,
   .regular ⟨.polynomial 47,[7, 173, 183, 175, 40],⟨areaIndex (1,2,3),true,(7373/50000)⟩⟩, .regular ⟨.polynomial 4,[176, 5, 174, 14, 107],⟨areaIndex (2,4,9),true,(3847/31250)⟩⟩,
   .regular ⟨.polynomial 67,[14, 169, 13, 184, 146],⟨areaIndex (0,3,4),true,(146777/1000000)⟩⟩, .regular ⟨.polynomial 48,[2, 167, 185, 176, 38],⟨areaIndex (1,3,9),true,(17461/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(17461/125000)⟩, ⟨areaIndex (0,3,4),true,(146777/1000000)⟩, ⟨areaIndex (2,4,9),true,(3847/31250)⟩,
   ⟨areaIndex (1,2,3),true,(7373/50000)⟩, ⟨areaIndex (1,2,5),true,(6389/31250)⟩, ⟨areaIndex (4,5,9),true,(24231/62500)⟩,
   ⟨areaIndex (3,8,9),true,(19941/62500)⟩, ⟨areaIndex (3,5,9),true,(5823/15625)⟩, ⟨areaIndex (2,5,9),true,(372251/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(348571/1000000)⟩, ⟨areaIndex (1,5,9),true,(406491/1000000)⟩, ⟨areaIndex (1,2,4),true,(331767/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 68,[17, 168, 2, 171, 41],⟨areaIndex (2,3,4),true,(24733/200000)⟩⟩, .regular ⟨.polynomial 69,[41, 159, 13, 174, 43],⟨areaIndex (0,5,8),true,(343/3125)⟩⟩,
   .regular ⟨.polynomial 50,[6, 25, 21, 175, 112],⟨areaIndex (1,5,8),true,(26867/250000)⟩⟩, .regular ⟨.polynomial 7,[21, 161, 176, 10, 45],⟨areaIndex (3,5,8),true,(159443/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 162, 177, 9, 46],⟨areaIndex (4,5,8),true,(41401/250000)⟩⟩, .regular ⟨.polynomial 52,[165, 4, 39, 22, 1, 180, 29],⟨areaIndex (3,5,7),true,(165311/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 179, 104, 46, 198, 24, 49],⟨areaIndex (0,3,8),true,(134779/1000000)⟩⟩, .regular ⟨.polynomial 55,[0, 15, 13, 47, 21, 180, 117],⟨areaIndex (0,8,9),true,(106031/500000)⟩⟩,
   .regular ⟨.polynomial 56,[44, 16, 14, 12, 8, 181, 118],⟨areaIndex (1,8,9),true,(5691/25000)⟩⟩, .regular ⟨.polynomial 70,[16, 184, 17, 179, 186, 38, 119],⟨areaIndex (4,7,9),true,(48531/500000)⟩⟩,
   .regular ⟨.polynomial 58,[21, 169, 185, 20, 192, 18, 51],⟨areaIndex (1,2,7),true,(1293/8000)⟩⟩, .regular ⟨.polynomial 59,[10, 170, 181, 19, 186, 18, 52],⟨areaIndex (2,3,7),true,(25283/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(25283/200000)⟩, ⟨areaIndex (1,2,7),true,(1293/8000)⟩, ⟨areaIndex (4,7,9),true,(48531/500000)⟩,
   ⟨areaIndex (1,8,9),true,(5691/25000)⟩, ⟨areaIndex (0,8,9),true,(106031/500000)⟩, ⟨areaIndex (0,3,8),true,(134779/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(165311/1000000)⟩, ⟨areaIndex (4,5,8),true,(41401/250000)⟩, ⟨areaIndex (3,5,8),true,(159443/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(26867/250000)⟩, ⟨areaIndex (0,5,8),true,(343/3125)⟩, ⟨areaIndex (2,3,4),true,(24733/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 71,[187, 170, 50, 20, 21, 171, 53],⟨areaIndex (2,7,8),true,(138099/1000000)⟩⟩, .regular ⟨.polynomial 60,[210, 172, 26, 46, 53, 3, 56],⟨areaIndex (0,7,9),true,(6147/40000)⟩⟩,
   .regular ⟨.polynomial 19,[206, 12, 9],⟨areaIndex (0,4,5),true,(92091/250000)⟩⟩, .regular ⟨.polynomial 61,[13, 7, 173],⟨areaIndex (0,5,9),true,(207411/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 198, 191],⟨areaIndex (1,2,4),true,(2781/8000)⟩⟩, .regular ⟨.polynomial 62,[14, 52, 177],⟨areaIndex (1,5,7),true,(335033/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 5, 52],⟨areaIndex (2,3,8),true,(72963/200000)⟩⟩, .regular ⟨.polynomial 22,[194, 6, 57],⟨areaIndex (2,4,8),true,(89459/250000)⟩⟩,
   .regular ⟨.polynomial 23,[193, 7, 180],⟨areaIndex (2,5,7),true,(324099/1000000)⟩⟩, .regular ⟨.polynomial 25,[15, 48, 180],⟨areaIndex (3,5,9),true,(192033/500000)⟩⟩,
   .regular ⟨.polynomial 26,[51, 12, 181],⟨areaIndex (4,5,9),true,(195879/500000)⟩⟩, .regular ⟨.polynomial 27,[40],⟨areaIndex (2,4,9),false,(273413/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(273413/1000000)⟩, ⟨areaIndex (4,5,9),true,(195879/500000)⟩, ⟨areaIndex (3,5,9),true,(192033/500000)⟩,
   ⟨areaIndex (2,5,7),true,(324099/1000000)⟩, ⟨areaIndex (2,4,8),true,(89459/250000)⟩, ⟨areaIndex (2,3,8),true,(72963/200000)⟩,
   ⟨areaIndex (1,5,7),true,(335033/1000000)⟩, ⟨areaIndex (1,2,4),true,(2781/8000)⟩, ⟨areaIndex (0,5,9),true,(207411/500000)⟩,
   ⟨areaIndex (0,4,5),true,(92091/250000)⟩, ⟨areaIndex (0,7,9),true,(6147/40000)⟩, ⟨areaIndex (2,7,8),true,(138099/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(304121/500000)⟩⟩, .regular ⟨.polynomial 28,[33],⟨areaIndex (4,5,9),false,(627749/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11],⟨areaIndex (0,2,5),true,(92091/250000)⟩⟩, .regular ⟨.polynomial 33,[26],⟨areaIndex (2,4,5),false,(175267/200000)⟩⟩,
   .regular ⟨.polynomial 33,[45],⟨areaIndex (2,3,4),false,(273413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[183, 17, 223, 57, 221, 9, 127],⟨areaIndex (4,7,8),true,(64547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[181, 25, 28, 222, 46, 216, 49],⟨areaIndex (1,3,8),true,(87247/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[182, 26, 29, 223, 62, 213, 13],⟨areaIndex (1,7,8),true,(141519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[183, 27, 30, 224, 226, 202, 26],⟨areaIndex (3,7,8),true,(101667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[181, 27, 15, 217, 220, 210, 41],⟨areaIndex (2,7,9),true,(29807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[182, 30, 31, 3, 221, 211, 42],⟨areaIndex (2,8,9),true,(95711/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[145, 29, 14, 23, 237, 51, 234],⟨areaIndex (0,1,7),true,(96063/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(96063/500000)⟩, ⟨areaIndex (2,8,9),true,(95711/500000)⟩, ⟨areaIndex (2,7,9),true,(29807/250000)⟩,
   ⟨areaIndex (3,7,8),true,(101667/1000000)⟩, ⟨areaIndex (1,7,8),true,(141519/1000000)⟩, ⟨areaIndex (1,3,8),true,(87247/250000)⟩,
   ⟨areaIndex (4,7,8),true,(64547/500000)⟩, ⟨areaIndex (2,3,4),false,(273413/1000000)⟩, ⟨areaIndex (2,4,5),false,(175267/200000)⟩,
   ⟨areaIndex (0,2,5),true,(92091/250000)⟩, ⟨areaIndex (4,5,9),false,(627749/1000000)⟩, ⟨areaIndex (2,5,9),false,(304121/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[146, 32, 209, 17, 40, 55],⟨areaIndex (1,5,8),true,(10773/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[62, 4, 24, 25, 54, 208, 32],⟨areaIndex (4,5,7),true,(26377/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[10, 0, 17, 213, 235, 11],⟨areaIndex (0,2,7),true,(55001/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[63, 9, 26, 214, 216, 207, 45],⟨areaIndex (3,7,9),true,(128031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 198, 5, 213, 13, 24],⟨areaIndex (0,5,8),true,(29937/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[16, 199, 6, 214, 151, 218],⟨areaIndex (2,3,8),false,(615421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 200, 7, 215, 14, 44],⟨areaIndex (2,4,8),false,(58953/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 201, 8, 216, 61, 21],⟨areaIndex (3,5,8),true,(10361/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 202, 9, 217, 61, 21],⟨areaIndex (4,5,8),true,(85497/500000)⟩⟩, .regular ⟨.polynomial 34,[12, 205],⟨areaIndex (1,3,5),true,(701517/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 206],⟨areaIndex (2,3,5),true,(701517/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 207],⟨areaIndex (2,4,5),true,(45559/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(45559/62500)⟩, ⟨areaIndex (2,3,5),true,(701517/1000000)⟩, ⟨areaIndex (1,3,5),true,(701517/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(85497/500000)⟩, ⟨areaIndex (3,5,8),true,(10361/62500)⟩, ⟨areaIndex (2,4,8),false,(58953/100000)⟩,
   ⟨areaIndex (2,3,8),false,(615421/1000000)⟩, ⟨areaIndex (0,5,8),true,(29937/250000)⟩, ⟨areaIndex (3,7,9),true,(128031/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(55001/200000)⟩, ⟨areaIndex (4,5,7),true,(26377/125000)⟩, ⟨areaIndex (1,5,8),true,(10773/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 37,[12, 242, 232],⟨areaIndex (0,1,3),true,(189063/500000)⟩⟩, .regular ⟨.polynomial 63,[42, 8, 5],⟨areaIndex (0,3,5),true,(420303/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[244, 36, 10],⟨areaIndex (0,3,9),true,(187353/500000)⟩⟩, .regular ⟨.polynomial 39,[243, 10, 6],⟨areaIndex (0,4,5),true,(191871/500000)⟩⟩,
   .regular ⟨.polynomial 64,[11, 44, 210],⟨areaIndex (0,5,9),true,(42481/100000)⟩⟩, .regular ⟨.polynomial 65,[16, 44, 211],⟨areaIndex (1,5,9),true,(42837/100000)⟩⟩,
   .regular ⟨.polynomial 66,[229, 41, 24],⟨areaIndex (2,4,8),true,(360193/1000000)⟩⟩, .regular ⟨.polynomial 42,[228, 20, 213],⟨areaIndex (2,5,9),true,(188711/500000)⟩⟩,
   .regular ⟨.polynomial 43,[50, 16, 215],⟨areaIndex (3,5,9),true,(193171/500000)⟩⟩, .regular ⟨.polynomial 44,[24, 17, 214],⟨areaIndex (3,8,9),true,(161349/500000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 48, 217],⟨areaIndex (4,5,9),true,(200539/500000)⟩⟩, .regular ⟨.polynomial 46,[261, 11, 32, 42, 212],⟨areaIndex (1,2,5),true,(27769/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(27769/125000)⟩, ⟨areaIndex (4,5,9),true,(200539/500000)⟩, ⟨areaIndex (3,8,9),true,(161349/500000)⟩,
   ⟨areaIndex (3,5,9),true,(193171/500000)⟩, ⟨areaIndex (2,5,9),true,(188711/500000)⟩, ⟨areaIndex (2,4,8),true,(360193/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(42837/100000)⟩, ⟨areaIndex (0,5,9),true,(42481/100000)⟩, ⟨areaIndex (0,4,5),true,(191871/500000)⟩,
   ⟨areaIndex (0,3,9),true,(187353/500000)⟩, ⟨areaIndex (0,3,5),true,(420303/1000000)⟩, ⟨areaIndex (0,1,3),true,(189063/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 47,[43, 237, 247, 59, 36],⟨areaIndex (1,2,3),true,(80153/500000)⟩⟩, .regular ⟨.polynomial 4,[60, 5, 238, 13, 171],⟨areaIndex (2,4,9),true,(63101/500000)⟩⟩,
   .regular ⟨.polynomial 67,[13, 233, 12, 248, 210],⟨areaIndex (0,3,4),true,(153943/1000000)⟩⟩, .regular ⟨.polynomial 48,[2, 231, 249, 240, 34],⟨areaIndex (1,3,9),true,(149427/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 232, 2, 235, 38],⟨areaIndex (2,3,4),true,(3959/31250)⟩⟩, .regular ⟨.polynomial 69,[38, 223, 12, 238, 40],⟨areaIndex (0,5,8),true,(30319/250000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 22, 20, 239, 176],⟨areaIndex (1,5,8),true,(56267/500000)⟩⟩, .regular ⟨.polynomial 7,[20, 225, 240, 10, 42],⟨areaIndex (3,5,8),true,(166333/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 226, 241, 9, 43],⟨areaIndex (4,5,8),true,(172779/1000000)⟩⟩, .regular ⟨.polynomial 52,[229, 4, 36, 21, 1, 244, 26],⟨areaIndex (3,5,7),true,(85967/500000)⟩⟩,
   .regular ⟨.polynomial 53,[21, 49, 254, 43, 264, 10, 180],⟨areaIndex (0,1,7),true,(39133/200000)⟩⟩, .regular ⟨.polynomial 54,[8, 244, 169, 44, 263, 24, 43],⟨areaIndex (0,3,8),true,(17501/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(17501/125000)⟩, ⟨areaIndex (0,1,7),true,(39133/200000)⟩, ⟨areaIndex (3,5,7),true,(85967/500000)⟩,
   ⟨areaIndex (4,5,8),true,(172779/1000000)⟩, ⟨areaIndex (3,5,8),true,(166333/1000000)⟩, ⟨areaIndex (1,5,8),true,(56267/500000)⟩,
   ⟨areaIndex (0,5,8),true,(30319/250000)⟩, ⟨areaIndex (2,3,4),true,(3959/31250)⟩, ⟨areaIndex (1,3,9),true,(149427/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(153943/1000000)⟩, ⟨areaIndex (2,4,9),true,(63101/500000)⟩, ⟨areaIndex (1,2,3),true,(80153/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 55,[0, 16, 14, 45, 21, 245, 182],⟨areaIndex (0,8,9),true,(227739/1000000)⟩⟩, .regular ⟨.polynomial 56,[42, 17, 15, 13, 9, 246, 183],⟨areaIndex (1,8,9),true,(239581/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[17, 249, 18, 244, 251, 36, 184],⟨areaIndex (4,7,9),true,(99949/1000000)⟩⟩, .regular ⟨.polynomial 58,[58, 234, 250, 21, 257, 19, 49],⟨areaIndex (1,2,7),true,(42719/250000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 235, 246, 20, 251, 19, 50],⟨areaIndex (2,3,7),true,(131919/1000000)⟩⟩, .regular ⟨.polynomial 71,[252, 235, 47, 21, 22, 236, 51],⟨areaIndex (2,7,8),true,(28951/200000)⟩⟩,
   .regular ⟨.polynomial 60,[275, 237, 26, 44, 51, 3, 50],⟨areaIndex (0,7,9),true,(161917/1000000)⟩⟩, .regular ⟨.polynomial 18,[8, 273, 263],⟨areaIndex (0,1,3),true,(76333/200000)⟩⟩,
   .regular ⟨.polynomial 19,[272, 14, 11],⟨areaIndex (0,4,5),true,(77411/200000)⟩⟩, .regular ⟨.polynomial 61,[15, 8, 239],⟨areaIndex (0,5,9),true,(88403/200000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 264, 257],⟨areaIndex (1,2,4),true,(89219/250000)⟩⟩, .regular ⟨.polynomial 62,[16, 51, 243],⟨areaIndex (1,5,7),true,(347053/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(347053/1000000)⟩, ⟨areaIndex (1,2,4),true,(89219/250000)⟩, ⟨areaIndex (0,5,9),true,(88403/200000)⟩,
   ⟨areaIndex (0,4,5),true,(77411/200000)⟩, ⟨areaIndex (0,1,3),true,(76333/200000)⟩, ⟨areaIndex (0,7,9),true,(161917/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(28951/200000)⟩, ⟨areaIndex (2,3,7),true,(131919/1000000)⟩, ⟨areaIndex (1,2,7),true,(42719/250000)⟩,
   ⟨areaIndex (4,7,9),true,(99949/1000000)⟩, ⟨areaIndex (1,8,9),true,(239581/1000000)⟩, ⟨areaIndex (0,8,9),true,(227739/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 21,[7, 6, 51],⟨areaIndex (2,3,8),true,(378341/1000000)⟩⟩, .regular ⟨.polynomial 22,[260, 7, 55],⟨areaIndex (2,4,8),true,(366849/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[259, 8, 246],⟨areaIndex (2,5,7),true,(66151/200000)⟩⟩, .regular ⟨.polynomial 25,[17, 47, 246],⟨areaIndex (3,5,9),true,(78593/200000)⟩⟩,
   .regular ⟨.polynomial 26,[50, 13, 247],⟨areaIndex (4,5,9),true,(80793/200000)⟩⟩, .regular ⟨.polynomial 27,[41],⟨areaIndex (2,4,9),false,(16941/62500)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(119207/200000)⟩⟩, .regular ⟨.polynomial 28,[35],⟨areaIndex (4,5,9),false,(311289/500000)⟩⟩,
   .regular ⟨.polynomial 31,[11],⟨areaIndex (0,2,5),true,(77411/200000)⟩⟩, .regular ⟨.polynomial 33,[28],⟨areaIndex (2,4,5),false,(27291/31250)⟩⟩,
   .regular ⟨.polynomial 33,[46],⟨areaIndex (2,3,4),false,(16941/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[249, 18, 289, 56, 287, 9, 193],⟨areaIndex (4,7,8),true,(130371/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(130371/1000000)⟩, ⟨areaIndex (2,3,4),false,(16941/62500)⟩, ⟨areaIndex (2,4,5),false,(27291/31250)⟩,
   ⟨areaIndex (0,2,5),true,(77411/200000)⟩, ⟨areaIndex (4,5,9),false,(311289/500000)⟩, ⟨areaIndex (2,5,9),false,(119207/200000)⟩,
   ⟨areaIndex (2,4,9),false,(16941/62500)⟩, ⟨areaIndex (4,5,9),true,(80793/200000)⟩, ⟨areaIndex (3,5,9),true,(78593/200000)⟩,
   ⟨areaIndex (2,5,7),true,(66151/200000)⟩, ⟨areaIndex (2,4,8),true,(366849/1000000)⟩, ⟨areaIndex (2,3,8),true,(378341/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[247, 27, 30, 288, 16, 282, 50],⟨areaIndex (1,3,8),true,(44063/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[248, 28, 31, 289, 26, 279, 13],⟨areaIndex (1,7,8),true,(18289/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[249, 29, 32, 290, 292, 268, 28],⟨areaIndex (3,7,8),true,(5123/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[247, 29, 15, 283, 286, 276, 43],⟨areaIndex (2,7,9),true,(119713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[248, 32, 33, 3, 287, 277, 44],⟨areaIndex (2,8,9),true,(38851/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[211, 31, 14, 24, 303, 21, 300],⟨areaIndex (0,1,7),true,(198267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[212, 34, 275, 17, 42, 56],⟨areaIndex (1,5,8),true,(11267/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[61, 4, 25, 26, 55, 274, 34],⟨areaIndex (4,5,7),true,(215977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[10, 0, 17, 279, 301, 11],⟨areaIndex (0,2,7),true,(28281/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[62, 9, 27, 280, 282, 273, 47],⟨areaIndex (3,7,9),true,(25847/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 264, 5, 279, 13, 24],⟨areaIndex (0,5,8),true,(1617/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[16, 265, 6, 280, 217, 284],⟨areaIndex (2,3,8),false,(609449/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(609449/1000000)⟩, ⟨areaIndex (0,5,8),true,(1617/12500)⟩, ⟨areaIndex (3,7,9),true,(25847/200000)⟩,
   ⟨areaIndex (0,2,7),true,(28281/100000)⟩, ⟨areaIndex (4,5,7),true,(215977/1000000)⟩, ⟨areaIndex (1,5,8),true,(11267/100000)⟩,
   ⟨areaIndex (0,1,7),true,(198267/1000000)⟩, ⟨areaIndex (2,8,9),true,(38851/200000)⟩, ⟨areaIndex (2,7,9),true,(119713/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(5123/50000)⟩, ⟨areaIndex (1,7,8),true,(18289/125000)⟩, ⟨areaIndex (1,3,8),true,(44063/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 266, 7, 281, 14, 46],⟨areaIndex (2,4,8),false,(581093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 267, 8, 282, 62, 21],⟨areaIndex (3,5,8),true,(170773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 268, 9, 283, 62, 21],⟨areaIndex (4,5,8),true,(176769/1000000)⟩⟩, .regular ⟨.polynomial 34,[12, 271],⟨areaIndex (1,3,5),true,(70231/100000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 272],⟨areaIndex (2,3,5),true,(70231/100000)⟩⟩, .regular ⟨.polynomial 36,[17, 273],⟨areaIndex (2,4,5),true,(730221/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 308, 298],⟨areaIndex (0,1,3),true,(384267/1000000)⟩⟩, .regular ⟨.polynomial 63,[43, 8, 5],⟨areaIndex (0,3,5),true,(440141/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[310, 37, 10],⟨areaIndex (0,3,9),true,(48019/125000)⟩⟩, .regular ⟨.polynomial 39,[309, 10, 6],⟨areaIndex (0,4,5),true,(399129/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[11, 45, 276],⟨areaIndex (0,5,9),true,(450099/1000000)⟩⟩, .regular ⟨.polynomial 65,[16, 45, 277],⟨areaIndex (1,5,9),true,(445251/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(445251/1000000)⟩, ⟨areaIndex (0,5,9),true,(450099/1000000)⟩, ⟨areaIndex (0,4,5),true,(399129/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(48019/125000)⟩, ⟨areaIndex (0,3,5),true,(440141/1000000)⟩, ⟨areaIndex (0,1,3),true,(384267/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(730221/1000000)⟩, ⟨areaIndex (2,3,5),true,(70231/100000)⟩, ⟨areaIndex (1,3,5),true,(70231/100000)⟩,
   ⟨areaIndex (4,5,8),true,(176769/1000000)⟩, ⟨areaIndex (3,5,8),true,(170773/1000000)⟩, ⟨areaIndex (2,4,8),false,(581093/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 66,[295, 42, 24],⟨areaIndex (2,4,8),true,(184063/500000)⟩⟩, .regular ⟨.polynomial 42,[294, 20, 279],⟨areaIndex (2,5,9),true,(76051/200000)⟩⟩,
   .regular ⟨.polynomial 43,[52, 16, 281],⟨areaIndex (3,5,9),true,(394169/1000000)⟩⟩, .regular ⟨.polynomial 44,[24, 17, 280],⟨areaIndex (3,8,9),true,(64939/200000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 49, 283],⟨areaIndex (4,5,9),true,(204463/500000)⟩⟩, .regular ⟨.polynomial 46,[327, 11, 32, 42, 278],⟨areaIndex (1,2,5),true,(116859/500000)⟩⟩,
   .regular ⟨.polynomial 47,[43, 303, 313, 61, 36],⟨areaIndex (1,2,3),true,(20739/125000)⟩⟩, .regular ⟨.polynomial 4,[62, 5, 304, 13, 237],⟨areaIndex (2,4,9),true,(127987/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[13, 299, 12, 314, 276],⟨areaIndex (0,3,4),true,(160109/1000000)⟩⟩, .regular ⟨.polynomial 48,[2, 297, 315, 306, 34],⟨areaIndex (1,3,9),true,(3053/20000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 298, 2, 301, 38],⟨areaIndex (2,3,4),true,(64099/500000)⟩⟩, .regular ⟨.polynomial 69,[38, 289, 12, 304, 40],⟨areaIndex (0,5,8),true,(65311/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(65311/500000)⟩, ⟨areaIndex (2,3,4),true,(64099/500000)⟩, ⟨areaIndex (1,3,9),true,(3053/20000)⟩,
   ⟨areaIndex (0,3,4),true,(160109/1000000)⟩, ⟨areaIndex (2,4,9),true,(127987/1000000)⟩, ⟨areaIndex (1,2,3),true,(20739/125000)⟩,
   ⟨areaIndex (1,2,5),true,(116859/500000)⟩, ⟨areaIndex (4,5,9),true,(204463/500000)⟩, ⟨areaIndex (3,8,9),true,(64939/200000)⟩,
   ⟨areaIndex (3,5,9),true,(394169/1000000)⟩, ⟨areaIndex (2,5,9),true,(76051/200000)⟩, ⟨areaIndex (2,4,8),true,(184063/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 50,[6, 22, 20, 305, 242],⟨areaIndex (1,5,8),true,(116017/1000000)⟩⟩, .regular ⟨.polynomial 7,[20, 291, 306, 10, 42],⟨areaIndex (3,5,8),true,(42771/250000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 292, 307, 9, 43],⟨areaIndex (4,5,8),true,(88871/500000)⟩⟩, .regular ⟨.polynomial 53,[20, 48, 319, 42, 329, 9, 245],⟨areaIndex (0,1,7),true,(203781/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 309, 234, 43, 328, 23, 42],⟨areaIndex (0,3,8),true,(7187/50000)⟩⟩, .regular ⟨.polynomial 55,[0, 15, 13, 44, 20, 310, 247],⟨areaIndex (0,8,9),true,(59553/250000)⟩⟩,
   .regular ⟨.polynomial 56,[41, 16, 14, 12, 8, 311, 248],⟨areaIndex (1,8,9),true,(49421/200000)⟩⟩, .regular ⟨.polynomial 72,[25, 333, 21, 62, 46, 309, 292],⟨areaIndex (3,5,7),true,(17759/100000)⟩⟩,
   .regular ⟨.polynomial 70,[17, 315, 18, 310, 317, 36, 250],⟨areaIndex (4,7,9),true,(101551/1000000)⟩⟩, .regular ⟨.polynomial 58,[58, 300, 316, 21, 323, 19, 49],⟨areaIndex (1,2,7),true,(88311/500000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 301, 312, 20, 317, 19, 50],⟨areaIndex (2,3,7),true,(8427/62500)⟩⟩, .regular ⟨.polynomial 71,[318, 301, 47, 21, 22, 302, 51],⟨areaIndex (2,7,8),true,(148509/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(148509/1000000)⟩, ⟨areaIndex (2,3,7),true,(8427/62500)⟩, ⟨areaIndex (1,2,7),true,(88311/500000)⟩,
   ⟨areaIndex (4,7,9),true,(101551/1000000)⟩, ⟨areaIndex (3,5,7),true,(17759/100000)⟩, ⟨areaIndex (1,8,9),true,(49421/200000)⟩,
   ⟨areaIndex (0,8,9),true,(59553/250000)⟩, ⟨areaIndex (0,3,8),true,(7187/50000)⟩, ⟨areaIndex (0,1,7),true,(203781/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(88871/500000)⟩, ⟨areaIndex (3,5,8),true,(42771/250000)⟩, ⟨areaIndex (1,5,8),true,(116017/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 60,[341, 303, 26, 44, 51, 3, 50],⟨areaIndex (0,7,9),true,(167649/1000000)⟩⟩, .regular ⟨.polynomial 18,[9, 339, 329],⟨areaIndex (0,1,3),true,(389781/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[338, 14, 11],⟨areaIndex (0,4,5),true,(100341/250000)⟩⟩, .regular ⟨.polynomial 61,[15, 9, 305],⟨areaIndex (0,5,9),true,(230917/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 330, 323],⟨areaIndex (1,2,4),true,(181311/500000)⟩⟩, .regular ⟨.polynomial 62,[16, 51, 309],⟨areaIndex (1,5,7),true,(355329/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 6, 51],⟨areaIndex (2,3,8),true,(385801/1000000)⟩⟩, .regular ⟨.polynomial 22,[326, 7, 55],⟨areaIndex (2,4,8),true,(9297/25000)⟩⟩,
   .regular ⟨.polynomial 23,[325, 8, 312],⟨areaIndex (2,5,7),true,(334509/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 47, 312],⟨areaIndex (3,5,9),true,(15993/40000)⟩⟩,
   .regular ⟨.polynomial 26,[50, 13, 313],⟨areaIndex (4,5,9),true,(12829/31250)⟩⟩, .regular ⟨.polynomial 27,[41],⟨areaIndex (2,4,9),false,(269779/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(269779/1000000)⟩, ⟨areaIndex (4,5,9),true,(12829/31250)⟩, ⟨areaIndex (3,5,9),true,(15993/40000)⟩,
   ⟨areaIndex (2,5,7),true,(334509/1000000)⟩, ⟨areaIndex (2,4,8),true,(9297/25000)⟩, ⟨areaIndex (2,3,8),true,(385801/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(355329/1000000)⟩, ⟨areaIndex (1,2,4),true,(181311/500000)⟩, ⟨areaIndex (0,5,9),true,(230917/500000)⟩,
   ⟨areaIndex (0,4,5),true,(100341/250000)⟩, ⟨areaIndex (0,1,3),true,(389781/1000000)⟩, ⟨areaIndex (0,7,9),true,(167649/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(18421/31250)⟩⟩, .regular ⟨.polynomial 28,[35],⟨areaIndex (4,5,9),false,(123949/200000)⟩⟩,
   .regular ⟨.polynomial 31,[11],⟨areaIndex (0,2,5),true,(100341/250000)⟩⟩, .regular ⟨.polynomial 33,[28],⟨areaIndex (2,4,5),false,(435901/500000)⟩⟩,
   .regular ⟨.polynomial 33,[46],⟨areaIndex (2,3,4),false,(269779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[315, 18, 355, 56, 353, 9, 259],⟨areaIndex (4,7,8),true,(26227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[313, 27, 30, 354, 16, 348, 50],⟨areaIndex (1,3,8),true,(177557/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[314, 28, 31, 355, 27, 345, 13],⟨areaIndex (1,7,8),true,(149819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[315, 29, 32, 356, 358, 334, 24],⟨areaIndex (3,7,8),true,(51569/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[313, 25, 15, 349, 352, 342, 43],⟨areaIndex (2,7,9),true,(119979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[314, 32, 33, 3, 353, 343, 44],⟨areaIndex (2,8,9),true,(9801/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[277, 33, 340, 16, 41, 55],⟨areaIndex (1,5,8),true,(116097/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(116097/1000000)⟩, ⟨areaIndex (2,8,9),true,(9801/50000)⟩, ⟨areaIndex (2,7,9),true,(119979/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(51569/500000)⟩, ⟨areaIndex (1,7,8),true,(149819/1000000)⟩, ⟨areaIndex (1,3,8),true,(177557/500000)⟩,
   ⟨areaIndex (4,7,8),true,(26227/200000)⟩, ⟨areaIndex (2,3,4),false,(269779/1000000)⟩, ⟨areaIndex (2,4,5),false,(435901/500000)⟩,
   ⟨areaIndex (0,2,5),true,(100341/250000)⟩, ⟨areaIndex (4,5,9),false,(123949/200000)⟩, ⟨areaIndex (2,5,9),false,(18421/31250)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[60, 3, 24, 25, 54, 339, 33],⟨areaIndex (4,5,7),true,(43917/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[9, 0, 16, 344, 366, 10],⟨areaIndex (0,2,7),true,(287573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[61, 8, 26, 345, 347, 338, 46],⟨areaIndex (3,7,9),true,(130081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[14, 329, 4, 344, 12, 23],⟨areaIndex (0,5,8),true,(27237/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[15, 330, 5, 345, 282, 349],⟨areaIndex (2,3,8),false,(75767/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[16, 331, 6, 346, 13, 45],⟨areaIndex (2,4,8),false,(23061/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[17, 332, 7, 347, 61, 20],⟨areaIndex (3,5,8),true,(173881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[18, 333, 8, 348, 61, 20],⟨areaIndex (4,5,8),true,(89987/500000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 336],⟨areaIndex (1,3,5),true,(175747/250000)⟩⟩, .regular ⟨.polynomial 35,[12, 337],⟨areaIndex (2,3,5),true,(175747/250000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 338],⟨areaIndex (2,4,5),true,(146197/200000)⟩⟩, .regular ⟨.polynomial 63,[42, 7, 4],⟨areaIndex (0,3,5),true,(226903/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(226903/500000)⟩, ⟨areaIndex (2,4,5),true,(146197/200000)⟩, ⟨areaIndex (2,3,5),true,(175747/250000)⟩,
   ⟨areaIndex (1,3,5),true,(175747/250000)⟩, ⟨areaIndex (4,5,8),true,(89987/500000)⟩, ⟨areaIndex (3,5,8),true,(173881/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(23061/40000)⟩, ⟨areaIndex (2,3,8),false,(75767/125000)⟩, ⟨areaIndex (0,5,8),true,(27237/200000)⟩,
   ⟨areaIndex (3,7,9),true,(130081/1000000)⟩, ⟨areaIndex (0,2,7),true,(287573/1000000)⟩, ⟨areaIndex (4,5,7),true,(43917/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 38,[374, 35, 9],⟨areaIndex (0,3,9),true,(39073/100000)⟩⟩, .regular ⟨.polynomial 39,[373, 9, 5],⟨areaIndex (0,4,5),true,(409159/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[10, 44, 340],⟨areaIndex (0,5,9),true,(467397/1000000)⟩⟩, .regular ⟨.polynomial 65,[15, 44, 341],⟨areaIndex (1,5,9),true,(228101/500000)⟩⟩,
   .regular ⟨.polynomial 66,[359, 40, 22],⟨areaIndex (2,4,8),true,(93161/250000)⟩⟩, .regular ⟨.polynomial 42,[358, 18, 343],⟨areaIndex (2,5,9),true,(19101/50000)⟩⟩,
   .regular ⟨.polynomial 43,[46, 15, 345],⟨areaIndex (3,5,9),true,(400671/1000000)⟩⟩, .regular ⟨.polynomial 44,[22, 16, 344],⟨areaIndex (3,8,9),true,(326219/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 47, 347],⟨areaIndex (4,5,9),true,(51767/125000)⟩⟩, .regular ⟨.polynomial 46,[391, 10, 30, 40, 342],⟨areaIndex (1,2,5),true,(7569/31250)⟩⟩,
   .regular ⟨.polynomial 47,[41, 367, 377, 59, 34],⟨areaIndex (1,2,3),true,(84599/500000)⟩⟩, .regular ⟨.polynomial 4,[60, 5, 368, 12, 301],⟨areaIndex (2,4,9),true,(128947/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(128947/1000000)⟩, ⟨areaIndex (1,2,3),true,(84599/500000)⟩, ⟨areaIndex (1,2,5),true,(7569/31250)⟩,
   ⟨areaIndex (4,5,9),true,(51767/125000)⟩, ⟨areaIndex (3,8,9),true,(326219/1000000)⟩, ⟨areaIndex (3,5,9),true,(400671/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(19101/50000)⟩, ⟨areaIndex (2,4,8),true,(93161/250000)⟩, ⟨areaIndex (1,5,9),true,(228101/500000)⟩,
   ⟨areaIndex (0,5,9),true,(467397/1000000)⟩, ⟨areaIndex (0,4,5),true,(409159/1000000)⟩, ⟨areaIndex (0,3,9),true,(39073/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 67,[46, 363, 12, 378, 340],⟨areaIndex (0,3,4),true,(82239/500000)⟩⟩, .regular ⟨.polynomial 48,[2, 361, 379, 370, 32],⟨areaIndex (1,3,9),true,(30901/200000)⟩⟩,
   .regular ⟨.polynomial 68,[15, 362, 2, 365, 36],⟨areaIndex (2,3,4),true,(64521/500000)⟩⟩, .regular ⟨.polynomial 69,[36, 353, 12, 368, 38],⟨areaIndex (0,5,8),true,(68531/500000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 21, 19, 369, 306],⟨areaIndex (1,5,8),true,(23703/200000)⟩⟩, .regular ⟨.polynomial 7,[19, 355, 370, 10, 40],⟨areaIndex (3,5,8),true,(87061/500000)⟩⟩,
   .regular ⟨.polynomial 8,[19, 356, 371, 9, 41],⟨areaIndex (4,5,8),true,(180663/1000000)⟩⟩, .regular ⟨.polynomial 53,[53, 46, 383, 40, 393, 9, 309],⟨areaIndex (0,1,7),true,(209743/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 373, 298, 41, 392, 22, 40],⟨areaIndex (0,3,8),true,(146449/1000000)⟩⟩, .regular ⟨.polynomial 55,[0, 15, 13, 42, 20, 374, 311],⟨areaIndex (0,8,9),true,(30763/125000)⟩⟩,
   .regular ⟨.polynomial 56,[39, 16, 14, 12, 8, 375, 312],⟨areaIndex (1,8,9),true,(252527/1000000)⟩⟩, .regular ⟨.polynomial 72,[24, 397, 21, 60, 44, 373, 356],⟨areaIndex (3,5,7),true,(182033/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(182033/1000000)⟩, ⟨areaIndex (1,8,9),true,(252527/1000000)⟩, ⟨areaIndex (0,8,9),true,(30763/125000)⟩,
   ⟨areaIndex (0,3,8),true,(146449/1000000)⟩, ⟨areaIndex (0,1,7),true,(209743/1000000)⟩, ⟨areaIndex (4,5,8),true,(180663/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(87061/500000)⟩, ⟨areaIndex (1,5,8),true,(23703/200000)⟩, ⟨areaIndex (0,5,8),true,(68531/500000)⟩,
   ⟨areaIndex (2,3,4),true,(64521/500000)⟩, ⟨areaIndex (1,3,9),true,(30901/200000)⟩, ⟨areaIndex (0,3,4),true,(82239/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 70,[17, 379, 18, 374, 381, 35, 314],⟨areaIndex (4,7,9),true,(102769/1000000)⟩⟩, .regular ⟨.polynomial 58,[56, 364, 380, 21, 387, 19, 47],⟨areaIndex (1,2,7),true,(901/5000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 365, 376, 20, 381, 19, 48],⟨areaIndex (2,3,7),true,(8551/62500)⟩⟩, .regular ⟨.polynomial 71,[382, 365, 45, 21, 22, 366, 49],⟨areaIndex (2,7,8),true,(37677/250000)⟩⟩,
   .regular ⟨.polynomial 60,[405, 367, 26, 42, 49, 3, 48],⟨areaIndex (0,7,9),true,(171669/1000000)⟩⟩, .regular ⟨.polynomial 18,[9, 403, 393],⟨areaIndex (0,1,3),true,(395743/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[402, 14, 11],⟨areaIndex (0,4,5),true,(16429/40000)⟩⟩, .regular ⟨.polynomial 61,[15, 9, 369],⟨areaIndex (0,5,9),true,(238083/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 394, 387],⟨areaIndex (1,2,4),true,(1831/5000)⟩⟩, .regular ⟨.polynomial 73,[361, 397, 9],⟨areaIndex (1,5,7),false,(357569/500000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 50, 374],⟨areaIndex (1,5,7),true,(180667/500000)⟩⟩, .regular ⟨.polynomial 21,[8, 7, 50],⟨areaIndex (2,3,8),true,(195331/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(195331/500000)⟩, ⟨areaIndex (1,5,7),true,(180667/500000)⟩, ⟨areaIndex (1,5,7),false,(357569/500000)⟩,
   ⟨areaIndex (1,2,4),true,(1831/5000)⟩, ⟨areaIndex (0,5,9),true,(238083/500000)⟩, ⟨areaIndex (0,4,5),true,(16429/40000)⟩,
   ⟨areaIndex (0,1,3),true,(395743/1000000)⟩, ⟨areaIndex (0,7,9),true,(171669/1000000)⟩, ⟨areaIndex (2,7,8),true,(37677/250000)⟩,
   ⟨areaIndex (2,3,7),true,(8551/62500)⟩, ⟨areaIndex (1,2,7),true,(901/5000)⟩, ⟨areaIndex (4,7,9),true,(102769/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 22,[391, 8, 54],⟨areaIndex (2,4,8),true,(374843/1000000)⟩⟩, .regular ⟨.polynomial 23,[390, 9, 377],⟨areaIndex (2,5,7),true,(84177/250000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 47, 377],⟨areaIndex (3,5,9),true,(202557/500000)⟩⟩, .regular ⟨.polynomial 26,[50, 14, 378],⟨areaIndex (4,5,9),true,(207677/500000)⟩⟩,
   .regular ⟨.polynomial 27,[41],⟨areaIndex (2,4,9),false,(53803/200000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(292323/500000)⟩⟩,
   .regular ⟨.polynomial 28,[36],⟨areaIndex (4,5,9),false,(30899/50000)⟩⟩, .regular ⟨.polynomial 31,[12],⟨areaIndex (0,2,5),true,(16429/40000)⟩⟩,
   .regular ⟨.polynomial 33,[29],⟨areaIndex (2,4,5),false,(435479/500000)⟩⟩, .regular ⟨.polynomial 33,[46],⟨areaIndex (2,3,4),false,(53803/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[380, 19, 420, 56, 418, 9, 324],⟨areaIndex (4,7,8),true,(13159/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[378, 28, 31, 419, 17, 413, 50],⟨areaIndex (1,3,8),true,(357001/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(357001/1000000)⟩, ⟨areaIndex (4,7,8),true,(13159/100000)⟩, ⟨areaIndex (2,3,4),false,(53803/200000)⟩,
   ⟨areaIndex (2,4,5),false,(435479/500000)⟩, ⟨areaIndex (0,2,5),true,(16429/40000)⟩, ⟨areaIndex (4,5,9),false,(30899/50000)⟩,
   ⟨areaIndex (2,5,9),false,(292323/500000)⟩, ⟨areaIndex (2,4,9),false,(53803/200000)⟩, ⟨areaIndex (4,5,9),true,(207677/500000)⟩,
   ⟨areaIndex (3,5,9),true,(202557/500000)⟩, ⟨areaIndex (2,5,7),true,(84177/250000)⟩, ⟨areaIndex (2,4,8),true,(374843/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[379, 29, 32, 420, 28, 410, 13],⟨areaIndex (1,7,8),true,(19043/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[380, 30, 33, 421, 423, 399, 25],⟨areaIndex (3,7,8),true,(103671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[378, 26, 15, 414, 417, 407, 44],⟨areaIndex (2,7,9),true,(24029/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[379, 33, 34, 3, 418, 408, 45],⟨areaIndex (2,8,9),true,(49301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[18, 392, 3, 35, 418, 403, 402],⟨areaIndex (3,4,8),true,(29297/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[343, 35, 406, 17, 43, 56],⟨areaIndex (1,5,8),true,(118579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[61, 4, 26, 27, 55, 405, 35],⟨areaIndex (4,5,7),true,(44381/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[10, 0, 17, 410, 432, 11],⟨areaIndex (0,2,7),true,(290461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[62, 9, 28, 411, 413, 404, 48],⟨areaIndex (3,7,9),true,(6531/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 395, 5, 410, 13, 25],⟨areaIndex (0,5,8),true,(70539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[16, 396, 6, 411, 348, 415],⟨areaIndex (2,3,8),false,(603653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 397, 7, 412, 14, 47],⟨areaIndex (2,4,8),false,(573359/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(573359/1000000)⟩, ⟨areaIndex (2,3,8),false,(603653/1000000)⟩, ⟨areaIndex (0,5,8),true,(70539/500000)⟩,
   ⟨areaIndex (3,7,9),true,(6531/50000)⟩, ⟨areaIndex (0,2,7),true,(290461/1000000)⟩, ⟨areaIndex (4,5,7),true,(44381/200000)⟩,
   ⟨areaIndex (1,5,8),true,(118579/1000000)⟩, ⟨areaIndex (3,4,8),true,(29297/250000)⟩, ⟨areaIndex (2,8,9),true,(49301/250000)⟩,
   ⟨areaIndex (2,7,9),true,(24029/200000)⟩, ⟨areaIndex (3,7,8),true,(103671/1000000)⟩, ⟨areaIndex (1,7,8),true,(19043/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 398, 8, 413, 62, 21],⟨areaIndex (3,5,8),true,(88133/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 399, 9, 414, 62, 21],⟨areaIndex (4,5,8),true,(45587/250000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 402],⟨areaIndex (1,3,5),true,(703521/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 403],⟨areaIndex (2,3,5),true,(703521/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 404],⟨areaIndex (2,4,5),true,(9143/12500)⟩⟩, .regular ⟨.polynomial 63,[44, 7, 4],⟨areaIndex (0,3,5),true,(463793/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[440, 37, 9],⟨areaIndex (0,3,9),true,(395289/1000000)⟩⟩, .regular ⟨.polynomial 39,[439, 9, 5],⟨areaIndex (0,4,5),true,(208213/500000)⟩⟩,
   .regular ⟨.polynomial 64,[10, 46, 406],⟨areaIndex (0,5,9),true,(240091/500000)⟩⟩, .regular ⟨.polynomial 65,[15, 46, 407],⟨areaIndex (1,5,9),true,(232053/500000)⟩⟩,
   .regular ⟨.polynomial 66,[425, 42, 23],⟨areaIndex (2,4,8),true,(187649/500000)⟩⟩, .regular ⟨.polynomial 42,[424, 19, 409],⟨areaIndex (2,5,9),true,(95801/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(95801/250000)⟩, ⟨areaIndex (2,4,8),true,(187649/500000)⟩, ⟨areaIndex (1,5,9),true,(232053/500000)⟩,
   ⟨areaIndex (0,5,9),true,(240091/500000)⟩, ⟨areaIndex (0,4,5),true,(208213/500000)⟩, ⟨areaIndex (0,3,9),true,(395289/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(463793/1000000)⟩, ⟨areaIndex (2,4,5),true,(9143/12500)⟩, ⟨areaIndex (2,3,5),true,(703521/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(703521/1000000)⟩, ⟨areaIndex (4,5,8),true,(45587/250000)⟩, ⟨areaIndex (3,5,8),true,(88133/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 43,[48, 15, 411],⟨areaIndex (3,5,9),true,(405653/1000000)⟩⟩, .regular ⟨.polynomial 44,[23, 16, 410],⟨areaIndex (3,8,9),true,(327291/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 49, 413],⟨areaIndex (4,5,9),true,(208837/500000)⟩⟩, .regular ⟨.polynomial 46,[457, 10, 31, 42, 408],⟨areaIndex (1,2,5),true,(247773/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[43, 433, 443, 61, 35],⟨areaIndex (1,2,3),true,(171207/1000000)⟩⟩, .regular ⟨.polynomial 4,[62, 5, 434, 12, 367],⟨areaIndex (2,4,9),true,(64759/500000)⟩⟩,
   .regular ⟨.polynomial 67,[48, 429, 12, 444, 406],⟨areaIndex (0,3,4),true,(41963/250000)⟩⟩, .regular ⟨.polynomial 48,[2, 427, 445, 436, 33],⟨areaIndex (1,3,9),true,(155639/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[15, 428, 2, 431, 37],⟨areaIndex (2,3,4),true,(25913/200000)⟩⟩, .regular ⟨.polynomial 69,[37, 419, 12, 434, 39],⟨areaIndex (0,5,8),true,(141717/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 21, 19, 435, 372],⟨areaIndex (1,5,8),true,(3759/31250)⟩⟩, .regular ⟨.polynomial 7,[19, 421, 436, 10, 41],⟨areaIndex (3,5,8),true,(44109/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(44109/250000)⟩, ⟨areaIndex (1,5,8),true,(3759/31250)⟩, ⟨areaIndex (0,5,8),true,(141717/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(25913/200000)⟩, ⟨areaIndex (1,3,9),true,(155639/1000000)⟩, ⟨areaIndex (0,3,4),true,(41963/250000)⟩,
   ⟨areaIndex (2,4,9),true,(64759/500000)⟩, ⟨areaIndex (1,2,3),true,(171207/1000000)⟩, ⟨areaIndex (1,2,5),true,(247773/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(208837/500000)⟩, ⟨areaIndex (3,8,9),true,(327291/1000000)⟩, ⟨areaIndex (3,5,9),true,(405653/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 8,[19, 422, 437, 9, 42],⟨areaIndex (4,5,8),true,(18279/100000)⟩⟩, .regular ⟨.polynomial 53,[55, 47, 449, 41, 459, 9, 375],⟨areaIndex (0,1,7),true,(6701/31250)⟩⟩,
   .regular ⟨.polynomial 54,[7, 439, 33, 42, 458, 22, 41],⟨areaIndex (0,3,8),true,(148307/1000000)⟩⟩, .regular ⟨.polynomial 55,[0, 15, 13, 43, 20, 440, 377],⟨areaIndex (0,8,9),true,(1257/5000)⟩⟩,
   .regular ⟨.polynomial 56,[40, 16, 14, 12, 8, 441, 378],⟨areaIndex (1,8,9),true,(256199/1000000)⟩⟩, .regular ⟨.polynomial 72,[24, 463, 21, 62, 45, 439, 422],⟨areaIndex (3,5,7),true,(185117/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[17, 445, 18, 440, 447, 35, 380],⟨areaIndex (4,7,9),true,(103639/1000000)⟩⟩, .regular ⟨.polynomial 58,[58, 430, 446, 21, 453, 19, 48],⟨areaIndex (1,2,7),true,(182621/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 431, 442, 20, 447, 19, 49],⟨areaIndex (2,3,7),true,(138213/1000000)⟩⟩, .regular ⟨.polynomial 71,[448, 431, 46, 21, 22, 432, 50],⟨areaIndex (2,7,8),true,(19009/125000)⟩⟩,
   .regular ⟨.polynomial 60,[471, 433, 26, 43, 50, 3, 49],⟨areaIndex (0,7,9),true,(174431/1000000)⟩⟩, .regular ⟨.polynomial 18,[9, 469, 459],⟨areaIndex (0,1,3),true,(25027/62500)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(25027/62500)⟩, ⟨areaIndex (0,7,9),true,(174431/1000000)⟩, ⟨areaIndex (2,7,8),true,(19009/125000)⟩,
   ⟨areaIndex (2,3,7),true,(138213/1000000)⟩, ⟨areaIndex (1,2,7),true,(182621/1000000)⟩, ⟨areaIndex (4,7,9),true,(103639/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(185117/1000000)⟩, ⟨areaIndex (1,8,9),true,(256199/1000000)⟩, ⟨areaIndex (0,8,9),true,(1257/5000)⟩,
   ⟨areaIndex (0,3,8),true,(148307/1000000)⟩, ⟨areaIndex (0,1,7),true,(6701/31250)⟩, ⟨areaIndex (4,5,8),true,(18279/100000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 19,[468, 14, 11],⟨areaIndex (0,4,5),true,(417507/1000000)⟩⟩, .regular ⟨.polynomial 61,[15, 9, 435],⟨areaIndex (0,5,9),true,(486117/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 460, 453],⟨areaIndex (1,2,4),true,(368621/1000000)⟩⟩, .regular ⟨.polynomial 73,[427, 463, 9],⟨areaIndex (1,5,7),false,(356027/500000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 51, 440],⟨areaIndex (1,5,7),true,(5713/15625)⟩⟩, .regular ⟨.polynomial 21,[8, 7, 51],⟨areaIndex (2,3,8),true,(98489/250000)⟩⟩,
   .regular ⟨.polynomial 22,[457, 8, 55],⟨areaIndex (2,4,8),true,(188331/500000)⟩⟩, .regular ⟨.polynomial 23,[456, 9, 443],⟨areaIndex (2,5,7),true,(42259/125000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 47, 443],⟨areaIndex (3,5,9),true,(408737/1000000)⟩⟩, .regular ⟨.polynomial 26,[50, 14, 444],⟨areaIndex (4,5,9),true,(26159/62500)⟩⟩,
   .regular ⟨.polynomial 27,[41],⟨areaIndex (2,4,9),false,(3357/12500)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(36341/62500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(36341/62500)⟩, ⟨areaIndex (2,4,9),false,(3357/12500)⟩, ⟨areaIndex (4,5,9),true,(26159/62500)⟩,
   ⟨areaIndex (3,5,9),true,(408737/1000000)⟩, ⟨areaIndex (2,5,7),true,(42259/125000)⟩, ⟨areaIndex (2,4,8),true,(188331/500000)⟩,
   ⟨areaIndex (2,3,8),true,(98489/250000)⟩, ⟨areaIndex (1,5,7),true,(5713/15625)⟩, ⟨areaIndex (1,5,7),false,(356027/500000)⟩,
   ⟨areaIndex (1,2,4),true,(368621/1000000)⟩, ⟨areaIndex (0,5,9),true,(486117/1000000)⟩, ⟨areaIndex (0,4,5),true,(417507/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 28,[36],⟨areaIndex (4,5,9),false,(154199/250000)⟩⟩, .regular ⟨.polynomial 31,[12],⟨areaIndex (0,2,5),true,(417507/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[29],⟨areaIndex (2,4,5),false,(174087/200000)⟩⟩, .regular ⟨.polynomial 33,[46],⟨areaIndex (2,3,4),false,(3357/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[446, 19, 486, 56, 484, 9, 59],⟨areaIndex (4,7,8),true,(16487/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[444, 28, 31, 485, 17, 479, 50],⟨areaIndex (1,3,8),true,(35849/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[445, 29, 32, 486, 28, 476, 13],⟨areaIndex (1,7,8),true,(38571/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[446, 30, 33, 487, 489, 465, 25],⟨areaIndex (3,7,8),true,(104041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[444, 26, 15, 480, 483, 473, 44],⟨areaIndex (2,7,9),true,(1879/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[445, 33, 34, 3, 484, 474, 45],⟨areaIndex (2,8,9),true,(49517/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[18, 458, 3, 35, 484, 469, 468],⟨areaIndex (3,4,8),true,(117293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[409, 35, 472, 17, 43, 56],⟨areaIndex (1,5,8),true,(60167/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(60167/500000)⟩, ⟨areaIndex (3,4,8),true,(117293/1000000)⟩, ⟨areaIndex (2,8,9),true,(49517/250000)⟩,
   ⟨areaIndex (2,7,9),true,(1879/15625)⟩, ⟨areaIndex (3,7,8),true,(104041/1000000)⟩, ⟨areaIndex (1,7,8),true,(38571/250000)⟩,
   ⟨areaIndex (1,3,8),true,(35849/100000)⟩, ⟨areaIndex (4,7,8),true,(16487/125000)⟩, ⟨areaIndex (2,3,4),false,(3357/12500)⟩,
   ⟨areaIndex (2,4,5),false,(174087/200000)⟩, ⟨areaIndex (0,2,5),true,(417507/1000000)⟩, ⟨areaIndex (4,5,9),false,(154199/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[61, 4, 26, 27, 55, 471, 35],⟨areaIndex (4,5,7),true,(44719/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[10, 0, 17, 476, 498, 11],⟨areaIndex (0,2,7),true,(7309/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[62, 9, 28, 477, 479, 470, 48],⟨areaIndex (3,7,9),true,(65501/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 461, 5, 476, 13, 25],⟨areaIndex (0,5,8),true,(9033/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[16, 462, 6, 477, 414, 481],⟨areaIndex (2,3,8),false,(601989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 463, 7, 478, 14, 47],⟨areaIndex (2,4,8),false,(571279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 464, 8, 479, 62, 21],⟨areaIndex (3,5,8),true,(88949/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 465, 9, 480, 62, 21],⟨areaIndex (4,5,8),true,(45983/250000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 468],⟨areaIndex (1,3,5),true,(703891/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 469],⟨areaIndex (2,3,5),true,(703891/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 470],⟨areaIndex (2,4,5),true,(365873/500000)⟩⟩, .regular ⟨.polynomial 74,[9, 505, 38],⟨areaIndex (0,2,3),true,(523573/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(523573/1000000)⟩, ⟨areaIndex (2,4,5),true,(365873/500000)⟩, ⟨areaIndex (2,3,5),true,(703891/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(703891/1000000)⟩, ⟨areaIndex (4,5,8),true,(45983/250000)⟩, ⟨areaIndex (3,5,8),true,(88949/500000)⟩,
   ⟨areaIndex (2,4,8),false,(571279/1000000)⟩, ⟨areaIndex (2,3,8),false,(601989/1000000)⟩, ⟨areaIndex (0,5,8),true,(9033/62500)⟩,
   ⟨areaIndex (3,7,9),true,(65501/500000)⟩, ⟨areaIndex (0,2,7),true,(7309/25000)⟩, ⟨areaIndex (4,5,7),true,(44719/200000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 63,[45, 8, 5],⟨areaIndex (0,3,5),true,(470733/1000000)⟩⟩, .regular ⟨.polynomial 38,[507, 38, 10],⟨areaIndex (0,3,9),true,(398433/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[506, 10, 6],⟨areaIndex (0,4,5),true,(21073/50000)⟩⟩, .regular ⟨.polynomial 64,[11, 47, 473],⟨areaIndex (0,5,9),true,(15279/31250)⟩⟩,
   .regular ⟨.polynomial 65,[16, 47, 474],⟨areaIndex (1,5,9),true,(469533/1000000)⟩⟩, .regular ⟨.polynomial 66,[492, 43, 24],⟨areaIndex (2,4,8),true,(47121/125000)⟩⟩,
   .regular ⟨.polynomial 42,[491, 20, 476],⟨areaIndex (2,5,9),true,(96017/250000)⟩⟩, .regular ⟨.polynomial 43,[49, 16, 478],⟨areaIndex (3,5,9),true,(409119/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[24, 17, 477],⟨areaIndex (3,8,9),true,(328043/1000000)⟩⟩, .regular ⟨.polynomial 45,[20, 50, 480],⟨areaIndex (4,5,9),true,(210117/500000)⟩⟩,
   .regular ⟨.polynomial 46,[524, 11, 32, 43, 475],⟨areaIndex (1,2,5),true,(251769/1000000)⟩⟩, .regular ⟨.polynomial 47,[44, 500, 510, 62, 36],⟨areaIndex (1,2,3),true,(172517/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(172517/1000000)⟩, ⟨areaIndex (1,2,5),true,(251769/1000000)⟩, ⟨areaIndex (4,5,9),true,(210117/500000)⟩,
   ⟨areaIndex (3,8,9),true,(328043/1000000)⟩, ⟨areaIndex (3,5,9),true,(409119/1000000)⟩, ⟨areaIndex (2,5,9),true,(96017/250000)⟩,
   ⟨areaIndex (2,4,8),true,(47121/125000)⟩, ⟨areaIndex (1,5,9),true,(469533/1000000)⟩, ⟨areaIndex (0,5,9),true,(15279/31250)⟩,
   ⟨areaIndex (0,4,5),true,(21073/50000)⟩, ⟨areaIndex (0,3,9),true,(398433/1000000)⟩, ⟨areaIndex (0,3,5),true,(470733/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 4,[63, 5, 501, 13, 434],⟨areaIndex (2,4,9),true,(64947/500000)⟩⟩, .regular ⟨.polynomial 67,[49, 496, 12, 511, 473],⟨areaIndex (0,3,4),true,(21281/125000)⟩⟩,
   .regular ⟨.polynomial 48,[2, 494, 512, 503, 34],⟨areaIndex (1,3,9),true,(39089/250000)⟩⟩, .regular ⟨.polynomial 68,[16, 495, 2, 498, 38],⟨areaIndex (2,3,4),true,(129917/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[38, 486, 12, 501, 40],⟨areaIndex (0,5,8),true,(72489/500000)⟩⟩, .regular ⟨.polynomial 50,[6, 22, 20, 502, 439],⟨areaIndex (1,5,8),true,(24311/200000)⟩⟩,
   .regular ⟨.polynomial 7,[20, 488, 503, 10, 42],⟨areaIndex (3,5,8),true,(89009/500000)⟩⟩, .regular ⟨.polynomial 8,[20, 489, 504, 9, 43],⟨areaIndex (4,5,8),true,(184251/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[56, 48, 516, 42, 526, 9, 442],⟨areaIndex (0,1,7),true,(5447/25000)⟩⟩, .regular ⟨.polynomial 54,[7, 506, 34, 43, 525, 23, 42],⟨areaIndex (0,3,8),true,(29931/200000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 15, 13, 44, 20, 507, 444],⟨areaIndex (0,8,9),true,(63807/250000)⟩⟩, .regular ⟨.polynomial 56,[41, 16, 14, 12, 8, 508, 445],⟨areaIndex (1,8,9),true,(258893/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(258893/1000000)⟩, ⟨areaIndex (0,8,9),true,(63807/250000)⟩, ⟨areaIndex (0,3,8),true,(29931/200000)⟩,
   ⟨areaIndex (0,1,7),true,(5447/25000)⟩, ⟨areaIndex (4,5,8),true,(184251/1000000)⟩, ⟨areaIndex (3,5,8),true,(89009/500000)⟩,
   ⟨areaIndex (1,5,8),true,(24311/200000)⟩, ⟨areaIndex (0,5,8),true,(72489/500000)⟩, ⟨areaIndex (2,3,4),true,(129917/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(39089/250000)⟩, ⟨areaIndex (0,3,4),true,(21281/125000)⟩, ⟨areaIndex (2,4,9),true,(64947/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 72,[25, 530, 21, 63, 46, 506, 489],⟨areaIndex (3,5,7),true,(93657/500000)⟩⟩, .regular ⟨.polynomial 70,[17, 512, 18, 507, 514, 36, 447],⟨areaIndex (4,7,9),true,(1629/15625)⟩⟩,
   .regular ⟨.polynomial 58,[59, 497, 513, 21, 520, 19, 49],⟨areaIndex (1,2,7),true,(36857/200000)⟩⟩, .regular ⟨.polynomial 59,[11, 498, 509, 20, 514, 19, 50],⟨areaIndex (2,3,7),true,(8699/62500)⟩⟩,
   .regular ⟨.polynomial 71,[515, 498, 47, 21, 22, 499, 51],⟨areaIndex (2,7,8),true,(15299/100000)⟩⟩, .regular ⟨.polynomial 75,[29, 500, 28, 44, 51, 38, 451],⟨areaIndex (0,7,9),true,(441/2500)⟩⟩,
   .regular ⟨.polynomial 18,[9, 536, 526],⟨areaIndex (0,1,3),true,(10097/25000)⟩⟩, .regular ⟨.polynomial 19,[535, 14, 11],⟨areaIndex (0,4,5),true,(422229/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[15, 9, 502],⟨areaIndex (0,5,9),true,(246603/500000)⟩⟩, .regular ⟨.polynomial 20,[6, 527, 520],⟨areaIndex (1,2,4),true,(74057/200000)⟩⟩,
   .regular ⟨.polynomial 73,[494, 530, 9],⟨areaIndex (1,5,7),false,(709857/1000000)⟩⟩, .regular ⟨.polynomial 62,[17, 52, 507],⟨areaIndex (1,5,7),true,(368839/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(368839/1000000)⟩, ⟨areaIndex (1,5,7),false,(709857/1000000)⟩, ⟨areaIndex (1,2,4),true,(74057/200000)⟩,
   ⟨areaIndex (0,5,9),true,(246603/500000)⟩, ⟨areaIndex (0,4,5),true,(422229/1000000)⟩, ⟨areaIndex (0,1,3),true,(10097/25000)⟩,
   ⟨areaIndex (0,7,9),true,(441/2500)⟩, ⟨areaIndex (2,7,8),true,(15299/100000)⟩, ⟨areaIndex (2,3,7),true,(8699/62500)⟩,
   ⟨areaIndex (1,2,7),true,(36857/200000)⟩, ⟨areaIndex (4,7,9),true,(1629/15625)⟩, ⟨areaIndex (3,5,7),true,(93657/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 21,[8, 7, 52],⟨areaIndex (2,3,8),true,(79243/200000)⟩⟩, .regular ⟨.polynomial 22,[524, 8, 56],⟨areaIndex (2,4,8),true,(188943/500000)⟩⟩,
   .regular ⟨.polynomial 23,[523, 9, 510],⟨areaIndex (2,5,7),true,(33899/100000)⟩⟩, .regular ⟨.polynomial 25,[14, 48, 510],⟨areaIndex (3,5,9),true,(102829/250000)⟩⟩,
   .regular ⟨.polynomial 26,[51, 14, 511],⟨areaIndex (4,5,9),true,(420851/1000000)⟩⟩, .regular ⟨.polynomial 27,[42],⟨areaIndex (2,4,9),false,(134127/500000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(579149/1000000)⟩⟩, .regular ⟨.polynomial 28,[36],⟨areaIndex (4,5,9),false,(153983/250000)⟩⟩,
   .regular ⟨.polynomial 31,[12],⟨areaIndex (0,2,5),true,(422229/1000000)⟩⟩, .regular ⟨.polynomial 33,[29],⟨areaIndex (2,4,5),false,(870083/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[47],⟨areaIndex (2,3,4),false,(134127/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[513, 19, 553, 57, 551, 9, 60],⟨areaIndex (4,7,8),true,(66059/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(66059/500000)⟩, ⟨areaIndex (2,3,4),false,(134127/500000)⟩, ⟨areaIndex (2,4,5),false,(870083/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(422229/1000000)⟩, ⟨areaIndex (4,5,9),false,(153983/250000)⟩, ⟨areaIndex (2,5,9),false,(579149/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(134127/500000)⟩, ⟨areaIndex (4,5,9),true,(420851/1000000)⟩, ⟨areaIndex (3,5,9),true,(102829/250000)⟩,
   ⟨areaIndex (2,5,7),true,(33899/100000)⟩, ⟨areaIndex (2,4,8),true,(188943/500000)⟩, ⟨areaIndex (2,3,8),true,(79243/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[511, 28, 31, 552, 17, 546, 51],⟨areaIndex (1,3,8),true,(359581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[512, 29, 32, 553, 28, 543, 13],⟨areaIndex (1,7,8),true,(38929/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[513, 30, 33, 554, 556, 532, 25],⟨areaIndex (3,7,8),true,(6519/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[511, 26, 15, 547, 550, 540, 44],⟨areaIndex (2,7,9),true,(60169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[512, 33, 34, 3, 551, 541, 45],⟨areaIndex (2,8,9),true,(198701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[18, 525, 3, 35, 551, 536, 535],⟨areaIndex (3,4,8),true,(14671/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[476, 35, 539, 17, 43, 57],⟨areaIndex (1,5,8),true,(121589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[62, 4, 26, 27, 56, 538, 35],⟨areaIndex (4,5,7),true,(22477/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[10, 0, 17, 543, 565, 11],⟨areaIndex (0,2,7),true,(36707/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[63, 9, 28, 544, 546, 537, 48],⟨areaIndex (3,7,9),true,(131263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 528, 5, 543, 13, 25],⟨areaIndex (0,5,8),true,(147/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[16, 529, 6, 544, 481, 548],⟨areaIndex (2,3,8),false,(300387/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(300387/500000)⟩, ⟨areaIndex (0,5,8),true,(147/1000)⟩, ⟨areaIndex (3,7,9),true,(131263/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(36707/125000)⟩, ⟨areaIndex (4,5,7),true,(22477/100000)⟩, ⟨areaIndex (1,5,8),true,(121589/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(14671/125000)⟩, ⟨areaIndex (2,8,9),true,(198701/1000000)⟩, ⟨areaIndex (2,7,9),true,(60169/500000)⟩,
   ⟨areaIndex (3,7,8),true,(6519/62500)⟩, ⟨areaIndex (1,7,8),true,(38929/250000)⟩, ⟨areaIndex (1,3,8),true,(359581/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 530, 7, 545, 14, 47],⟨areaIndex (2,4,8),false,(142447/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 531, 8, 546, 63, 21],⟨areaIndex (3,5,8),true,(4477/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 532, 9, 547, 63, 21],⟨areaIndex (4,5,8),true,(46271/250000)⟩⟩, .regular ⟨.polynomial 34,[12, 535],⟨areaIndex (1,3,5),true,(352077/500000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 536],⟨areaIndex (2,3,5),true,(352077/500000)⟩⟩, .regular ⟨.polynomial 36,[17, 537],⟨areaIndex (2,4,5),true,(11437/15625)⟩⟩,
   .regular ⟨.polynomial 74,[9, 572, 38],⟨areaIndex (0,2,3),true,(6573/12500)⟩⟩, .regular ⟨.polynomial 63,[45, 8, 5],⟨areaIndex (0,3,5),true,(95147/200000)⟩⟩,
   .regular ⟨.polynomial 38,[574, 38, 10],⟨areaIndex (0,3,9),true,(400663/1000000)⟩⟩, .regular ⟨.polynomial 39,[573, 10, 6],⟨areaIndex (0,4,5),true,(106271/250000)⟩⟩,
   .regular ⟨.polynomial 64,[11, 47, 540],⟨areaIndex (0,5,9),true,(123807/250000)⟩⟩, .regular ⟨.polynomial 65,[16, 47, 541],⟨areaIndex (1,5,9),true,(236741/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(236741/500000)⟩, ⟨areaIndex (0,5,9),true,(123807/250000)⟩, ⟨areaIndex (0,4,5),true,(106271/250000)⟩,
   ⟨areaIndex (0,3,9),true,(400663/1000000)⟩, ⟨areaIndex (0,3,5),true,(95147/200000)⟩, ⟨areaIndex (0,2,3),true,(6573/12500)⟩,
   ⟨areaIndex (2,4,5),true,(11437/15625)⟩, ⟨areaIndex (2,3,5),true,(352077/500000)⟩, ⟨areaIndex (1,3,5),true,(352077/500000)⟩,
   ⟨areaIndex (4,5,8),true,(46271/250000)⟩, ⟨areaIndex (3,5,8),true,(4477/25000)⟩, ⟨areaIndex (2,4,8),false,(142447/250000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 66,[559, 43, 24],⟨areaIndex (2,4,8),true,(94527/250000)⟩⟩, .regular ⟨.polynomial 42,[558, 20, 543],⟨areaIndex (2,5,9),true,(384701/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[49, 16, 545],⟨areaIndex (3,5,9),true,(411577/1000000)⟩⟩, .regular ⟨.polynomial 44,[24, 17, 544],⟨areaIndex (3,8,9),true,(328567/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 50, 547],⟨areaIndex (4,5,9),true,(211013/500000)⟩⟩, .regular ⟨.polynomial 46,[591, 11, 32, 43, 542],⟨areaIndex (1,2,5),true,(63641/250000)⟩⟩,
   .regular ⟨.polynomial 47,[44, 567, 577, 62, 36],⟨areaIndex (1,2,3),true,(173413/1000000)⟩⟩, .regular ⟨.polynomial 4,[63, 5, 568, 13, 501],⟨areaIndex (2,4,9),true,(32539/250000)⟩⟩,
   .regular ⟨.polynomial 67,[49, 563, 12, 578, 540],⟨areaIndex (0,3,4),true,(171981/1000000)⟩⟩, .regular ⟨.polynomial 48,[2, 561, 579, 570, 34],⟨areaIndex (1,3,9),true,(31369/200000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 562, 2, 565, 38],⟨areaIndex (2,3,4),true,(32543/250000)⟩⟩, .regular ⟨.polynomial 69,[38, 553, 12, 568, 40],⟨areaIndex (0,5,8),true,(5893/40000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(5893/40000)⟩, ⟨areaIndex (2,3,4),true,(32543/250000)⟩, ⟨areaIndex (1,3,9),true,(31369/200000)⟩,
   ⟨areaIndex (0,3,4),true,(171981/1000000)⟩, ⟨areaIndex (2,4,9),true,(32539/250000)⟩, ⟨areaIndex (1,2,3),true,(173413/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(63641/250000)⟩, ⟨areaIndex (4,5,9),true,(211013/500000)⟩, ⟨areaIndex (3,8,9),true,(328567/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(411577/1000000)⟩, ⟨areaIndex (2,5,9),true,(384701/1000000)⟩, ⟨areaIndex (2,4,8),true,(94527/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 50,[6, 22, 20, 569, 506],⟨areaIndex (1,5,8),true,(61231/500000)⟩⟩, .regular ⟨.polynomial 7,[20, 555, 570, 10, 42],⟨areaIndex (3,5,8),true,(44791/250000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 556, 571, 9, 43],⟨areaIndex (4,5,8),true,(46327/250000)⟩⟩, .regular ⟨.polynomial 53,[56, 48, 583, 42, 593, 9, 509],⟨areaIndex (0,1,7),true,(44069/200000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 573, 34, 43, 592, 23, 42],⟨areaIndex (0,3,8),true,(75301/500000)⟩⟩, .regular ⟨.polynomial 55,[0, 15, 13, 44, 20, 574, 511],⟨areaIndex (0,8,9),true,(51583/200000)⟩⟩,
   .regular ⟨.polynomial 56,[41, 16, 14, 12, 8, 575, 512],⟨areaIndex (1,8,9),true,(130407/500000)⟩⟩, .regular ⟨.polynomial 72,[25, 597, 21, 63, 46, 573, 556],⟨areaIndex (3,5,7),true,(23609/125000)⟩⟩,
   .regular ⟨.polynomial 70,[17, 579, 18, 574, 581, 36, 514],⟨areaIndex (4,7,9),true,(52347/500000)⟩⟩, .regular ⟨.polynomial 58,[59, 564, 580, 21, 587, 19, 49],⟨areaIndex (1,2,7),true,(185487/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 565, 576, 20, 581, 19, 50],⟨areaIndex (2,3,7),true,(27977/200000)⟩⟩, .regular ⟨.polynomial 71,[582, 565, 47, 21, 22, 566, 51],⟨areaIndex (2,7,8),true,(153651/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(153651/1000000)⟩, ⟨areaIndex (2,3,7),true,(27977/200000)⟩, ⟨areaIndex (1,2,7),true,(185487/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(52347/500000)⟩, ⟨areaIndex (3,5,7),true,(23609/125000)⟩, ⟨areaIndex (1,8,9),true,(130407/500000)⟩,
   ⟨areaIndex (0,8,9),true,(51583/200000)⟩, ⟨areaIndex (0,3,8),true,(75301/500000)⟩, ⟨areaIndex (0,1,7),true,(44069/200000)⟩,
   ⟨areaIndex (4,5,8),true,(46327/250000)⟩, ⟨areaIndex (3,5,8),true,(44791/250000)⟩, ⟨areaIndex (1,5,8),true,(61231/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 75,[29, 567, 28, 44, 51, 38, 518],⟨areaIndex (0,7,9),true,(89071/500000)⟩⟩, .regular ⟨.polynomial 18,[9, 603, 593],⟨areaIndex (0,1,3),true,(81269/200000)⟩⟩,
   .regular ⟨.polynomial 19,[602, 14, 11],⟨areaIndex (0,4,5),true,(425633/1000000)⟩⟩, .regular ⟨.polynomial 61,[15, 9, 569],⟨areaIndex (0,5,9),true,(1557/3125)⟩⟩,
   .regular ⟨.polynomial 20,[6, 594, 587],⟨areaIndex (1,2,4),true,(371487/1000000)⟩⟩, .regular ⟨.polynomial 73,[561, 597, 9],⟨areaIndex (1,5,7),false,(708299/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 52, 574],⟨areaIndex (1,5,7),true,(185589/500000)⟩⟩, .regular ⟨.polynomial 21,[8, 7, 52],⟨areaIndex (2,3,8),true,(4973/12500)⟩⟩,
   .regular ⟨.polynomial 22,[591, 8, 56],⟨areaIndex (2,4,8),true,(378769/1000000)⟩⟩, .regular ⟨.polynomial 23,[590, 9, 577],⟨areaIndex (2,5,7),true,(339651/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 48, 577],⟨areaIndex (3,5,9),true,(82627/200000)⟩⟩, .regular ⟨.polynomial 26,[51, 14, 578],⟨areaIndex (4,5,9),true,(6601/15625)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(6601/15625)⟩, ⟨areaIndex (3,5,9),true,(82627/200000)⟩, ⟨areaIndex (2,5,7),true,(339651/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(378769/1000000)⟩, ⟨areaIndex (2,3,8),true,(4973/12500)⟩, ⟨areaIndex (1,5,7),true,(185589/500000)⟩,
   ⟨areaIndex (1,5,7),false,(708299/1000000)⟩, ⟨areaIndex (1,2,4),true,(371487/1000000)⟩, ⟨areaIndex (0,5,9),true,(1557/3125)⟩,
   ⟨areaIndex (0,4,5),true,(425633/1000000)⟩, ⟨areaIndex (0,1,3),true,(81269/200000)⟩, ⟨areaIndex (0,7,9),true,(89071/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 28,[0],⟨areaIndex (2,5,9),false,(9024/15625)⟩⟩, .regular ⟨.polynomial 28,[35],⟨areaIndex (4,5,9),false,(615299/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11],⟨areaIndex (0,2,5),true,(425633/1000000)⟩⟩, .regular ⟨.polynomial 33,[28],⟨areaIndex (2,4,5),false,(217457/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[578, 17, 618, 55, 616, 7, 58],⟨areaIndex (4,7,8),true,(33069/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[576, 26, 29, 617, 15, 611, 49],⟨areaIndex (1,3,8),true,(90093/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[577, 27, 30, 618, 26, 608, 11],⟨areaIndex (1,7,8),true,(31351/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[578, 28, 31, 619, 621, 597, 23],⟨areaIndex (3,7,8),true,(104491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[576, 24, 13, 612, 615, 605, 42],⟨areaIndex (2,7,9),true,(120397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[577, 31, 32, 3, 616, 606, 43],⟨areaIndex (2,8,9),true,(49791/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[16, 590, 3, 33, 616, 601, 600],⟨areaIndex (3,4,8),true,(117421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[541, 33, 604, 15, 41, 55],⟨areaIndex (1,5,8),true,(61243/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(61243/500000)⟩, ⟨areaIndex (3,4,8),true,(117421/1000000)⟩, ⟨areaIndex (2,8,9),true,(49791/250000)⟩,
   ⟨areaIndex (2,7,9),true,(120397/1000000)⟩, ⟨areaIndex (3,7,8),true,(104491/1000000)⟩, ⟨areaIndex (1,7,8),true,(31351/200000)⟩,
   ⟨areaIndex (1,3,8),true,(90093/250000)⟩, ⟨areaIndex (4,7,8),true,(33069/250000)⟩, ⟨areaIndex (2,4,5),false,(217457/250000)⟩,
   ⟨areaIndex (0,2,5),true,(425633/1000000)⟩, ⟨areaIndex (4,5,9),false,(615299/1000000)⟩, ⟨areaIndex (2,5,9),false,(9024/15625)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[60, 4, 24, 25, 54, 603, 33],⟨areaIndex (4,5,7),true,(225627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[9, 0, 15, 608, 630, 10],⟨areaIndex (0,2,7),true,(294591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[61, 9, 26, 609, 611, 602, 46],⟨areaIndex (3,7,9),true,(16431/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[14, 593, 5, 608, 12, 23],⟨areaIndex (0,5,8),true,(14877/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[15, 594, 6, 609, 546, 613],⟨areaIndex (2,3,8),false,(299959/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[16, 595, 7, 610, 60, 18],⟨areaIndex (3,5,8),true,(35983/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[17, 596, 8, 611, 60, 18],⟨areaIndex (4,5,8),true,(23237/125000)⟩⟩, .regular ⟨.polynomial 34,[11, 599],⟨areaIndex (1,3,5),true,(704341/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 600],⟨areaIndex (2,3,5),true,(704341/1000000)⟩⟩, .regular ⟨.polynomial 36,[16, 601],⟨areaIndex (2,4,5),true,(366063/500000)⟩⟩,
   .regular ⟨.polynomial 74,[8, 636, 35],⟨areaIndex (0,2,3),true,(131869/250000)⟩⟩, .regular ⟨.polynomial 63,[42, 7, 5],⟨areaIndex (0,3,5),true,(479287/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(479287/1000000)⟩, ⟨areaIndex (0,2,3),true,(131869/250000)⟩, ⟨areaIndex (2,4,5),true,(366063/500000)⟩,
   ⟨areaIndex (2,3,5),true,(704341/1000000)⟩, ⟨areaIndex (1,3,5),true,(704341/1000000)⟩, ⟨areaIndex (4,5,8),true,(23237/125000)⟩,
   ⟨areaIndex (3,5,8),true,(35983/200000)⟩, ⟨areaIndex (2,3,8),false,(299959/500000)⟩, ⟨areaIndex (0,5,8),true,(14877/100000)⟩,
   ⟨areaIndex (3,7,9),true,(16431/125000)⟩, ⟨areaIndex (0,2,7),true,(294591/1000000)⟩, ⟨areaIndex (4,5,7),true,(225627/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 38,[638, 35, 9],⟨areaIndex (0,3,9),true,(40259/100000)⟩⟩, .regular ⟨.polynomial 39,[637, 9, 6],⟨areaIndex (0,4,5),true,(213833/500000)⟩⟩,
   .regular ⟨.polynomial 64,[10, 44, 604],⟨areaIndex (0,5,9),true,(99937/200000)⟩⟩, .regular ⟨.polynomial 65,[15, 44, 605],⟨areaIndex (1,5,9),true,(4763/10000)⟩⟩,
   .regular ⟨.polynomial 66,[623, 40, 23],⟨areaIndex (2,4,8),true,(378927/1000000)⟩⟩, .regular ⟨.polynomial 42,[622, 19, 607],⟨areaIndex (2,5,9),true,(96291/250000)⟩⟩,
   .regular ⟨.polynomial 43,[46, 15, 609],⟨areaIndex (3,5,9),true,(10333/25000)⟩⟩, .regular ⟨.polynomial 44,[23, 16, 608],⟨areaIndex (3,8,9),true,(328939/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 47, 611],⟨areaIndex (4,5,9),true,(423321/1000000)⟩⟩, .regular ⟨.polynomial 46,[655, 11, 30, 40, 606],⟨areaIndex (1,2,5),true,(256591/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 4, 631, 12, 564],⟨areaIndex (2,4,9),true,(130347/1000000)⟩⟩, .regular ⟨.polynomial 67,[45, 626, 11, 641, 603],⟨areaIndex (0,3,4),true,(173213/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(173213/1000000)⟩, ⟨areaIndex (2,4,9),true,(130347/1000000)⟩, ⟨areaIndex (1,2,5),true,(256591/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(423321/1000000)⟩, ⟨areaIndex (3,8,9),true,(328939/1000000)⟩, ⟨areaIndex (3,5,9),true,(10333/25000)⟩,
   ⟨areaIndex (2,5,9),true,(96291/250000)⟩, ⟨areaIndex (2,4,8),true,(378927/1000000)⟩, ⟨areaIndex (1,5,9),true,(4763/10000)⟩,
   ⟨areaIndex (0,5,9),true,(99937/200000)⟩, ⟨areaIndex (0,4,5),true,(213833/500000)⟩, ⟨areaIndex (0,3,9),true,(40259/100000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 68,[14, 624, 1, 627, 34],⟨areaIndex (2,3,4),true,(130359/1000000)⟩⟩, .regular ⟨.polynomial 69,[34, 615, 10, 630, 36],⟨areaIndex (0,5,8),true,(74501/500000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 20, 18, 631, 568],⟨areaIndex (1,5,8),true,(61559/500000)⟩⟩, .regular ⟨.polynomial 7,[18, 617, 632, 8, 38],⟨areaIndex (3,5,8),true,(7199/40000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 618, 633, 7, 39],⟨areaIndex (4,5,8),true,(9303/50000)⟩⟩, .regular ⟨.polynomial 53,[51, 43, 645, 38, 655, 7, 571],⟨areaIndex (0,1,7),true,(222119/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[6, 44, 632, 39, 656, 20, 572],⟨areaIndex (0,4,7),true,(22947/125000)⟩⟩, .regular ⟨.polynomial 54,[7, 636, 32, 40, 655, 22, 39],⟨areaIndex (0,3,8),true,(151283/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 14, 12, 41, 19, 637, 574],⟨areaIndex (0,8,9),true,(129943/500000)⟩⟩, .regular ⟨.polynomial 77,[2, 638, 40, 42, 657, 47, 41],⟨areaIndex (0,7,8),true,(30167/250000)⟩⟩,
   .regular ⟨.polynomial 72,[24, 660, 20, 59, 43, 636, 619],⟨areaIndex (3,5,7),true,(37999/200000)⟩⟩, .regular ⟨.polynomial 70,[16, 642, 17, 637, 644, 34, 577],⟨areaIndex (4,7,9),true,(6563/62500)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(6563/62500)⟩, ⟨areaIndex (3,5,7),true,(37999/200000)⟩, ⟨areaIndex (0,7,8),true,(30167/250000)⟩,
   ⟨areaIndex (0,8,9),true,(129943/500000)⟩, ⟨areaIndex (0,3,8),true,(151283/1000000)⟩, ⟨areaIndex (0,4,7),true,(22947/125000)⟩,
   ⟨areaIndex (0,1,7),true,(222119/1000000)⟩, ⟨areaIndex (4,5,8),true,(9303/50000)⟩, ⟨areaIndex (3,5,8),true,(7199/40000)⟩,
   ⟨areaIndex (1,5,8),true,(61559/500000)⟩, ⟨areaIndex (0,5,8),true,(74501/500000)⟩, ⟨areaIndex (2,3,4),true,(130359/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 58,[55, 627, 643, 20, 650, 18, 46],⟨areaIndex (1,2,7),true,(37271/200000)⟩⟩, .regular ⟨.polynomial 59,[12, 628, 639, 19, 644, 18, 47],⟨areaIndex (2,3,7),true,(14039/100000)⟩⟩,
   .regular ⟨.polynomial 71,[645, 628, 45, 20, 21, 629, 48],⟨areaIndex (2,7,8),true,(154131/1000000)⟩⟩, .regular ⟨.polynomial 75,[28, 630, 27, 42, 48, 36, 581],⟨areaIndex (0,7,9),true,(2803/15625)⟩⟩,
   .regular ⟨.polynomial 18,[10, 666, 656],⟨areaIndex (0,1,3),true,(408119/1000000)⟩⟩, .regular ⟨.polynomial 78,[667, 1, 38],⟨areaIndex (0,3,9),true,(1262/3125)⟩⟩,
   .regular ⟨.polynomial 19,[666, 16, 13],⟨areaIndex (0,4,5),true,(214031/500000)⟩⟩, .regular ⟨.polynomial 79,[17, 9, 635],⟨areaIndex (0,5,7),true,(36267/100000)⟩⟩,
   .regular ⟨.polynomial 61,[18, 11, 634],⟨areaIndex (0,5,9),true,(7842/15625)⟩⟩, .regular ⟨.polynomial 20,[8, 659, 652],⟨areaIndex (1,2,4),true,(74471/200000)⟩⟩,
   .regular ⟨.polynomial 22,[653, 7, 53],⟨areaIndex (2,4,8),true,(379407/1000000)⟩⟩, .regular ⟨.polynomial 23,[652, 8, 639],⟨areaIndex (2,5,7),true,(340131/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(340131/1000000)⟩, ⟨areaIndex (2,4,8),true,(379407/1000000)⟩, ⟨areaIndex (1,2,4),true,(74471/200000)⟩,
   ⟨areaIndex (0,5,9),true,(7842/15625)⟩, ⟨areaIndex (0,5,7),true,(36267/100000)⟩, ⟨areaIndex (0,4,5),true,(214031/500000)⟩,
   ⟨areaIndex (0,3,9),true,(1262/3125)⟩, ⟨areaIndex (0,1,3),true,(408119/1000000)⟩, ⟨areaIndex (0,7,9),true,(2803/15625)⟩,
   ⟨areaIndex (2,7,8),true,(154131/1000000)⟩, ⟨areaIndex (2,3,7),true,(14039/100000)⟩, ⟨areaIndex (1,2,7),true,(37271/200000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 26,[47, 12, 639],⟨areaIndex (4,5,9),true,(84727/200000)⟩⟩, .regular ⟨.polynomial 28,[0],⟨areaIndex (2,5,9),false,(115273/200000)⟩⟩,
   .regular ⟨.polynomial 31,[7],⟨areaIndex (0,2,5),true,(214031/500000)⟩⟩, .regular ⟨.polynomial 32,[42],⟨areaIndex (3,4,5),false,(295659/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[27],⟨areaIndex (2,4,5),false,(869641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[636, 24, 27, 677, 12, 671, 45],⟨areaIndex (1,3,8),true,(360943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[637, 25, 28, 678, 680, 656, 19],⟨areaIndex (3,7,8),true,(837/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[635, 27, 28, 1, 674, 664, 37],⟨areaIndex (2,8,9),true,(199501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[51, 1, 17, 18, 46, 659, 27],⟨areaIndex (4,5,7),true,(707/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[4, 0, 9, 664, 686, 6],⟨areaIndex (0,2,7),true,(147633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[8, 648, 2, 663, 7, 13],⟨areaIndex (0,5,8),true,(150053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[9, 649, 3, 664, 49, 10],⟨areaIndex (4,5,8),true,(186489/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(186489/1000000)⟩, ⟨areaIndex (0,5,8),true,(150053/1000000)⟩, ⟨areaIndex (0,2,7),true,(147633/500000)⟩,
   ⟨areaIndex (4,5,7),true,(707/3125)⟩, ⟨areaIndex (2,8,9),true,(199501/1000000)⟩, ⟨areaIndex (3,7,8),true,(837/8000)⟩,
   ⟨areaIndex (1,3,8),true,(360943/1000000)⟩, ⟨areaIndex (2,4,5),false,(869641/1000000)⟩, ⟨areaIndex (3,4,5),false,(295659/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(214031/500000)⟩, ⟨areaIndex (2,5,9),false,(115273/200000)⟩, ⟨areaIndex (4,5,9),true,(84727/200000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(147633/500000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(1262/3125)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(36267/100000)⟩,
   ⟨areaIndex (0,5,8),true,(150053/1000000)⟩, ⟨areaIndex (0,5,9),true,(7842/15625)⟩, ⟨areaIndex (0,7,8),true,(30167/250000)⟩,
   ⟨areaIndex (1,2,4),true,(74471/200000)⟩, ⟨areaIndex (2,3,5),true,(704341/1000000)⟩, ⟨areaIndex (2,4,5),true,(366063/500000)⟩,
   ⟨areaIndex (2,4,8),true,(379407/1000000)⟩, ⟨areaIndex (3,4,5),false,(295659/1000000)⟩, ⟨areaIndex (4,5,8),true,(186489/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hsub : exported.all (state52.contains) = true := by decide +kernel
  intro e he
  exact hb53 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppppmmpStage1
