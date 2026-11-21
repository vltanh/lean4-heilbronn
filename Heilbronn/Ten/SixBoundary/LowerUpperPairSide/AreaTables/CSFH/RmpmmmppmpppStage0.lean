module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(658871/1000000)), ((21139/200000),(201211/500000)), ((440777/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((285539/1000000),(168893/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((108171/250000),(881851/1000000)), ((151981/1000000),(162803/250000)), ((21133/200000),(691893/1000000)), ((21759/50000),(448587/500000)), ((718779/1000000),(1)), ((119863/1000000),(593601/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(820868667977/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(325686216019/500000000000)⟩, ⟨areaIndex (2,3,5),false,(959007739/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(191409131539/200000000000)⟩, ⟨areaIndex (1,4,9),false,(218187089657/250000000000)⟩, ⟨areaIndex (1,4,5),false,(168893/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(63010148521/100000000000)⟩, ⟨areaIndex (0,2,4),false,(109641080543/125000000000)⟩, ⟨areaIndex (0,1,9),false,(13039445747/20000000000)⟩,
   ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(116042764061/1000000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(285539/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(169247591851/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (820868667977/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (325686216019/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (959007739/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (191409131539/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (218187089657/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (168893/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (63010148521/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (109641080543/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (13039445747/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (177093245907/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (116042764061/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (285539/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (169247591851/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,4,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (2,5,9) 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,3,5,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 1 2 4 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 9 2 4 5 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 4 0 5 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 3 4 0 5 7 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 7 1 2 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 8 0 5 7 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 4 8 1 2 3 5

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 4 9 0 1 3 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 8 0 4 7 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 8 0 2 5 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 8 1 2 5 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,1,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,3,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,4,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,4,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,5,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,5,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,7,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (1,4,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,7,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,3,4,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,4,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,4,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-1),[(0,1,4),(0,4,7)]), ((-1023/1000),[(0,1,4)]), ((1023/1000),[(0,1,7)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms46 : SignedPoly := [((-1),[(0,5,8),(0,1,5)]), ((1023/1000),[(0,5,8)]), ((-1023/1000),[(1,5,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 8) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms48 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (0,1,4) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,2,3) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (1,4,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (1,4,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (2,3,4) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,4,5) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (4,5,7) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (5,7,9) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨7,0,1,5,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨9,1,2,5,7⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 0 4 1 2 5 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 0 9 2 5 7 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 2 4 5 7 8 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 3 4 2 5 7 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 5 7 0 1 4 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (1,4,5,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (5,7,8,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hbox hs,
   clause44_holds S hbox hs,
   clause45_holds S hs,
   clause46_holds S hs,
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
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 20],⟨areaIndex (7,8,9),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 20],⟨areaIndex (0,7,8),false,(280287/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 53, 49],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[11, 51, 21],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 38, 34],⟨areaIndex (4,7,9),false,(465373/1000000)⟩⟩, .regular ⟨.polynomial 5,[5, 38, 35],⟨areaIndex (5,7,9),false,(634869/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[67, 56, 65, 62, 19],⟨areaIndex (0,1,9),true,(20633/200000)⟩⟩, .regular ⟨.polynomial 7,[68, 56, 65, 63, 21],⟨areaIndex (0,2,5),true,(5613/50000)⟩⟩,
   .regular ⟨.polynomial 8,[52, 48, 51, 49, 14],⟨areaIndex (1,5,7),true,(34351/200000)⟩⟩, .regular ⟨.polynomial 9,[70, 41, 1, 54, 21],⟨areaIndex (1,2,5),true,(119/1000)⟩⟩,
   .regular ⟨.polynomial 10,[68, 42, 59, 0, 13],⟨areaIndex (0,2,5),true,(153731/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 28, 52, 30, 5],⟨areaIndex (1,5,8),true,(126821/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(126821/1000000)⟩, ⟨areaIndex (0,2,5),true,(153731/1000000)⟩, ⟨areaIndex (1,2,5),true,(119/1000)⟩,
   ⟨areaIndex (1,5,7),true,(34351/200000)⟩, ⟨areaIndex (0,2,5),true,(5613/50000)⟩, ⟨areaIndex (0,1,9),true,(20633/200000)⟩,
   ⟨areaIndex (5,7,9),false,(634869/1000000)⟩, ⟨areaIndex (4,7,9),false,(465373/1000000)⟩, ⟨areaIndex (0,5,7),false,(508137/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,7,8),false,(280287/1000000)⟩, ⟨areaIndex (7,8,9),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[66, 30, 60, 37, 8],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 13,[64, 52, 60, 55, 10],⟨areaIndex (0,1,8),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 31, 43, 33, 13],⟨areaIndex (2,5,8),true,(12343/100000)⟩⟩, .regular ⟨.polynomial 15,[8, 47, 64, 60, 18],⟨areaIndex (0,2,9),true,(17781/125000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 34, 64, 57, 24],⟨areaIndex (1,7,9),true,(53017/500000)⟩⟩, .regular ⟨.polynomial 17,[1, 35, 65, 49, 25],⟨areaIndex (2,7,9),true,(118423/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[68, 36, 66, 39, 26],⟨areaIndex (4,7,9),true,(3629/15625)⟩⟩, .regular ⟨.polynomial 19,[55, 40, 51, 45, 20],⟨areaIndex (3,5,9),true,(57827/500000)⟩⟩,
   .regular ⟨.polynomial 20,[54, 13, 1, 81, 2, 79, 21],⟨areaIndex (0,1,7),true,(98613/1000000)⟩⟩, .regular ⟨.polynomial 21,[56, 69, 44, 5, 55, 70, 30],⟨areaIndex (2,5,7),true,(29719/200000)⟩⟩,
   .regular ⟨.polynomial 22,[40, 79, 70, 57, 71, 56, 23],⟨areaIndex (0,5,7),true,(7121/25000)⟩⟩, .regular ⟨.polynomial 22,[19, 24, 71, 58, 72, 57, 41],⟨areaIndex (0,2,4),false,(859819/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,4),false,(859819/1000000)⟩, ⟨areaIndex (0,5,7),true,(7121/25000)⟩, ⟨areaIndex (2,5,7),true,(29719/200000)⟩,
   ⟨areaIndex (0,1,7),true,(98613/1000000)⟩, ⟨areaIndex (3,5,9),true,(57827/500000)⟩, ⟨areaIndex (4,7,9),true,(3629/15625)⟩,
   ⟨areaIndex (2,7,9),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(53017/500000)⟩, ⟨areaIndex (0,2,9),true,(17781/125000)⟩,
   ⟨areaIndex (2,5,8),true,(12343/100000)⟩, ⟨areaIndex (0,1,8),true,(51063/500000)⟩, ⟨areaIndex (3,7,9),true,(51063/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[1, 50, 42, 79, 72, 52, 32],⟨areaIndex (3,4,7),true,(64183/500000)⟩⟩, .regular ⟨.polynomial 24,[71, 48, 69, 59, 15, 0, 27],⟨areaIndex (1,4,7),true,(155869/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[44, 77, 74, 48, 75, 46, 22],⟨areaIndex (4,8,9),true,(1951/10000)⟩⟩, .regular ⟨.polynomial 26,[73, 49, 65, 69, 17, 54, 34],⟨areaIndex (2,4,8),true,(25641/250000)⟩⟩,
   .regular ⟨.polynomial 27,[88, 9, 71, 78, 7, 54, 32],⟨areaIndex (0,3,7),true,(65017/500000)⟩⟩, .regular ⟨.polynomial 28,[81, 46, 77, 51, 79, 48, 24],⟨areaIndex (0,5,8),true,(213029/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 46, 79, 61, 14, 49, 30],⟨areaIndex (0,7,8),true,(112159/1000000)⟩⟩, .regular ⟨.polynomial 30,[21, 47, 72, 62, 76, 50, 31],⟨areaIndex (1,7,8),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 31,[18, 83, 74],⟨areaIndex (0,1,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 32,[4, 81, 20],⟨areaIndex (0,3,9),true,(8129/25000)⟩⟩,
   .regular ⟨.polynomial 33,[85, 3, 54],⟨areaIndex (0,4,7),true,(298159/1000000)⟩⟩, .regular ⟨.polynomial 34,[44, 83, 16],⟨areaIndex (0,4,7),false,(554881/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(554881/1000000)⟩, ⟨areaIndex (0,4,7),true,(298159/1000000)⟩, ⟨areaIndex (0,3,9),true,(8129/25000)⟩,
   ⟨areaIndex (0,1,4),true,(144063/500000)⟩, ⟨areaIndex (1,7,8),true,(25661/250000)⟩, ⟨areaIndex (0,7,8),true,(112159/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(213029/1000000)⟩, ⟨areaIndex (0,3,7),true,(65017/500000)⟩, ⟨areaIndex (2,4,8),true,(25641/250000)⟩,
   ⟨areaIndex (4,8,9),true,(1951/10000)⟩, ⟨areaIndex (1,4,7),true,(155869/1000000)⟩, ⟨areaIndex (3,4,7),true,(64183/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[13, 44, 84],⟨areaIndex (5,7,9),false,(502297/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 45, 54],⟨areaIndex (0,8,9),false,(143527/250000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 86, 54],⟨areaIndex (0,8,9),true,(298159/1000000)⟩⟩, .regular ⟨.polynomial 38,[81, 27, 61],⟨areaIndex (1,4,5),true,(312821/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 23, 56],⟨areaIndex (1,8,9),true,(150839/500000)⟩⟩, .regular ⟨.polynomial 40,[78, 75, 16],⟨areaIndex (2,3,4),true,(157183/500000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 27, 64],⟨areaIndex (2,4,5),true,(159497/500000)⟩⟩, .regular ⟨.polynomial 42,[77, 25, 24],⟨areaIndex (2,4,9),true,(443679/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[78, 45, 26],⟨areaIndex (4,7,9),false,(8799/20000)⟩⟩, .regular ⟨.polynomial 43,[1],⟨areaIndex (2,4,5),false,(556321/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[78],⟨areaIndex (4,5,9),false,(153/500)⟩⟩, .support 45 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [14, 11] ⟨areaIndex (0,1,7),true,(32961/250000)⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(32961/250000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(556321/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(8799/20000)⟩, ⟨areaIndex (2,4,9),true,(443679/1000000)⟩, ⟨areaIndex (2,4,5),true,(159497/500000)⟩,
   ⟨areaIndex (2,3,4),true,(157183/500000)⟩, ⟨areaIndex (1,8,9),true,(150839/500000)⟩, ⟨areaIndex (1,4,5),true,(312821/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(298159/1000000)⟩, ⟨areaIndex (0,8,9),false,(143527/250000)⟩, ⟨areaIndex (5,7,9),false,(502297/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 46 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [18, 63] ⟨areaIndex (1,5,8),true,(139273/1000000)⟩, .support 47 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [72, 12] ⟨areaIndex (4,5,9),true,(142009/1000000)⟩,
   .regular ⟨.polynomial 48,[96],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 49,[79],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[63, 76, 22, 105, 113, 98, 1],⟨areaIndex (1,2,8),true,(157673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[63, 40, 101, 24, 114, 99, 98],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, false⟩,[63, 35, 102, 19, 62, 4],⟨areaIndex (5,7,9),false,(473973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[63, 73, 103, 32, 21, 35],⟨areaIndex (3,7,9),true,(23059/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[64, 74, 104, 33, 106, 6],⟨areaIndex (4,7,9),true,(47/200)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[65, 74, 18, 27, 112, 85, 83],⟨areaIndex (3,4,8),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[64, 2, 41, 101, 25, 113, 108],⟨areaIndex (0,4,7),true,(335321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[65, 3, 42, 102, 101, 1, 32],⟨areaIndex (4,7,8),true,(109449/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(109449/1000000)⟩, ⟨areaIndex (0,4,7),true,(335321/1000000)⟩, ⟨areaIndex (3,4,8),true,(112653/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(47/200)⟩, ⟨areaIndex (3,7,9),true,(23059/200000)⟩, ⟨areaIndex (5,7,9),false,(473973/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (1,2,8),true,(157673/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(142009/1000000)⟩, ⟨areaIndex (1,5,8),true,(139273/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[65, 82, 11, 102, 6, 94, 38],⟨areaIndex (2,7,8),true,(50771/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[62, 4, 43, 95, 10, 21, 102],⟨areaIndex (1,5,7),true,(861/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[63, 5, 44, 96, 9, 104, 21],⟨areaIndex (1,7,8),true,(73063/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[64, 6, 45, 97, 20, 95],⟨areaIndex (2,5,7),true,(3927/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[65, 7, 46, 98, 18, 17],⟨areaIndex (4,5,7),false,(5243/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[65, 83, 47, 1, 23, 93, 91],⟨areaIndex (3,4,7),true,(84119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[1, 85, 6, 88, 33, 124, 18],⟨areaIndex (0,1,8),true,(36219/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[2, 86, 7, 89, 8, 44],⟨areaIndex (0,7,8),true,(5947/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[3, 87, 8, 90, 21, 23],⟨areaIndex (4,8,9),false,(6149/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[4, 88, 9, 91, 12, 87],⟨areaIndex (7,8,9),true,(124907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[15, 0, 87, 89, 8, 111],⟨areaIndex (1,5,8),true,(50937/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[16, 1, 88, 90, 7, 103],⟨areaIndex (2,5,8),true,(166993/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(166993/1000000)⟩, ⟨areaIndex (1,5,8),true,(50937/250000)⟩, ⟨areaIndex (7,8,9),true,(124907/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(6149/20000)⟩, ⟨areaIndex (0,7,8),true,(5947/40000)⟩, ⟨areaIndex (0,1,8),true,(36219/250000)⟩,
   ⟨areaIndex (3,4,7),true,(84119/500000)⟩, ⟨areaIndex (4,5,7),false,(5243/12500)⟩, ⟨areaIndex (2,5,7),true,(3927/25000)⟩,
   ⟨areaIndex (1,7,8),true,(73063/500000)⟩, ⟨areaIndex (1,5,7),true,(861/2500)⟩, ⟨areaIndex (2,7,8),true,(50771/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 0,[12, 2],⟨areaIndex (0,4,9),true,(370603/500000)⟩⟩, .regular ⟨.polynomial 1,[5, 92],⟨areaIndex (0,5,9),true,(29941/40000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 93],⟨areaIndex (1,5,9),true,(93247/125000)⟩⟩, .regular ⟨.polynomial 51,[14, 94],⟨areaIndex (2,5,9),true,(43837/62500)⟩⟩,
   .regular ⟨.polynomial 52,[9, 127, 118],⟨areaIndex (0,1,4),true,(82719/250000)⟩⟩, .regular ⟨.polynomial 53,[23, 120, 114],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 54,[120, 7, 100],⟨areaIndex (1,4,5),true,(97437/250000)⟩⟩, .regular ⟨.polynomial 55,[53, 62, 22],⟨areaIndex (1,4,9),true,(496903/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[117, 114, 14],⟨areaIndex (2,3,4),true,(177119/500000)⟩⟩, .regular ⟨.polynomial 57,[53, 9, 103],⟨areaIndex (2,4,5),true,(362557/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[104, 22, 101],⟨areaIndex (4,5,7),true,(295449/1000000)⟩⟩, .regular ⟨.polynomial 59,[102, 100, 13],⟨areaIndex (5,7,9),true,(310907/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(310907/1000000)⟩, ⟨areaIndex (4,5,7),true,(295449/1000000)⟩, ⟨areaIndex (2,4,5),true,(362557/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(177119/500000)⟩, ⟨areaIndex (1,4,9),true,(496903/1000000)⟩, ⟨areaIndex (1,4,5),true,(97437/250000)⟩,
   ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,1,4),true,(82719/250000)⟩, ⟨areaIndex (2,5,9),true,(43837/62500)⟩,
   ⟨areaIndex (1,5,9),true,(93247/125000)⟩, ⟨areaIndex (0,5,9),true,(29941/40000)⟩, ⟨areaIndex (0,4,9),true,(370603/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 6,[145, 11, 7, 68, 60],⟨areaIndex (0,1,9),true,(13491/100000)⟩⟩, .regular ⟨.polynomial 60,[3, 67, 119, 9, 86],⟨areaIndex (2,5,7),true,(20757/125000)⟩⟩,
   .regular ⟨.polynomial 61,[137, 6, 13, 128, 17],⟨areaIndex (0,1,4),true,(374513/1000000)⟩⟩, .regular ⟨.polynomial 62,[13, 8, 102, 40, 90],⟨areaIndex (0,4,5),true,(5987/31250)⟩⟩,
   .regular ⟨.polynomial 11,[26, 105, 13, 107, 33],⟨areaIndex (1,5,8),true,(106973/500000)⟩⟩, .regular ⟨.polynomial 63,[3, 106, 13, 108, 34],⟨areaIndex (2,5,8),true,(34041/200000)⟩⟩,
   .regular ⟨.polynomial 64,[42, 6, 138, 28, 86],⟨areaIndex (1,7,9),true,(71851/500000)⟩⟩, .regular ⟨.polynomial 65,[142, 110, 61, 31, 89],⟨areaIndex (4,5,8),true,(114043/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 16, 18, 137, 95],⟨areaIndex (0,2,9),true,(21451/125000)⟩⟩, .regular ⟨.polynomial 66,[138, 9, 2, 17, 96],⟨areaIndex (2,7,9),true,(135527/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[43, 21, 18, 7, 139, 6, 97],⟨areaIndex (0,2,4),true,(101833/200000)⟩⟩, .regular ⟨.polynomial 68,[114, 2, 34, 21, 5, 143, 57],⟨areaIndex (2,5,7),true,(187761/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(187761/1000000)⟩, ⟨areaIndex (0,2,4),true,(101833/200000)⟩, ⟨areaIndex (2,7,9),true,(135527/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(21451/125000)⟩, ⟨areaIndex (4,5,8),true,(114043/1000000)⟩, ⟨areaIndex (1,7,9),true,(71851/500000)⟩,
   ⟨areaIndex (2,5,8),true,(34041/200000)⟩, ⟨areaIndex (1,5,8),true,(106973/500000)⟩, ⟨areaIndex (0,4,5),true,(5987/31250)⟩,
   ⟨areaIndex (0,1,4),true,(374513/1000000)⟩, ⟨areaIndex (2,5,7),true,(20757/125000)⟩, ⟨areaIndex (0,1,9),true,(13491/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[12, 1, 144, 14, 22, 130, 97],⟨areaIndex (0,5,7),true,(80333/200000)⟩⟩, .regular ⟨.polynomial 22,[13, 2, 145, 15, 23, 131, 93],⟨areaIndex (2,4,9),true,(514887/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[117, 0, 115, 132, 14, 70, 52],⟨areaIndex (7,8,9),true,(158939/1000000)⟩⟩, .regular ⟨.polynomial 70,[3, 125, 15, 18, 5, 127, 99],⟨areaIndex (3,4,7),true,(34159/200000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 17, 144, 134, 49, 0, 48],⟨areaIndex (1,4,7),true,(212721/1000000)⟩⟩, .regular ⟨.polynomial 71,[14, 120, 143, 4, 152, 39, 36],⟨areaIndex (0,1,8),true,(248459/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 153, 144],⟨areaIndex (0,1,4),true,(434459/1000000)⟩⟩, .regular ⟨.polynomial 38,[145, 14, 11],⟨areaIndex (1,4,5),true,(420989/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[0, 107, 57],⟨areaIndex (1,4,9),false,(842057/1000000)⟩⟩, .regular ⟨.polynomial 73,[124, 122, 6],⟨areaIndex (5,7,9),true,(344939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,4, false⟩,[114, 0, 154, 9, 3, 2, 1],⟨areaIndex (1,4,7),false,(208311/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(208311/1000000)⟩, ⟨areaIndex (5,7,9),true,(344939/1000000)⟩, ⟨areaIndex (1,4,9),false,(842057/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(420989/1000000)⟩, ⟨areaIndex (0,1,4),true,(434459/1000000)⟩, ⟨areaIndex (0,1,8),true,(248459/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(212721/1000000)⟩, ⟨areaIndex (3,4,7),true,(34159/200000)⟩, ⟨areaIndex (7,8,9),true,(158939/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(514887/1000000)⟩, ⟨areaIndex (0,5,7),true,(80333/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  exact false_of_endpoints (l := 6) (u := 0)
    (index := areaIndex (1,4,7)) (low := (212721/1000000))
    (high := (208311/1000000)) hb9
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmpppStage0
