module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(201211/500000)), ((440777/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((279911/1000000),(169179/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((85787/200000),(881851/1000000)), ((151981/1000000),(65173/100000)), ((21133/200000),(138447/200000)), ((434661/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(148599/250000))]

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
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(81855138367/125000000000)⟩, ⟨areaIndex (2,3,5),false,(959007739/1000000000)⟩, ⟨areaIndex (2,3,4),false,(352564231/500000000)⟩,
   ⟨areaIndex (1,4,9),false,(109177868449/125000000000)⟩, ⟨areaIndex (1,4,5),false,(169179/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(372022415811/500000000000)⟩, ⟨areaIndex (0,2,9),false,(166298967173/250000000000)⟩, ⟨areaIndex (0,2,4),false,(438650024217/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(722166033/1000000000)⟩, ⟨areaIndex (0,1,3),false,(198962623/250000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279911/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(162396307/500000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (81855138367/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (352564231/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (109177868449/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (169179/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (372022415811/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (166298967173/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (438650024217/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (722166033/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (198962623/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (279911/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (162396307/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 0 5 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 7 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 3 7 0 1 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 4 7 1 2 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 8 1 2 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,7,8,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,4,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[(0,1,4),(0,3,4)]), ((-1156/625),[(0,1,4)]), ((1156/625),[(0,1,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,1,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,5,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (0,8,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,2,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,4,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,4,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,3,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,4,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,4,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (3,5,7) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (4,5,7) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 0 8 1 2 3 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 7 0 1 4 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,2,4,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,2,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 4 0 5 7 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 5 7 0 1 4 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,3,7,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 51, 17],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 0,[8, 52, 47],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 35, 30],⟨areaIndex (3,5,7),false,(48313/62500)⟩⟩, .regular ⟨.polynomial 2,[63, 53, 61, 58, 14],⟨areaIndex (0,1,9),true,(12893/125000)⟩⟩,
   .regular ⟨.polynomial 3,[64, 47, 61, 49, 17],⟨areaIndex (1,2,5),true,(1616/15625)⟩⟩, .regular ⟨.polynomial 4,[39, 36, 38, 37, 7],⟨areaIndex (2,5,7),true,(128449/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[57, 45, 56, 46, 18],⟨areaIndex (4,8,9),true,(62651/500000)⟩⟩, .regular ⟨.polynomial 6,[41, 23, 1, 28, 4],⟨areaIndex (2,5,8),true,(24737/250000)⟩⟩,
   .regular ⟨.polynomial 7,[59, 44, 54, 48, 6],⟨areaIndex (0,1,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 8,[5, 38, 59, 53, 12],⟨areaIndex (0,2,9),true,(106843/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[60, 24, 57, 3, 9],⟨areaIndex (4,7,9),true,(109769/1000000)⟩⟩, .regular ⟨.polynomial 10,[26, 70, 58, 54, 59, 53, 16],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(139553/1000000)⟩, ⟨areaIndex (4,7,9),true,(109769/1000000)⟩, ⟨areaIndex (0,2,9),true,(106843/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(51063/500000)⟩, ⟨areaIndex (2,5,8),true,(24737/250000)⟩, ⟨areaIndex (4,8,9),true,(62651/500000)⟩,
   ⟨areaIndex (2,5,7),true,(128449/1000000)⟩, ⟨areaIndex (1,2,5),true,(1616/15625)⟩, ⟨areaIndex (0,1,9),true,(12893/125000)⟩,
   ⟨areaIndex (3,5,7),false,(48313/62500)⟩, ⟨areaIndex (4,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[26, 68, 58, 43, 59, 42, 12],⟨areaIndex (0,7,8),true,(98957/1000000)⟩⟩, .regular ⟨.polynomial 12,[71, 33, 63, 55, 9, 38, 16],⟨areaIndex (0,3,7),true,(22917/200000)⟩⟩,
   .regular ⟨.polynomial 13,[59, 33, 57, 45, 9, 39, 15],⟨areaIndex (1,4,7),true,(14997/100000)⟩⟩, .regular ⟨.polynomial 14,[60, 33, 49, 55, 10, 39, 21],⟨areaIndex (2,4,8),true,(101101/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 67, 56],⟨areaIndex (0,1,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 16,[5, 64, 32],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 65, 32],⟨areaIndex (0,8,9),true,(284957/1000000)⟩⟩, .regular ⟨.polynomial 18,[4, 56, 8],⟨areaIndex (1,4,9),true,(352739/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 12, 38],⟨areaIndex (2,4,5),true,(293049/1000000)⟩⟩, .regular ⟨.polynomial 20,[52, 48, 10],⟨areaIndex (2,4,9),true,(295769/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,5),false,(704231/1000000)⟩⟩, .regular ⟨.polynomial 22,[68],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(704231/1000000)⟩, ⟨areaIndex (2,4,9),true,(295769/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(293049/1000000)⟩, ⟨areaIndex (1,4,9),true,(352739/1000000)⟩, ⟨areaIndex (0,8,9),true,(284957/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(325553/1000000)⟩, ⟨areaIndex (0,1,4),true,(144063/500000)⟩, ⟨areaIndex (2,4,8),true,(101101/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(14997/100000)⟩, ⟨areaIndex (0,3,7),true,(22917/200000)⟩, ⟨areaIndex (0,7,8),true,(98957/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 23,[59],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[38, 66, 77, 17, 22, 33],⟨areaIndex (0,8,9),false,(80021/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[39, 67, 78, 18, 77, 7],⟨areaIndex (4,8,9),true,(67399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[36, 48, 75, 14, 88, 73, 72],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[36, 1, 10, 80, 12, 25],⟨areaIndex (0,1,8),true,(104183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[37, 2, 11, 81, 40, 30],⟨areaIndex (2,8,9),false,(147889/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[4, 45, 78, 18, 85, 55, 54],⟨areaIndex (3,4,7),true,(120021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[5, 46, 79, 19, 82, 4],⟨areaIndex (4,7,9),true,(120403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[38, 53, 70, 75, 90, 86, 15],⟨areaIndex (0,5,7),true,(18537/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[39, 54, 71, 76, 4, 86, 15],⟨areaIndex (0,7,8),true,(119837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[40, 55, 72, 77, 75, 59, 7],⟨areaIndex (4,7,8),true,(49261/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(49261/500000)⟩, ⟨areaIndex (0,7,8),true,(119837/1000000)⟩, ⟨areaIndex (0,5,7),true,(18537/125000)⟩,
   ⟨areaIndex (4,7,9),true,(120403/1000000)⟩, ⟨areaIndex (3,4,7),true,(120021/1000000)⟩, ⟨areaIndex (2,8,9),false,(147889/250000)⟩,
   ⟨areaIndex (0,1,8),true,(104183/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (4,8,9),true,(67399/500000)⟩,
   ⟨areaIndex (0,8,9),false,(80021/125000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[40, 54, 74, 76, 7, 67, 30],⟨areaIndex (2,7,8),true,(99313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[41, 55, 75, 77, 79, 5, 59],⟨areaIndex (3,7,8),true,(5821/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[40, 6, 69, 71, 98, 97, 21],⟨areaIndex (0,1,7),true,(4033/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[41, 7, 70, 72, 15, 82, 80],⟨areaIndex (1,5,7),true,(40267/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[42, 8, 71, 73, 74, 19],⟨areaIndex (2,5,7),true,(65091/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[43, 9, 72, 74, 16, 67],⟨areaIndex (3,5,7),false,(131097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[44, 10, 73, 75, 19, 16],⟨areaIndex (4,5,7),false,(558827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[12, 57, 70, 6, 78, 67, 66],⟨areaIndex (3,4,7),true,(122241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 60, 6, 65, 87, 4],⟨areaIndex (1,5,8),true,(32923/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 61, 7, 66, 79, 4],⟨areaIndex (2,5,8),true,(58467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 62, 10, 64, 29, 103, 7],⟨areaIndex (0,1,8),true,(131473/1000000)⟩⟩, .support 24 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [30, 56] ⟨areaIndex (0,1,3),true,(8611/50000)⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(8611/50000)⟩, ⟨areaIndex (0,1,8),true,(131473/1000000)⟩, ⟨areaIndex (2,5,8),true,(58467/500000)⟩,
   ⟨areaIndex (1,5,8),true,(32923/250000)⟩, ⟨areaIndex (3,4,7),true,(122241/1000000)⟩, ⟨areaIndex (4,5,7),false,(558827/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(131097/200000)⟩, ⟨areaIndex (2,5,7),true,(65091/500000)⟩, ⟨areaIndex (1,5,7),true,(40267/125000)⟩,
   ⟨areaIndex (0,1,7),true,(4033/31250)⟩, ⟨areaIndex (3,7,8),true,(5821/50000)⟩, ⟨areaIndex (2,7,8),true,(99313/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[12, 62],⟨areaIndex (0,4,9),true,(174593/250000)⟩⟩, .regular ⟨.polynomial 26,[12, 65],⟨areaIndex (2,3,5),true,(699163/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 101, 90],⟨areaIndex (0,1,4),true,(317473/1000000)⟩⟩, .regular ⟨.polynomial 28,[17, 98, 66],⟨areaIndex (0,5,9),true,(41787/125000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 99, 66],⟨areaIndex (0,8,9),true,(305837/1000000)⟩⟩, .regular ⟨.polynomial 30,[24, 95, 86],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 31,[94, 9, 72],⟨areaIndex (1,4,5),true,(79423/250000)⟩⟩, .regular ⟨.polynomial 32,[40, 92, 22],⟨areaIndex (1,4,9),true,(363373/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[89, 87, 12],⟨areaIndex (2,3,4),true,(308241/1000000)⟩⟩, .regular ⟨.polynomial 34,[41, 11, 75],⟨areaIndex (2,4,5),true,(62207/200000)⟩⟩,
   .regular ⟨.polynomial 35,[89, 85, 25],⟨areaIndex (2,4,9),true,(306403/1000000)⟩⟩, .regular ⟨.polynomial 36,[80, 21, 75],⟨areaIndex (3,5,7),true,(15121/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(15121/50000)⟩, ⟨areaIndex (2,4,9),true,(306403/1000000)⟩, ⟨areaIndex (2,4,5),true,(62207/200000)⟩,
   ⟨areaIndex (2,3,4),true,(308241/1000000)⟩, ⟨areaIndex (1,4,9),true,(363373/1000000)⟩, ⟨areaIndex (1,4,5),true,(79423/250000)⟩,
   ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(305837/1000000)⟩, ⟨areaIndex (0,5,9),true,(41787/125000)⟩,
   ⟨areaIndex (0,1,4),true,(317473/1000000)⟩, ⟨areaIndex (2,3,5),true,(699163/1000000)⟩, ⟨areaIndex (0,4,9),true,(174593/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[78, 24, 76],⟨areaIndex (4,5,7),true,(142261/500000)⟩⟩, .regular ⟨.polynomial 2,[121, 12, 10, 51, 72],⟨areaIndex (0,1,9),true,(14087/125000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 93, 95, 4, 64],⟨areaIndex (2,5,7),true,(26647/200000)⟩⟩, .regular ⟨.polynomial 5,[114, 7, 14, 103, 75],⟨areaIndex (4,8,9),true,(13673/100000)⟩⟩,
   .regular ⟨.polynomial 38,[121, 14, 117, 40, 70],⟨areaIndex (0,2,5),true,(144281/1000000)⟩⟩, .regular ⟨.polynomial 6,[15, 81, 2, 86, 23],⟨areaIndex (2,5,8),true,(1181/10000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 7, 17, 110, 69],⟨areaIndex (0,2,9),true,(22779/200000)⟩⟩, .regular ⟨.polynomial 9,[18, 81, 114, 3, 40],⟨areaIndex (4,7,9),true,(60659/500000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 117, 18, 21, 44, 120, 74],⟨areaIndex (0,2,8),true,(73653/500000)⟩⟩, .regular ⟨.polynomial 40,[18, 96, 20, 40, 7, 100, 72],⟨areaIndex (0,2,7),true,(27547/200000)⟩⟩,
   .regular ⟨.polynomial 12,[19, 90, 21, 112, 8, 26, 73],⟨areaIndex (0,3,7),true,(123937/1000000)⟩⟩, .regular ⟨.polynomial 13,[17, 10, 114, 102, 47, 27, 46],⟨areaIndex (1,4,7),true,(194159/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(194159/1000000)⟩, ⟨areaIndex (0,3,7),true,(123937/1000000)⟩, ⟨areaIndex (0,2,7),true,(27547/200000)⟩,
   ⟨areaIndex (0,2,8),true,(73653/500000)⟩, ⟨areaIndex (4,7,9),true,(60659/500000)⟩, ⟨areaIndex (0,2,9),true,(22779/200000)⟩,
   ⟨areaIndex (2,5,8),true,(1181/10000)⟩, ⟨areaIndex (0,2,5),true,(144281/1000000)⟩, ⟨areaIndex (4,8,9),true,(13673/100000)⟩,
   ⟨areaIndex (2,5,7),true,(26647/200000)⟩, ⟨areaIndex (0,1,9),true,(14087/125000)⟩, ⟨areaIndex (4,5,7),true,(142261/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[18, 90, 22, 112, 48, 96, 78],⟨areaIndex (2,4,8),true,(6007/50000)⟩⟩, .regular ⟨.polynomial 41,[4, 124, 0],⟨areaIndex (0,2,4),true,(180223/500000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 111, 6],⟨areaIndex (1,4,9),true,(408477/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 9, 93],⟨areaIndex (2,4,5),true,(8281/25000)⟩⟩,
   .regular ⟨.polynomial 22,[22],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 23,[27],⟨areaIndex (3,4,5),false,(300837/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[21],⟨areaIndex (2,4,5),false,(691759/1000000)⟩⟩, .regular ⟨.polynomial 42,[3],⟨areaIndex (2,3,4),false,(16719/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[92, 120, 131, 33, 18, 87],⟨areaIndex (0,8,9),false,(319469/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[93, 121, 132, 34, 11, 52, 112],⟨areaIndex (2,7,8),true,(10159/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[94, 122, 133, 35, 33, 7],⟨areaIndex (4,8,9),true,(142539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[91, 103, 130, 12, 143, 29, 127],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(29393/250000)⟩, ⟨areaIndex (4,8,9),true,(142539/1000000)⟩, ⟨areaIndex (2,7,8),true,(10159/100000)⟩,
   ⟨areaIndex (0,8,9),false,(319469/500000)⟩, ⟨areaIndex (2,3,4),false,(16719/25000)⟩, ⟨areaIndex (2,4,5),false,(691759/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(300837/1000000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩, ⟨areaIndex (2,4,5),true,(8281/25000)⟩,
   ⟨areaIndex (1,4,9),true,(408477/1000000)⟩, ⟨areaIndex (0,2,4),true,(180223/500000)⟩, ⟨areaIndex (2,4,8),true,(6007/50000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[91, 1, 31, 135, 94, 84],⟨areaIndex (2,8,9),false,(59131/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 99, 132, 50, 36, 2],⟨areaIndex (4,7,9),true,(122397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[91, 106, 123, 128, 143, 139, 34],⟨areaIndex (0,5,7),true,(149451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[92, 107, 124, 129, 40, 139, 34],⟨areaIndex (0,7,8),true,(126201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[93, 108, 125, 130, 128, 112, 5],⟨areaIndex (4,7,8),true,(12443/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[93, 107, 44, 129, 131, 45, 29],⟨areaIndex (3,7,8),true,(1884/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[10, 46, 121, 123, 150, 42, 39],⟨areaIndex (0,1,7),true,(2113/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 47, 122, 124, 14, 134, 36],⟨areaIndex (1,5,7),true,(172863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[12, 48, 123, 125, 42, 16],⟨areaIndex (2,5,7),true,(143291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 49, 124, 126, 68, 119],⟨areaIndex (3,5,7),false,(641807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 50, 125, 127, 15, 16],⟨areaIndex (4,5,7),false,(270599/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 109, 122, 13, 38, 119, 118],⟨areaIndex (3,4,7),true,(31713/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(31713/250000)⟩, ⟨areaIndex (4,5,7),false,(270599/500000)⟩, ⟨areaIndex (3,5,7),false,(641807/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(143291/1000000)⟩, ⟨areaIndex (1,5,7),true,(172863/500000)⟩, ⟨areaIndex (0,1,7),true,(2113/15625)⟩,
   ⟨areaIndex (3,7,8),true,(1884/15625)⟩, ⟨areaIndex (4,7,8),true,(12443/125000)⟩, ⟨areaIndex (0,7,8),true,(126201/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(149451/1000000)⟩, ⟨areaIndex (4,7,9),true,(122397/1000000)⟩, ⟨areaIndex (2,8,9),false,(59131/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 112, 6, 117, 139, 4],⟨areaIndex (1,5,8),true,(137917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 113, 7, 118, 47, 4],⟨areaIndex (2,5,8),true,(61037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 114, 9, 116, 47, 155, 7],⟨areaIndex (0,1,8),true,(13883/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 115, 10, 117, 25, 34, 29],⟨areaIndex (0,2,8),true,(177209/1000000)⟩⟩,
   .support 24 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [49, 109] ⟨areaIndex (0,1,3),true,(94881/500000)⟩, .regular ⟨.polynomial 25,[12, 115],⟨areaIndex (0,4,9),true,(349697/500000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 118],⟨areaIndex (2,3,5),true,(2192/3125)⟩⟩, .regular ⟨.polynomial 27,[4, 154, 143],⟨areaIndex (0,1,4),true,(32483/100000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 155, 31],⟨areaIndex (0,2,4),true,(390349/1000000)⟩⟩, .regular ⟨.polynomial 28,[18, 152, 120],⟨areaIndex (0,5,9),true,(335451/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 153, 120],⟨areaIndex (0,8,9),true,(312201/1000000)⟩⟩, .regular ⟨.polynomial 30,[23, 149, 140],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(75893/250000)⟩, ⟨areaIndex (0,8,9),true,(312201/1000000)⟩, ⟨areaIndex (0,5,9),true,(335451/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(390349/1000000)⟩, ⟨areaIndex (0,1,4),true,(32483/100000)⟩, ⟨areaIndex (2,3,5),true,(2192/3125)⟩,
   ⟨areaIndex (0,4,9),true,(349697/500000)⟩, ⟨areaIndex (0,1,3),true,(94881/500000)⟩, ⟨areaIndex (0,2,8),true,(177209/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(13883/100000)⟩, ⟨areaIndex (2,5,8),true,(61037/500000)⟩, ⟨areaIndex (1,5,8),true,(137917/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[148, 11, 126],⟨areaIndex (1,4,5),true,(323917/1000000)⟩⟩, .regular ⟨.polynomial 32,[37, 146, 23],⟨areaIndex (1,4,9),true,(102389/250000)⟩⟩,
   .regular ⟨.polynomial 33,[143, 141, 14],⟨areaIndex (2,3,4),true,(78213/250000)⟩⟩, .regular ⟨.polynomial 34,[38, 13, 129],⟨areaIndex (2,4,5),true,(167607/500000)⟩⟩,
   .regular ⟨.polynomial 35,[143, 139, 26],⟨areaIndex (2,4,9),true,(308397/1000000)⟩⟩, .regular ⟨.polynomial 36,[134, 23, 129],⟨areaIndex (3,5,7),true,(19161/62500)⟩⟩,
   .regular ⟨.polynomial 37,[132, 25, 130],⟨areaIndex (4,5,7),true,(35693/125000)⟩⟩, .regular ⟨.polynomial 2,[175, 13, 11, 48, 126],⟨areaIndex (0,1,9),true,(116311/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 147, 149, 4, 36],⟨areaIndex (2,5,7),true,(901/6250)⟩⟩, .regular ⟨.polynomial 5,[168, 7, 15, 157, 129],⟨areaIndex (4,8,9),true,(142809/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[175, 15, 171, 41, 124],⟨areaIndex (0,2,5),true,(150687/1000000)⟩⟩, .regular ⟨.polynomial 6,[16, 135, 2, 140, 25],⟨areaIndex (2,5,8),true,(12253/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(12253/100000)⟩, ⟨areaIndex (0,2,5),true,(150687/1000000)⟩, ⟨areaIndex (4,8,9),true,(142809/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(901/6250)⟩, ⟨areaIndex (0,1,9),true,(116311/1000000)⟩, ⟨areaIndex (4,5,7),true,(35693/125000)⟩,
   ⟨areaIndex (3,5,7),true,(19161/62500)⟩, ⟨areaIndex (2,4,9),true,(308397/1000000)⟩, ⟨areaIndex (2,4,5),true,(167607/500000)⟩,
   ⟨areaIndex (2,3,4),true,(78213/250000)⟩, ⟨areaIndex (1,4,9),true,(102389/250000)⟩, ⟨areaIndex (1,4,5),true,(323917/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 8,[4, 7, 18, 164, 123],⟨areaIndex (0,2,9),true,(57769/500000)⟩⟩, .regular ⟨.polynomial 9,[19, 135, 168, 3, 40],⟨areaIndex (4,7,9),true,(61293/500000)⟩⟩,
   .regular ⟨.polynomial 44,[137, 17, 169, 10, 16, 153, 122],⟨areaIndex (0,5,7),true,(37671/250000)⟩⟩, .regular ⟨.polynomial 40,[19, 150, 21, 39, 7, 154, 126],⟨areaIndex (0,2,7),true,(141117/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[20, 144, 22, 166, 8, 28, 127],⟨areaIndex (0,3,7),true,(125949/1000000)⟩⟩, .regular ⟨.polynomial 13,[17, 10, 168, 156, 48, 29, 100],⟨areaIndex (1,4,7),true,(3122/15625)⟩⟩,
   .regular ⟨.polynomial 14,[18, 144, 23, 166, 49, 150, 132],⟨areaIndex (2,4,8),true,(61331/500000)⟩⟩, .regular ⟨.polynomial 45,[23, 143, 167, 4, 178, 35, 32],⟨areaIndex (0,1,8),true,(70561/500000)⟩⟩,
   .regular ⟨.polynomial 15,[0, 179, 168],⟨areaIndex (0,1,4),true,(163561/500000)⟩⟩, .regular ⟨.polynomial 41,[29, 180, 2],⟨areaIndex (0,2,4),true,(392871/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 177, 145],⟨areaIndex (0,5,9),true,(84171/250000)⟩⟩, .regular ⟨.polynomial 18,[5, 168, 9],⟨areaIndex (1,4,9),true,(207697/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(207697/500000)⟩, ⟨areaIndex (0,5,9),true,(84171/250000)⟩, ⟨areaIndex (0,2,4),true,(392871/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(163561/500000)⟩, ⟨areaIndex (0,1,8),true,(70561/500000)⟩, ⟨areaIndex (2,4,8),true,(61331/500000)⟩,
   ⟨areaIndex (1,4,7),true,(3122/15625)⟩, ⟨areaIndex (0,3,7),true,(125949/1000000)⟩, ⟨areaIndex (0,2,7),true,(141117/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(37671/250000)⟩, ⟨areaIndex (4,7,9),true,(61293/500000)⟩, ⟨areaIndex (0,2,9),true,(57769/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 19,[5, 12, 150],⟨areaIndex (2,4,5),true,(21137/62500)⟩⟩, .regular ⟨.polynomial 22,[25],⟨areaIndex (1,2,5),true,(75893/250000)⟩⟩,
   .regular ⟨.polynomial 23,[31],⟨areaIndex (3,4,5),false,(933/3125)⟩⟩, .regular ⟨.polynomial 42,[24],⟨areaIndex (2,4,5),false,(171787/250000)⟩⟩,
   .regular ⟨.polynomial 42,[3],⟨areaIndex (2,3,4),false,(41363/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[149, 177, 188, 9, 21, 144],⟨areaIndex (0,8,9),false,(79809/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[150, 178, 189, 10, 14, 54, 169],⟨areaIndex (2,7,8),true,(2559/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[151, 179, 190, 11, 37, 7],⟨areaIndex (4,8,9),true,(143561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[148, 160, 187, 15, 200, 32, 184],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[148, 1, 34, 192, 151, 141],⟨areaIndex (2,8,9),false,(118247/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 156, 189, 54, 40, 2],⟨areaIndex (4,7,9),true,(24557/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[148, 163, 180, 185, 15, 195, 36],⟨areaIndex (0,7,8),true,(32079/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(32079/250000)⟩, ⟨areaIndex (4,7,9),true,(24557/200000)⟩, ⟨areaIndex (2,8,9),false,(118247/200000)⟩,
   ⟨areaIndex (1,2,7),true,(117879/1000000)⟩, ⟨areaIndex (4,8,9),true,(143561/1000000)⟩, ⟨areaIndex (2,7,8),true,(2559/25000)⟩,
   ⟨areaIndex (0,8,9),false,(79809/125000)⟩, ⟨areaIndex (2,3,4),false,(41363/62500)⟩, ⟨areaIndex (2,4,5),false,(171787/250000)⟩,
   ⟨areaIndex (3,4,5),false,(933/3125)⟩, ⟨areaIndex (1,2,5),true,(75893/250000)⟩, ⟨areaIndex (2,4,5),true,(21137/62500)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[149, 164, 181, 186, 184, 168, 4],⟨areaIndex (4,7,8),true,(99679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[149, 163, 48, 185, 187, 49, 31],⟨areaIndex (3,7,8),true,(61/500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 50, 177, 179, 206, 45, 17],⟨areaIndex (0,1,7),true,(139497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 51, 178, 180, 13, 190, 38],⟨areaIndex (1,5,7),true,(348937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 52, 179, 181, 45, 15],⟨areaIndex (2,5,7),true,(146093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 53, 180, 182, 124, 175],⟨areaIndex (3,5,7),false,(639021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 54, 181, 183, 14, 15],⟨areaIndex (4,5,7),false,(267991/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 165, 178, 12, 40, 175, 174],⟨areaIndex (3,4,7),true,(63791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 168, 6, 173, 195, 4],⟨areaIndex (1,5,8),true,(27797/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 169, 7, 174, 50, 4],⟨areaIndex (2,5,8),true,(24669/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 170, 9, 172, 25, 211, 7],⟨areaIndex (0,1,8),true,(141691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 171, 10, 173, 25, 36, 31],⟨areaIndex (0,2,8),true,(186579/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(186579/1000000)⟩, ⟨areaIndex (0,1,8),true,(141691/1000000)⟩, ⟨areaIndex (2,5,8),true,(24669/200000)⟩,
   ⟨areaIndex (1,5,8),true,(27797/200000)⟩, ⟨areaIndex (3,4,7),true,(63791/500000)⟩, ⟨areaIndex (4,5,7),false,(267991/500000)⟩,
   ⟨areaIndex (3,5,7),false,(639021/1000000)⟩, ⟨areaIndex (2,5,7),true,(146093/1000000)⟩, ⟨areaIndex (1,5,7),true,(348937/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(139497/1000000)⟩, ⟨areaIndex (3,7,8),true,(61/500)⟩, ⟨areaIndex (4,7,8),true,(99679/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[11, 170],⟨areaIndex (0,4,9),true,(699529/1000000)⟩⟩, .regular ⟨.polynomial 26,[18, 173],⟨areaIndex (2,3,5),true,(70221/100000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 209, 198],⟨areaIndex (0,1,4),true,(327691/1000000)⟩⟩, .regular ⟨.polynomial 43,[3, 210, 32],⟨areaIndex (0,2,4),true,(402241/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 207, 174],⟨areaIndex (0,8,9),true,(78579/250000)⟩⟩, .regular ⟨.polynomial 30,[20, 203, 194],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[202, 9, 180],⟨areaIndex (1,4,5),true,(64997/200000)⟩⟩, .regular ⟨.polynomial 32,[37, 200, 20],⟨areaIndex (1,4,9),true,(415593/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[197, 195, 12],⟨areaIndex (2,3,4),true,(156791/500000)⟩⟩, .regular ⟨.polynomial 34,[38, 11, 183],⟨areaIndex (2,4,5),true,(339007/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[197, 193, 23],⟨areaIndex (2,4,9),true,(61757/200000)⟩⟩, .regular ⟨.polynomial 36,[188, 21, 183],⟨areaIndex (3,5,7),true,(77/250)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(77/250)⟩, ⟨areaIndex (2,4,9),true,(61757/200000)⟩, ⟨areaIndex (2,4,5),true,(339007/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(156791/500000)⟩, ⟨areaIndex (1,4,9),true,(415593/1000000)⟩, ⟨areaIndex (1,4,5),true,(64997/200000)⟩,
   ⟨areaIndex (1,2,3),true,(303879/1000000)⟩, ⟨areaIndex (0,8,9),true,(78579/250000)⟩, ⟨areaIndex (0,2,4),true,(402241/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(327691/1000000)⟩, ⟨areaIndex (2,3,5),true,(70221/100000)⟩, ⟨areaIndex (0,4,9),true,(699529/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 37,[186, 23, 184],⟨areaIndex (4,5,7),true,(285679/1000000)⟩⟩, .regular ⟨.polynomial 2,[229, 12, 10, 48, 180],⟨areaIndex (0,1,9),true,(117311/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 201, 203, 4, 33],⟨areaIndex (2,5,7),true,(36579/250000)⟩⟩, .regular ⟨.polynomial 5,[222, 7, 14, 211, 183],⟨areaIndex (4,8,9),true,(35901/250000)⟩⟩,
   .regular ⟨.polynomial 38,[229, 14, 225, 38, 178],⟨areaIndex (0,2,5),true,(151491/1000000)⟩⟩, .regular ⟨.polynomial 6,[15, 189, 2, 194, 23],⟨areaIndex (2,5,8),true,(12349/100000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 7, 17, 218, 177],⟨areaIndex (0,2,9),true,(115957/1000000)⟩⟩, .regular ⟨.polynomial 9,[18, 189, 222, 3, 37],⟨areaIndex (4,7,9),true,(12281/100000)⟩⟩,
   .regular ⟨.polynomial 44,[191, 16, 223, 10, 45, 207, 176],⟨areaIndex (0,5,7),true,(153087/1000000)⟩⟩, .regular ⟨.polynomial 40,[18, 204, 20, 36, 7, 208, 180],⟨areaIndex (0,2,7),true,(4431/31250)⟩⟩,
   .regular ⟨.polynomial 12,[19, 198, 21, 220, 8, 26, 181],⟨areaIndex (0,3,7),true,(126511/1000000)⟩⟩, .regular ⟨.polynomial 13,[17, 10, 222, 210, 45, 27, 154],⟨areaIndex (1,4,7),true,(200557/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(200557/1000000)⟩, ⟨areaIndex (0,3,7),true,(126511/1000000)⟩, ⟨areaIndex (0,2,7),true,(4431/31250)⟩,
   ⟨areaIndex (0,5,7),true,(153087/1000000)⟩, ⟨areaIndex (4,7,9),true,(12281/100000)⟩, ⟨areaIndex (0,2,9),true,(115957/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(12349/100000)⟩, ⟨areaIndex (0,2,5),true,(151491/1000000)⟩, ⟨areaIndex (4,8,9),true,(35901/250000)⟩,
   ⟨areaIndex (2,5,7),true,(36579/250000)⟩, ⟨areaIndex (0,1,9),true,(117311/1000000)⟩, ⟨areaIndex (4,5,7),true,(285679/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 14,[18, 198, 22, 220, 46, 204, 186],⟨areaIndex (2,4,8),true,(123007/1000000)⟩⟩, .regular ⟨.polynomial 45,[22, 197, 221, 4, 232, 33, 30],⟨areaIndex (0,1,8),true,(71983/500000)⟩⟩,
   .regular ⟨.polynomial 15,[0, 233, 222],⟨areaIndex (0,1,4),true,(164983/500000)⟩⟩, .regular ⟨.polynomial 41,[27, 234, 2],⟨areaIndex (0,2,4),true,(201293/500000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 231, 199],⟨areaIndex (0,5,9),true,(339087/1000000)⟩⟩, .regular ⟨.polynomial 18,[5, 222, 9],⟨areaIndex (1,4,9),true,(416367/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 12, 204],⟨areaIndex (2,4,5),true,(339497/1000000)⟩⟩, .regular ⟨.polynomial 22,[25],⟨areaIndex (1,2,5),true,(303879/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[30],⟨areaIndex (3,4,5),false,(29779/100000)⟩⟩, .regular ⟨.polynomial 42,[24],⟨areaIndex (2,4,5),false,(343209/500000)⟩⟩,
   .regular ⟨.polynomial 42,[3],⟨areaIndex (2,3,4),false,(660503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[203, 231, 242, 9, 21, 198],⟨areaIndex (0,8,9),false,(79793/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(79793/125000)⟩, ⟨areaIndex (2,3,4),false,(660503/1000000)⟩, ⟨areaIndex (2,4,5),false,(343209/500000)⟩,
   ⟨areaIndex (3,4,5),false,(29779/100000)⟩, ⟨areaIndex (1,2,5),true,(303879/1000000)⟩, ⟨areaIndex (2,4,5),true,(339497/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(416367/1000000)⟩, ⟨areaIndex (0,5,9),true,(339087/1000000)⟩, ⟨areaIndex (0,2,4),true,(201293/500000)⟩,
   ⟨areaIndex (0,1,4),true,(164983/500000)⟩, ⟨areaIndex (0,1,8),true,(71983/500000)⟩, ⟨areaIndex (2,4,8),true,(123007/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[204, 232, 243, 10, 14, 51, 223],⟨areaIndex (2,7,8),true,(102487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[205, 233, 244, 11, 36, 7],⟨areaIndex (4,8,9),true,(17963/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[202, 214, 241, 15, 254, 32, 238],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[202, 1, 34, 246, 205, 195],⟨areaIndex (2,8,9),false,(59121/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 210, 243, 52, 39, 2],⟨areaIndex (4,7,9),true,(2457/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[202, 217, 234, 239, 15, 249, 36],⟨areaIndex (0,7,8),true,(32243/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[203, 218, 235, 240, 238, 222, 4],⟨areaIndex (4,7,8),true,(49849/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[203, 217, 46, 239, 241, 47, 31],⟨areaIndex (3,7,8),true,(122319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 48, 231, 233, 12, 243, 37],⟨areaIndex (1,5,7),true,(174699/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 49, 232, 234, 43, 14],⟨areaIndex (2,5,7),true,(73337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 50, 233, 235, 177, 228],⟨areaIndex (3,5,7),false,(159623/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 51, 234, 236, 13, 14],⟨areaIndex (4,5,7),false,(10701/20000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(10701/20000)⟩, ⟨areaIndex (3,5,7),false,(159623/250000)⟩, ⟨areaIndex (2,5,7),true,(73337/500000)⟩,
   ⟨areaIndex (1,5,7),true,(174699/500000)⟩, ⟨areaIndex (3,7,8),true,(122319/1000000)⟩, ⟨areaIndex (4,7,8),true,(49849/500000)⟩,
   ⟨areaIndex (0,7,8),true,(32243/250000)⟩, ⟨areaIndex (4,7,9),true,(2457/20000)⟩, ⟨areaIndex (2,8,9),false,(59121/100000)⟩,
   ⟨areaIndex (1,2,7),true,(23583/200000)⟩, ⟨areaIndex (4,8,9),true,(17963/125000)⟩, ⟨areaIndex (2,7,8),true,(102487/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 218, 231, 11, 39, 228, 227],⟨areaIndex (3,4,7),true,(63849/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 221, 5, 226, 248, 4],⟨areaIndex (1,5,8),true,(4349/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 222, 6, 227, 48, 4],⟨areaIndex (2,5,8),true,(30911/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 223, 8, 225, 23, 34, 29],⟨areaIndex (0,2,8),true,(188929/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 222],⟨areaIndex (0,4,9),true,(174887/250000)⟩⟩, .regular ⟨.polynomial 26,[16, 225],⟨areaIndex (2,3,5),true,(702337/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 261, 29],⟨areaIndex (0,2,4),true,(50617/125000)⟩⟩, .regular ⟨.polynomial 29,[13, 258, 225],⟨areaIndex (0,8,9),true,(78743/250000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 254, 245],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 31,[253, 7, 231],⟨areaIndex (1,4,5),true,(20323/62500)⟩⟩,
   .regular ⟨.polynomial 32,[34, 251, 17],⟨areaIndex (1,4,9),true,(416407/1000000)⟩⟩, .regular ⟨.polynomial 33,[248, 246, 10],⟨areaIndex (2,3,4),true,(156849/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(156849/500000)⟩, ⟨areaIndex (1,4,9),true,(416407/1000000)⟩, ⟨areaIndex (1,4,5),true,(20323/62500)⟩,
   ⟨areaIndex (1,2,3),true,(60783/200000)⟩, ⟨areaIndex (0,8,9),true,(78743/250000)⟩, ⟨areaIndex (0,2,4),true,(50617/125000)⟩,
   ⟨areaIndex (2,3,5),true,(702337/1000000)⟩, ⟨areaIndex (0,4,9),true,(174887/250000)⟩, ⟨areaIndex (0,2,8),true,(188929/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(30911/250000)⟩, ⟨areaIndex (1,5,8),true,(4349/31250)⟩, ⟨areaIndex (3,4,7),true,(63849/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 34,[35, 9, 234],⟨areaIndex (2,4,5),true,(339651/1000000)⟩⟩, .regular ⟨.polynomial 35,[248, 244, 20],⟨areaIndex (2,4,9),true,(6177/20000)⟩⟩,
   .regular ⟨.polynomial 36,[239, 18, 234],⟨areaIndex (3,5,7),true,(308319/1000000)⟩⟩, .regular ⟨.polynomial 37,[237, 20, 235],⟨areaIndex (4,5,7),true,(142849/500000)⟩⟩,
   .regular ⟨.polynomial 2,[280, 11, 37, 45, 231],⟨areaIndex (0,1,9),true,(11777/100000)⟩⟩, .regular ⟨.polynomial 4,[11, 252, 254, 4, 30],⟨areaIndex (2,5,7),true,(146713/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[273, 7, 13, 262, 234],⟨areaIndex (4,8,9),true,(143711/1000000)⟩⟩, .regular ⟨.polynomial 38,[280, 13, 276, 35, 229],⟨areaIndex (0,2,5),true,(151589/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[14, 240, 2, 245, 21],⟨areaIndex (2,5,8),true,(30917/250000)⟩⟩, .regular ⟨.polynomial 8,[4, 7, 16, 269, 228],⟨areaIndex (0,2,9),true,(11613/100000)⟩⟩,
   .regular ⟨.polynomial 9,[17, 240, 273, 3, 34],⟨areaIndex (4,7,9),true,(122853/1000000)⟩⟩, .regular ⟨.polynomial 44,[242, 16, 274, 10, 42, 258, 227],⟨areaIndex (0,5,7),true,(76951/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(76951/500000)⟩, ⟨areaIndex (4,7,9),true,(122853/1000000)⟩, ⟨areaIndex (0,2,9),true,(11613/100000)⟩,
   ⟨areaIndex (2,5,8),true,(30917/250000)⟩, ⟨areaIndex (0,2,5),true,(151589/1000000)⟩, ⟨areaIndex (4,8,9),true,(143711/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(146713/1000000)⟩, ⟨areaIndex (0,1,9),true,(11777/100000)⟩, ⟨areaIndex (4,5,7),true,(142849/500000)⟩,
   ⟨areaIndex (3,5,7),true,(308319/1000000)⟩, ⟨areaIndex (2,4,9),true,(6177/20000)⟩, ⟨areaIndex (2,4,5),true,(339651/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 40,[45, 255, 19, 33, 7, 259, 231],⟨areaIndex (0,2,7),true,(28423/200000)⟩⟩, .regular ⟨.polynomial 12,[46, 249, 20, 271, 8, 24, 232],⟨areaIndex (0,3,7),true,(63419/500000)⟩⟩,
   .regular ⟨.polynomial 13,[17, 10, 273, 261, 42, 25, 205],⟨areaIndex (1,4,7),true,(200657/1000000)⟩⟩, .regular ⟨.polynomial 14,[18, 249, 21, 271, 43, 255, 237],⟨areaIndex (2,4,8),true,(123051/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[49, 248, 272, 4, 283, 31, 28],⟨areaIndex (0,1,8),true,(72417/500000)⟩⟩, .regular ⟨.polynomial 15,[0, 284, 273],⟨areaIndex (0,1,4),true,(165417/500000)⟩⟩,
   .regular ⟨.polynomial 41,[26, 285, 2],⟨areaIndex (0,2,4),true,(20249/50000)⟩⟩, .regular ⟨.polynomial 16,[7, 282, 250],⟨areaIndex (0,5,9),true,(169951/500000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 273, 9],⟨areaIndex (1,4,9),true,(41651/100000)⟩⟩, .regular ⟨.polynomial 19,[5, 12, 255],⟨areaIndex (2,4,5),true,(339719/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[25],⟨areaIndex (1,2,5),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 23,[29],⟨areaIndex (3,4,5),false,(297663/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(297663/1000000)⟩, ⟨areaIndex (1,2,5),true,(60783/200000)⟩, ⟨areaIndex (2,4,5),true,(339719/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(41651/100000)⟩, ⟨areaIndex (0,5,9),true,(169951/500000)⟩, ⟨areaIndex (0,2,4),true,(20249/50000)⟩,
   ⟨areaIndex (0,1,4),true,(165417/500000)⟩, ⟨areaIndex (0,1,8),true,(72417/500000)⟩, ⟨areaIndex (2,4,8),true,(123051/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(200657/1000000)⟩, ⟨areaIndex (0,3,7),true,(63419/500000)⟩, ⟨areaIndex (0,2,7),true,(28423/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 42,[24],⟨areaIndex (2,4,5),false,(343151/500000)⟩⟩, .regular ⟨.polynomial 42,[3],⟨areaIndex (2,3,4),false,(660281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[254, 282, 293, 9, 21, 249],⟨areaIndex (0,8,9),false,(159571/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[255, 283, 294, 10, 14, 48, 274],⟨areaIndex (2,7,8),true,(102533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[256, 284, 295, 11, 35, 7],⟨areaIndex (4,8,9),true,(5749/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[253, 265, 292, 15, 305, 32, 289],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[253, 1, 34, 297, 256, 246],⟨areaIndex (2,8,9),false,(591203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 261, 294, 49, 38, 2],⟨areaIndex (4,7,9),true,(122867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[253, 268, 285, 290, 15, 300, 36],⟨areaIndex (0,7,8),true,(129173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[254, 269, 286, 291, 289, 273, 4],⟨areaIndex (4,7,8),true,(99701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[254, 268, 44, 290, 292, 45, 31],⟨areaIndex (3,7,8),true,(122381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 46, 282, 284, 12, 294, 37],⟨areaIndex (1,5,7),true,(69893/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(69893/200000)⟩, ⟨areaIndex (3,7,8),true,(122381/1000000)⟩, ⟨areaIndex (4,7,8),true,(99701/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(129173/1000000)⟩, ⟨areaIndex (4,7,9),true,(122867/1000000)⟩, ⟨areaIndex (2,8,9),false,(591203/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(117919/1000000)⟩, ⟨areaIndex (4,8,9),true,(5749/40000)⟩, ⟨areaIndex (2,7,8),true,(102533/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(159571/250000)⟩, ⟨areaIndex (2,3,4),false,(660281/1000000)⟩, ⟨areaIndex (2,4,5),false,(343151/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 47, 283, 285, 42, 14],⟨areaIndex (2,5,7),true,(36693/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 48, 284, 286, 228, 279],⟨areaIndex (3,5,7),false,(638401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 49, 285, 287, 13, 14],⟨areaIndex (4,5,7),false,(267449/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 269, 282, 11, 39, 279, 278],⟨areaIndex (3,4,7),true,(127717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 272, 5, 277, 299, 4],⟨areaIndex (1,5,8),true,(139197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 273, 6, 278, 47, 4],⟨areaIndex (2,5,8),true,(24739/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 274, 8, 276, 23, 34, 29],⟨areaIndex (0,2,8),true,(189583/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 273],⟨areaIndex (0,4,9),true,(699551/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 276],⟨areaIndex (2,3,5),true,(702383/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 312, 29],⟨areaIndex (0,2,4),true,(202817/500000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 309, 276],⟨areaIndex (0,8,9),true,(315173/1000000)⟩⟩, .regular ⟨.polynomial 30,[17, 305, 296],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(303919/1000000)⟩, ⟨areaIndex (0,8,9),true,(315173/1000000)⟩, ⟨areaIndex (0,2,4),true,(202817/500000)⟩,
   ⟨areaIndex (2,3,5),true,(702383/1000000)⟩, ⟨areaIndex (0,4,9),true,(699551/1000000)⟩, ⟨areaIndex (0,2,8),true,(189583/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(24739/200000)⟩, ⟨areaIndex (1,5,8),true,(139197/1000000)⟩, ⟨areaIndex (3,4,7),true,(127717/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(267449/500000)⟩, ⟨areaIndex (3,5,7),false,(638401/1000000)⟩, ⟨areaIndex (2,5,7),true,(36693/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[304, 7, 282],⟨areaIndex (1,4,5),true,(325197/1000000)⟩⟩, .regular ⟨.polynomial 32,[34, 302, 17],⟨areaIndex (1,4,9),true,(104131/250000)⟩⟩,
   .regular ⟨.polynomial 33,[299, 297, 10],⟨areaIndex (2,3,4),true,(313717/1000000)⟩⟩, .regular ⟨.polynomial 34,[35, 9, 285],⟨areaIndex (2,4,5),true,(169873/500000)⟩⟩,
   .regular ⟨.polynomial 35,[299, 295, 20],⟨areaIndex (2,4,9),true,(308867/1000000)⟩⟩, .regular ⟨.polynomial 36,[290, 18, 285],⟨areaIndex (3,5,7),true,(308381/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[288, 20, 286],⟨areaIndex (4,5,7),true,(285701/1000000)⟩⟩, .regular ⟨.polynomial 2,[331, 11, 37, 45, 282],⟨areaIndex (0,1,9),true,(2359/20000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 303, 305, 4, 30],⟨areaIndex (2,5,7),true,(73391/500000)⟩⟩, .regular ⟨.polynomial 5,[324, 7, 13, 313, 285],⟨areaIndex (4,8,9),true,(143727/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[331, 13, 327, 35, 280],⟨areaIndex (0,2,5),true,(37901/250000)⟩⟩, .regular ⟨.polynomial 6,[14, 291, 2, 296, 21],⟨areaIndex (2,5,8),true,(123703/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(123703/1000000)⟩, ⟨areaIndex (0,2,5),true,(37901/250000)⟩, ⟨areaIndex (4,8,9),true,(143727/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(73391/500000)⟩, ⟨areaIndex (0,1,9),true,(2359/20000)⟩, ⟨areaIndex (4,5,7),true,(285701/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(308381/1000000)⟩, ⟨areaIndex (2,4,9),true,(308867/1000000)⟩, ⟨areaIndex (2,4,5),true,(169873/500000)⟩,
   ⟨areaIndex (2,3,4),true,(313717/1000000)⟩, ⟨areaIndex (1,4,9),true,(104131/250000)⟩, ⟨areaIndex (1,4,5),true,(325197/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 8,[4, 7, 16, 320, 279],⟨areaIndex (0,2,9),true,(29049/250000)⟩⟩, .regular ⟨.polynomial 9,[17, 291, 324, 3, 34],⟨areaIndex (4,7,9),true,(30717/250000)⟩⟩,
   .regular ⟨.polynomial 44,[293, 16, 325, 10, 42, 309, 278],⟨areaIndex (0,5,7),true,(15413/100000)⟩⟩, .regular ⟨.polynomial 40,[45, 306, 19, 33, 7, 310, 282],⟨areaIndex (0,2,7),true,(14223/100000)⟩⟩,
   .regular ⟨.polynomial 12,[46, 300, 20, 322, 8, 24, 283],⟨areaIndex (0,3,7),true,(1587/12500)⟩⟩, .regular ⟨.polynomial 13,[17, 10, 324, 312, 42, 25, 256],⟨areaIndex (1,4,7),true,(200671/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 300, 21, 322, 43, 306, 288],⟨areaIndex (2,4,8),true,(123059/1000000)⟩⟩, .regular ⟨.polynomial 45,[49, 299, 323, 4, 334, 31, 28],⟨areaIndex (0,1,8),true,(145077/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[0, 335, 324],⟨areaIndex (0,1,4),true,(331077/1000000)⟩⟩, .regular ⟨.polynomial 41,[26, 336, 2],⟨areaIndex (0,2,4),true,(202821/500000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 333, 301],⟨areaIndex (0,5,9),true,(34013/100000)⟩⟩, .regular ⟨.polynomial 18,[5, 324, 9],⟨areaIndex (1,4,9),true,(416539/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(416539/1000000)⟩, ⟨areaIndex (0,5,9),true,(34013/100000)⟩, ⟨areaIndex (0,2,4),true,(202821/500000)⟩,
   ⟨areaIndex (0,1,4),true,(331077/1000000)⟩, ⟨areaIndex (0,1,8),true,(145077/1000000)⟩, ⟨areaIndex (2,4,8),true,(123059/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(200671/1000000)⟩, ⟨areaIndex (0,3,7),true,(1587/12500)⟩, ⟨areaIndex (0,2,7),true,(14223/100000)⟩,
   ⟨areaIndex (0,5,7),true,(15413/100000)⟩, ⟨areaIndex (4,7,9),true,(30717/250000)⟩, ⟨areaIndex (0,2,9),true,(29049/250000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 19,[5, 12, 306],⟨areaIndex (2,4,5),true,(169881/500000)⟩⟩, .regular ⟨.polynomial 22,[25],⟨areaIndex (1,2,5),true,(303919/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[29],⟨areaIndex (3,4,5),false,(297617/1000000)⟩⟩, .regular ⟨.polynomial 42,[24],⟨areaIndex (2,4,5),false,(686283/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[3],⟨areaIndex (2,3,4),false,(330119/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[305, 333, 344, 9, 21, 300],⟨areaIndex (0,8,9),false,(638261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[306, 334, 345, 10, 14, 48, 325],⟨areaIndex (2,7,8),true,(25637/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[307, 335, 346, 11, 35, 7],⟨areaIndex (4,8,9),true,(143729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[304, 316, 343, 15, 356, 32, 340],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[304, 1, 34, 348, 307, 297],⟨areaIndex (2,8,9),false,(739/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 312, 345, 49, 38, 2],⟨areaIndex (4,7,9),true,(15359/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[304, 319, 336, 341, 15, 351, 36],⟨areaIndex (0,7,8),true,(8077/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(8077/62500)⟩, ⟨areaIndex (4,7,9),true,(15359/125000)⟩, ⟨areaIndex (2,8,9),false,(739/1250)⟩,
   ⟨areaIndex (1,2,7),true,(737/6250)⟩, ⟨areaIndex (4,8,9),true,(143729/1000000)⟩, ⟨areaIndex (2,7,8),true,(25637/250000)⟩,
   ⟨areaIndex (0,8,9),false,(638261/1000000)⟩, ⟨areaIndex (2,3,4),false,(330119/500000)⟩, ⟨areaIndex (2,4,5),false,(686283/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(297617/1000000)⟩, ⟨areaIndex (1,2,5),true,(303919/1000000)⟩, ⟨areaIndex (2,4,5),true,(169881/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[304, 318, 43, 340, 342, 44, 30],⟨areaIndex (3,7,8),true,(15299/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 45, 332, 334, 11, 344, 36],⟨areaIndex (1,5,7),true,(13979/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 46, 333, 335, 41, 13],⟨areaIndex (2,5,7),true,(73397/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 47, 334, 336, 278, 329],⟨areaIndex (3,5,7),false,(39899/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 48, 335, 337, 12, 13],⟨areaIndex (4,5,7),false,(133717/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 319, 332, 10, 38, 329, 328],⟨areaIndex (3,4,7),true,(3193/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 322, 5, 327, 349, 4],⟨areaIndex (1,5,8),true,(69601/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 323, 6, 328, 46, 4],⟨areaIndex (2,5,8),true,(30927/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 324, 58, 326, 22, 33, 28],⟨areaIndex (0,2,8),true,(94889/500000)⟩⟩, .regular ⟨.polynomial 26,[14, 325],⟨areaIndex (2,3,5),true,(351199/500000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 361, 27],⟨areaIndex (0,2,4),true,(405837/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 358, 325],⟨areaIndex (0,8,9),true,(9851/31250)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(9851/31250)⟩, ⟨areaIndex (0,2,4),true,(405837/1000000)⟩, ⟨areaIndex (2,3,5),true,(351199/500000)⟩,
   ⟨areaIndex (0,2,8),true,(94889/500000)⟩, ⟨areaIndex (2,5,8),true,(30927/250000)⟩, ⟨areaIndex (1,5,8),true,(69601/500000)⟩,
   ⟨areaIndex (3,4,7),true,(3193/25000)⟩, ⟨areaIndex (4,5,7),false,(133717/250000)⟩, ⟨areaIndex (3,5,7),false,(39899/62500)⟩,
   ⟨areaIndex (2,5,7),true,(73397/500000)⟩, ⟨areaIndex (1,5,7),true,(13979/40000)⟩, ⟨areaIndex (3,7,8),true,(15299/125000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 30,[15, 354, 345],⟨areaIndex (1,2,3),true,(3799/12500)⟩⟩, .regular ⟨.polynomial 31,[353, 6, 331],⟨areaIndex (1,4,5),true,(162601/500000)⟩⟩,
   .regular ⟨.polynomial 33,[347, 345, 8],⟨areaIndex (2,3,4),true,(7843/25000)⟩⟩, .regular ⟨.polynomial 34,[32, 7, 333],⟨areaIndex (2,4,5),true,(339767/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[347, 343, 17],⟨areaIndex (2,4,9),true,(38609/125000)⟩⟩, .regular ⟨.polynomial 36,[338, 16, 333],⟨areaIndex (3,5,7),true,(38549/125000)⟩⟩,
   .regular ⟨.polynomial 2,[378, 58, 33, 41, 329],⟨areaIndex (0,1,9),true,(118007/1000000)⟩⟩, .regular ⟨.polynomial 4,[9, 350, 352, 3, 26],⟨areaIndex (2,5,7),true,(146797/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[377, 10, 373, 30, 326],⟨areaIndex (0,2,5),true,(75803/500000)⟩⟩, .regular ⟨.polynomial 6,[11, 337, 1, 342, 17],⟨areaIndex (2,5,8),true,(123711/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 5, 62, 366, 325],⟨areaIndex (0,2,9),true,(116217/1000000)⟩⟩, .regular ⟨.polynomial 44,[338, 12, 370, 7, 36, 354, 323],⟨areaIndex (0,5,7),true,(30839/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(30839/200000)⟩, ⟨areaIndex (0,2,9),true,(116217/1000000)⟩, ⟨areaIndex (2,5,8),true,(123711/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(75803/500000)⟩, ⟨areaIndex (2,5,7),true,(146797/1000000)⟩, ⟨areaIndex (0,1,9),true,(118007/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(38549/125000)⟩, ⟨areaIndex (2,4,9),true,(38609/125000)⟩, ⟨areaIndex (2,4,5),true,(339767/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(7843/25000)⟩, ⟨areaIndex (1,4,5),true,(162601/500000)⟩, ⟨areaIndex (1,2,3),true,(3799/12500)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 40,[39, 351, 64, 27, 5, 355, 327],⟨areaIndex (0,2,7),true,(142263/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 54, 368, 356, 35, 19, 300],⟨areaIndex (1,4,7),true,(200673/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 344, 16, 366, 36, 350, 332],⟨areaIndex (2,4,8),true,(123061/1000000)⟩⟩, .regular ⟨.polynomial 45,[42, 343, 367, 3, 378, 25, 22],⟨areaIndex (0,1,8),true,(145141/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[0, 379, 368],⟨areaIndex (0,1,4),true,(331141/1000000)⟩⟩, .regular ⟨.polynomial 41,[20, 380, 2],⟨areaIndex (0,2,4),true,(405839/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 377, 345],⟨areaIndex (0,5,9),true,(68039/200000)⟩⟩, .regular ⟨.polynomial 18,[5, 368, 32],⟨areaIndex (1,4,9),true,(83309/200000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 10, 350],⟨areaIndex (2,4,5),true,(84943/250000)⟩⟩, .regular ⟨.polynomial 22,[20],⟨areaIndex (1,2,5),true,(3799/12500)⟩⟩,
   .regular ⟨.polynomial 23,[24],⟨areaIndex (3,4,5),false,(148801/500000)⟩⟩, .regular ⟨.polynomial 42,[20],⟨areaIndex (2,4,5),false,(17157/25000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(17157/25000)⟩, ⟨areaIndex (3,4,5),false,(148801/500000)⟩, ⟨areaIndex (1,2,5),true,(3799/12500)⟩,
   ⟨areaIndex (2,4,5),true,(84943/250000)⟩, ⟨areaIndex (1,4,9),true,(83309/200000)⟩, ⟨areaIndex (0,5,9),true,(68039/200000)⟩,
   ⟨areaIndex (0,2,4),true,(405839/1000000)⟩, ⟨areaIndex (0,1,4),true,(331141/1000000)⟩, ⟨areaIndex (0,1,8),true,(145141/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(123061/1000000)⟩, ⟨areaIndex (1,4,7),true,(200673/1000000)⟩, ⟨areaIndex (0,2,7),true,(142263/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 42,[3],⟨areaIndex (2,3,4),false,(165057/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[349, 377, 388, 9, 18, 344],⟨areaIndex (0,8,9),false,(319127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[350, 378, 389, 10, 13, 41, 369],⟨areaIndex (2,7,8),true,(102553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[351, 379, 390, 11, 79, 7],⟨areaIndex (4,8,9),true,(14373/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 354, 387, 40, 80, 0],⟨areaIndex (4,7,9),true,(61437/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[346, 361, 378, 383, 13, 393, 29],⟨areaIndex (0,7,8),true,(4039/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[347, 362, 379, 384, 382, 366, 2],⟨areaIndex (4,7,8),true,(49851/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[347, 361, 36, 383, 385, 37, 25],⟨areaIndex (3,7,8),true,(61197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 38, 375, 377, 10, 387, 30],⟨areaIndex (1,5,7),true,(349477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 39, 376, 378, 35, 12],⟨areaIndex (2,5,7),true,(367/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 40, 377, 379, 321, 372],⟨areaIndex (3,5,7),false,(31919/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 41, 378, 380, 11, 12],⟨areaIndex (4,5,7),false,(534861/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(534861/1000000)⟩, ⟨areaIndex (3,5,7),false,(31919/50000)⟩, ⟨areaIndex (2,5,7),true,(367/2500)⟩,
   ⟨areaIndex (1,5,7),true,(349477/1000000)⟩, ⟨areaIndex (3,7,8),true,(61197/500000)⟩, ⟨areaIndex (4,7,8),true,(49851/500000)⟩,
   ⟨areaIndex (0,7,8),true,(4039/31250)⟩, ⟨areaIndex (4,7,9),true,(61437/500000)⟩, ⟨areaIndex (4,8,9),true,(14373/100000)⟩,
   ⟨areaIndex (2,7,8),true,(102553/1000000)⟩, ⟨areaIndex (0,8,9),false,(319127/500000)⟩, ⟨areaIndex (2,3,4),false,(165057/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 364, 4, 369, 391, 3],⟨areaIndex (1,5,8),true,(139203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 365, 5, 370, 39, 3],⟨areaIndex (2,5,8),true,(1933/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 366, 7, 368, 20, 29, 25],⟨areaIndex (0,2,8),true,(94917/500000)⟩⟩, .regular ⟨.polynomial 25,[8, 365],⟨areaIndex (0,4,9),true,(21861/31250)⟩⟩,
   .regular ⟨.polynomial 26,[13, 368],⟨areaIndex (2,3,5),true,(702403/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 404, 26],⟨areaIndex (0,2,4),true,(81179/200000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 401, 368],⟨areaIndex (0,8,9),true,(19703/62500)⟩⟩, .regular ⟨.polynomial 34,[28, 5, 373],⟨areaIndex (2,4,5),true,(339773/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[387, 383, 15],⟨areaIndex (2,4,9),true,(154437/500000)⟩⟩, .regular ⟨.polynomial 36,[378, 13, 373],⟨areaIndex (3,5,7),true,(154197/500000)⟩⟩,
   .regular ⟨.polynomial 2,[418, 6, 29, 35, 369],⟨areaIndex (0,1,9),true,(14753/125000)⟩⟩, .regular ⟨.polynomial 4,[6, 390, 392, 3, 22],⟨areaIndex (2,5,7),true,(146801/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(146801/1000000)⟩, ⟨areaIndex (0,1,9),true,(14753/125000)⟩, ⟨areaIndex (3,5,7),true,(154197/500000)⟩,
   ⟨areaIndex (2,4,9),true,(154437/500000)⟩, ⟨areaIndex (2,4,5),true,(339773/1000000)⟩, ⟨areaIndex (0,8,9),true,(19703/62500)⟩,
   ⟨areaIndex (0,2,4),true,(81179/200000)⟩, ⟨areaIndex (2,3,5),true,(702403/1000000)⟩, ⟨areaIndex (0,4,9),true,(21861/31250)⟩,
   ⟨areaIndex (0,2,8),true,(94917/500000)⟩, ⟨areaIndex (2,5,8),true,(1933/15625)⟩, ⟨areaIndex (1,5,8),true,(139203/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 38,[417, 7, 413, 26, 366],⟨areaIndex (0,2,5),true,(151607/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 377, 1, 382, 14],⟨areaIndex (2,5,8),true,(123713/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 5, 10, 406, 365],⟨areaIndex (0,2,9),true,(1816/15625)⟩⟩, .regular ⟨.polynomial 44,[378, 9, 410, 7, 32, 394, 363],⟨areaIndex (0,5,7),true,(154213/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[35, 391, 12, 67, 5, 395, 367],⟨areaIndex (0,2,7),true,(142271/1000000)⟩⟩, .regular ⟨.polynomial 14,[52, 383, 12, 405, 31, 389, 371],⟨areaIndex (2,4,8),true,(61531/500000)⟩⟩,
   .regular ⟨.polynomial 45,[37, 382, 406, 2, 417, 21, 18],⟨areaIndex (0,1,8),true,(145157/1000000)⟩⟩, .regular ⟨.polynomial 15,[0, 418, 407],⟨areaIndex (0,1,4),true,(331157/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 419, 2],⟨areaIndex (0,2,4),true,(50737/125000)⟩⟩, .regular ⟨.polynomial 16,[5, 416, 384],⟨areaIndex (0,5,9),true,(340213/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 8, 388],⟨areaIndex (2,4,5),true,(13591/40000)⟩⟩, .regular ⟨.polynomial 23,[18],⟨areaIndex (3,4,5),false,(297597/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(297597/1000000)⟩, ⟨areaIndex (2,4,5),true,(13591/40000)⟩, ⟨areaIndex (0,5,9),true,(340213/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(50737/125000)⟩, ⟨areaIndex (0,1,4),true,(331157/1000000)⟩, ⟨areaIndex (0,1,8),true,(145157/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(61531/500000)⟩, ⟨areaIndex (0,2,7),true,(142271/1000000)⟩, ⟨areaIndex (0,5,7),true,(154213/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(1816/15625)⟩, ⟨areaIndex (2,5,8),true,(123713/1000000)⟩, ⟨areaIndex (0,2,5),true,(151607/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 42,[1],⟨areaIndex (2,3,4),false,(26409/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[385, 413, 424, 6, 14, 380],⟨areaIndex (0,8,9),false,(159563/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[0, 388, 421, 32, 22, 34],⟨areaIndex (4,7,9),true,(983/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[380, 395, 412, 417, 8, 427, 20],⟨areaIndex (0,7,8),true,(32313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[380, 394, 27, 416, 63, 61, 23],⟨areaIndex (2,3,8),true,(349343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 71, 408, 410, 41, 5],⟨areaIndex (4,5,7),false,(26743/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[0, 394, 35, 396, 9, 17, 13],⟨areaIndex (0,2,8),true,(189849/1000000)⟩⟩, .regular ⟨.polynomial 43,[0, 430, 13],⟨areaIndex (0,2,4),true,(405911/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 427, 394],⟨areaIndex (0,8,9),true,(78813/250000)⟩⟩, .regular ⟨.polynomial 35,[412, 408, 6],⟨areaIndex (2,4,9),true,(2471/8000)⟩⟩,
   .regular ⟨.polynomial 2,[442, 30, 14, 19, 393],⟨areaIndex (0,1,9),true,(29507/250000)⟩⟩, .regular ⟨.polynomial 8,[0, 1, 31, 427, 386],⟨areaIndex (0,2,9),true,(4649/40000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(4649/40000)⟩, ⟨areaIndex (0,1,9),true,(29507/250000)⟩, ⟨areaIndex (2,4,9),true,(2471/8000)⟩,
   ⟨areaIndex (0,8,9),true,(78813/250000)⟩, ⟨areaIndex (0,2,4),true,(405911/1000000)⟩, ⟨areaIndex (0,2,8),true,(189849/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(26743/50000)⟩, ⟨areaIndex (2,3,8),true,(349343/1000000)⟩, ⟨areaIndex (0,7,8),true,(32313/250000)⟩,
   ⟨areaIndex (4,7,9),true,(983/8000)⟩, ⟨areaIndex (0,8,9),false,(159563/250000)⟩, ⟨areaIndex (2,3,4),false,(26409/40000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 44,[399, 4, 431, 13, 14, 415, 384],⟨areaIndex (0,5,7),true,(77109/500000)⟩⟩, .regular ⟨.polynomial 40,[17, 412, 33, 88, 2, 416, 388],⟨areaIndex (0,2,7),true,(71137/500000)⟩⟩,
   .regular ⟨.polynomial 45,[18, 402, 426, 1, 437, 41, 8],⟨areaIndex (0,1,8),true,(145161/1000000)⟩⟩, .regular ⟨.polynomial 15,[0, 438, 427],⟨areaIndex (0,1,4),true,(331161/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 435, 403],⟨areaIndex (0,5,9),true,(170109/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[394, 409, 426, 431, 2, 441, 8],⟨areaIndex (0,7,8),true,(129253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[12, 406, 47, 408, 10, 29, 4],⟨areaIndex (0,2,8),true,(94927/500000)⟩⟩, .regular ⟨.polynomial 43,[0, 442, 25],⟨areaIndex (0,2,4),true,(101479/250000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 439, 406],⟨areaIndex (0,8,9),true,(315253/1000000)⟩⟩, .regular ⟨.polynomial 2,[453, 41, 5, 9, 404],⟨areaIndex (0,1,9),true,(118029/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[409, 2, 441, 23, 5, 425, 394],⟨areaIndex (0,5,7),true,(154219/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 415, 43, 437, 1, 89, 398],⟨areaIndex (0,3,7),true,(127007/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(127007/1000000)⟩, ⟨areaIndex (0,5,7),true,(154219/1000000)⟩, ⟨areaIndex (0,1,9),true,(118029/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(315253/1000000)⟩, ⟨areaIndex (0,2,4),true,(101479/250000)⟩, ⟨areaIndex (0,2,8),true,(94927/500000)⟩,
   ⟨areaIndex (0,7,8),true,(129253/1000000)⟩, ⟨areaIndex (0,5,9),true,(170109/500000)⟩, ⟨areaIndex (0,1,4),true,(331161/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(145161/1000000)⟩, ⟨areaIndex (0,2,7),true,(71137/500000)⟩, ⟨areaIndex (0,5,7),true,(77109/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 45,[8, 412, 436, 1, 447, 51, 18],⟨areaIndex (0,1,8),true,(72581/500000)⟩⟩, .regular ⟨.polynomial 15,[0, 448, 437],⟨areaIndex (0,1,4),true,(165581/500000)⟩⟩,
   .regular ⟨.polynomial 46,[2, 445, 418],⟨areaIndex (0,3,9),true,(313007/1000000)⟩⟩, .regular ⟨.polynomial 16,[4, 446, 414],⟨areaIndex (0,5,9),true,(340219/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[2],⟨areaIndex (1,3,4),false,(334419/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(334419/500000)⟩, ⟨areaIndex (0,5,9),true,(340219/1000000)⟩, ⟨areaIndex (0,3,9),true,(313007/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(165581/500000)⟩, ⟨areaIndex (0,1,8),true,(72581/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(313007/1000000)⟩, ⟨areaIndex (0,4,9),true,(21861/31250)⟩, ⟨areaIndex (0,5,9),true,(340219/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(315253/1000000)⟩, ⟨areaIndex (1,3,4),false,(334419/500000)⟩, ⟨areaIndex (2,3,4),true,(7843/25000)⟩,
   ⟨areaIndex (2,3,8),true,(349343/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(154197/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmppStage0
