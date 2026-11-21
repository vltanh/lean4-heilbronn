module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmppStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(659781/1000000)), ((21139/200000),(201211/500000)), ((440777/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((284843/1000000),(845857/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((216099/500000),(881851/1000000)), ((151981/1000000),(651417/1000000)), ((21133/200000),(3461/5000)), ((108779/250000),(448587/500000)), ((71383/100000),(1)), ((119863/1000000),(593993/1000000))]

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
  [⟨areaIndex (2,4,9),false,(325923352231/500000000000)⟩, ⟨areaIndex (2,3,5),false,(959007739/1000000000)⟩, ⟨areaIndex (2,3,4),false,(350327569/500000000)⟩,
   ⟨areaIndex (1,4,9),false,(218207945819/250000000000)⟩, ⟨areaIndex (1,4,5),false,(845857/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(370823451543/500000000000)⟩, ⟨areaIndex (0,2,9),false,(157695790681/250000000000)⟩, ⟨areaIndex (0,2,4),false,(21932387341/25000000000)⟩,
   ⟨areaIndex (0,1,4),false,(138998397547/200000000000)⟩, ⟨areaIndex (0,1,3),false,(379633682209/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(284843/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(168947354773/500000000000)⟩,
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
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (325923352231/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (350327569/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (218207945819/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (845857/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (370823451543/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (157695790681/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (21932387341/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (138998397547/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (379633682209/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (284843/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (168947354773/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   .regular ⟨.polynomial 1,[3, 35, 30],⟨areaIndex (3,5,7),false,(48313/62500)⟩⟩, .regular ⟨.polynomial 2,[63, 53, 61, 58, 14],⟨areaIndex (0,1,9),true,(20629/200000)⟩⟩,
   .regular ⟨.polynomial 3,[64, 47, 61, 49, 17],⟨areaIndex (1,2,5),true,(13551/125000)⟩⟩, .regular ⟨.polynomial 4,[39, 36, 38, 37, 7],⟨areaIndex (2,5,7),true,(32481/250000)⟩⟩,
   .regular ⟨.polynomial 5,[57, 45, 56, 46, 18],⟨areaIndex (4,8,9),true,(130201/1000000)⟩⟩, .regular ⟨.polynomial 6,[41, 23, 1, 28, 4],⟨areaIndex (2,5,8),true,(793/8000)⟩⟩,
   .regular ⟨.polynomial 7,[59, 44, 54, 48, 6],⟨areaIndex (0,1,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 8,[5, 38, 59, 53, 12],⟨areaIndex (0,2,9),true,(21383/200000)⟩⟩,
   .regular ⟨.polynomial 9,[60, 24, 57, 3, 9],⟨areaIndex (4,7,9),true,(4417/40000)⟩⟩, .regular ⟨.polynomial 10,[26, 70, 58, 54, 59, 53, 16],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(139553/1000000)⟩, ⟨areaIndex (4,7,9),true,(4417/40000)⟩, ⟨areaIndex (0,2,9),true,(21383/200000)⟩,
   ⟨areaIndex (0,1,8),true,(51063/500000)⟩, ⟨areaIndex (2,5,8),true,(793/8000)⟩, ⟨areaIndex (4,8,9),true,(130201/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(32481/250000)⟩, ⟨areaIndex (1,2,5),true,(13551/125000)⟩, ⟨areaIndex (0,1,9),true,(20629/200000)⟩,
   ⟨areaIndex (3,5,7),false,(48313/62500)⟩, ⟨areaIndex (4,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[26, 68, 58, 43, 59, 42, 12],⟨areaIndex (0,7,8),true,(101281/1000000)⟩⟩, .regular ⟨.polynomial 12,[71, 33, 63, 55, 9, 38, 16],⟨areaIndex (0,3,7),true,(57331/500000)⟩⟩,
   .regular ⟨.polynomial 13,[59, 33, 57, 45, 9, 39, 15],⟨areaIndex (1,4,7),true,(75227/500000)⟩⟩, .regular ⟨.polynomial 14,[60, 33, 49, 55, 10, 39, 21],⟨areaIndex (2,4,8),true,(101569/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 67, 56],⟨areaIndex (0,1,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 16,[5, 64, 32],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 65, 32],⟨areaIndex (0,8,9),true,(287281/1000000)⟩⟩, .regular ⟨.polynomial 18,[4, 56, 8],⟨areaIndex (1,4,9),true,(353879/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 12, 38],⟨areaIndex (2,4,5),true,(146847/500000)⟩⟩, .regular ⟨.polynomial 20,[52, 48, 10],⟨areaIndex (2,4,9),true,(11857/40000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,5),false,(28143/40000)⟩⟩, .regular ⟨.polynomial 22,[68],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(28143/40000)⟩, ⟨areaIndex (2,4,9),true,(11857/40000)⟩,
   ⟨areaIndex (2,4,5),true,(146847/500000)⟩, ⟨areaIndex (1,4,9),true,(353879/1000000)⟩, ⟨areaIndex (0,8,9),true,(287281/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(325553/1000000)⟩, ⟨areaIndex (0,1,4),true,(144063/500000)⟩, ⟨areaIndex (2,4,8),true,(101569/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(75227/500000)⟩, ⟨areaIndex (0,3,7),true,(57331/500000)⟩, ⟨areaIndex (0,7,8),true,(101281/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 23,[59],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[38, 66, 77, 17, 22, 33],⟨areaIndex (0,8,9),false,(126157/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[39, 67, 78, 18, 77, 7],⟨areaIndex (4,8,9),true,(140221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[36, 48, 75, 14, 88, 73, 72],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[36, 1, 10, 80, 12, 25],⟨areaIndex (0,1,8),true,(6559/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[37, 2, 11, 81, 40, 30],⟨areaIndex (2,8,9),false,(289807/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[4, 45, 78, 18, 85, 55, 54],⟨areaIndex (3,4,7),true,(60211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[5, 46, 79, 19, 82, 4],⟨areaIndex (4,7,9),true,(122993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[38, 53, 70, 75, 90, 86, 15],⟨areaIndex (0,5,7),true,(18537/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[39, 54, 71, 76, 4, 86, 15],⟨areaIndex (0,7,8),true,(24049/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[40, 55, 72, 77, 75, 59, 7],⟨areaIndex (4,7,8),true,(49619/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(49619/500000)⟩, ⟨areaIndex (0,7,8),true,(24049/200000)⟩, ⟨areaIndex (0,5,7),true,(18537/125000)⟩,
   ⟨areaIndex (4,7,9),true,(122993/1000000)⟩, ⟨areaIndex (3,4,7),true,(60211/500000)⟩, ⟨areaIndex (2,8,9),false,(289807/500000)⟩,
   ⟨areaIndex (0,1,8),true,(6559/62500)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (4,8,9),true,(140221/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(126157/200000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[40, 54, 74, 76, 7, 67, 30],⟨areaIndex (2,7,8),true,(3979/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[41, 55, 75, 77, 79, 5, 59],⟨areaIndex (3,7,8),true,(23293/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[40, 6, 69, 71, 98, 97, 21],⟨areaIndex (0,1,7),true,(64643/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[41, 7, 70, 72, 15, 82, 80],⟨areaIndex (1,5,7),true,(322411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[42, 8, 71, 73, 74, 19],⟨areaIndex (2,5,7),true,(131099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[43, 9, 72, 74, 16, 67],⟨areaIndex (3,5,7),false,(653879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[44, 10, 73, 75, 19, 16],⟨areaIndex (4,5,7),false,(557417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[12, 57, 70, 6, 78, 67, 66],⟨areaIndex (3,4,7),true,(122843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 60, 6, 65, 87, 4],⟨areaIndex (1,5,8),true,(66027/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 61, 7, 66, 79, 4],⟨areaIndex (2,5,8),true,(14669/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 62, 10, 64, 29, 103, 7],⟨areaIndex (0,1,8),true,(131609/1000000)⟩⟩, .support 24 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [30, 56] ⟨areaIndex (0,1,3),true,(86297/500000)⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(86297/500000)⟩, ⟨areaIndex (0,1,8),true,(131609/1000000)⟩, ⟨areaIndex (2,5,8),true,(14669/125000)⟩,
   ⟨areaIndex (1,5,8),true,(66027/500000)⟩, ⟨areaIndex (3,4,7),true,(122843/1000000)⟩, ⟨areaIndex (4,5,7),false,(557417/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(653879/1000000)⟩, ⟨areaIndex (2,5,7),true,(131099/1000000)⟩, ⟨areaIndex (1,5,7),true,(322411/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(64643/500000)⟩, ⟨areaIndex (3,7,8),true,(23293/200000)⟩, ⟨areaIndex (2,7,8),true,(3979/40000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[12, 62],⟨areaIndex (0,4,9),true,(43693/62500)⟩⟩, .regular ⟨.polynomial 26,[12, 65],⟨areaIndex (2,3,5),true,(27973/40000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 101, 90],⟨areaIndex (0,1,4),true,(317609/1000000)⟩⟩, .regular ⟨.polynomial 28,[17, 98, 66],⟨areaIndex (0,5,9),true,(41787/125000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 99, 66],⟨areaIndex (0,8,9),true,(61249/200000)⟩⟩, .regular ⟨.polynomial 30,[24, 95, 86],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 31,[94, 9, 72],⟨areaIndex (1,4,5),true,(159027/500000)⟩⟩, .regular ⟨.polynomial 32,[40, 92, 22],⟨areaIndex (1,4,9),true,(366447/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[89, 87, 12],⟨areaIndex (2,3,4),true,(308843/1000000)⟩⟩, .regular ⟨.polynomial 34,[41, 11, 75],⟨areaIndex (2,4,5),true,(311921/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[89, 85, 25],⟨areaIndex (2,4,9),true,(308993/1000000)⟩⟩, .regular ⟨.polynomial 36,[80, 21, 75],⟨areaIndex (3,5,7),true,(60493/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(60493/200000)⟩, ⟨areaIndex (2,4,9),true,(308993/1000000)⟩, ⟨areaIndex (2,4,5),true,(311921/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(308843/1000000)⟩, ⟨areaIndex (1,4,9),true,(366447/1000000)⟩, ⟨areaIndex (1,4,5),true,(159027/500000)⟩,
   ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(61249/200000)⟩, ⟨areaIndex (0,5,9),true,(41787/125000)⟩,
   ⟨areaIndex (0,1,4),true,(317609/1000000)⟩, ⟨areaIndex (2,3,5),true,(27973/40000)⟩, ⟨areaIndex (0,4,9),true,(43693/62500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[78, 24, 76],⟨areaIndex (4,5,7),true,(142619/500000)⟩⟩, .regular ⟨.polynomial 2,[121, 12, 10, 51, 72],⟨areaIndex (0,1,9),true,(22563/200000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 93, 95, 4, 64],⟨areaIndex (2,5,7),true,(5369/40000)⟩⟩, .regular ⟨.polynomial 5,[114, 7, 14, 103, 75],⟨areaIndex (4,8,9),true,(17823/125000)⟩⟩,
   .regular ⟨.polynomial 38,[121, 14, 117, 40, 70],⟨areaIndex (0,2,5),true,(18037/125000)⟩⟩, .regular ⟨.polynomial 6,[15, 81, 2, 86, 23],⟨areaIndex (2,5,8),true,(59277/500000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 7, 17, 110, 69],⟨areaIndex (0,2,9),true,(4577/40000)⟩⟩, .regular ⟨.polynomial 9,[18, 81, 114, 3, 40],⟨areaIndex (4,7,9),true,(31023/250000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 117, 18, 21, 44, 120, 74],⟨areaIndex (0,2,8),true,(4607/31250)⟩⟩, .regular ⟨.polynomial 40,[18, 96, 20, 40, 7, 100, 72],⟨areaIndex (0,2,7),true,(137949/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[19, 90, 21, 112, 8, 26, 73],⟨areaIndex (0,3,7),true,(62103/500000)⟩⟩, .regular ⟨.polynomial 13,[17, 10, 114, 102, 47, 27, 46],⟨areaIndex (1,4,7),true,(97291/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(97291/500000)⟩, ⟨areaIndex (0,3,7),true,(62103/500000)⟩, ⟨areaIndex (0,2,7),true,(137949/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(4607/31250)⟩, ⟨areaIndex (4,7,9),true,(31023/250000)⟩, ⟨areaIndex (0,2,9),true,(4577/40000)⟩,
   ⟨areaIndex (2,5,8),true,(59277/500000)⟩, ⟨areaIndex (0,2,5),true,(18037/125000)⟩, ⟨areaIndex (4,8,9),true,(17823/125000)⟩,
   ⟨areaIndex (2,5,7),true,(5369/40000)⟩, ⟨areaIndex (0,1,9),true,(22563/200000)⟩, ⟨areaIndex (4,5,7),true,(142619/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[18, 90, 22, 112, 48, 96, 78],⟨areaIndex (2,4,8),true,(24031/200000)⟩⟩, .regular ⟨.polynomial 41,[4, 124, 0],⟨areaIndex (0,2,4),true,(360579/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 111, 6],⟨areaIndex (1,4,9),true,(205837/500000)⟩⟩, .regular ⟨.polynomial 19,[2, 9, 93],⟨areaIndex (2,4,5),true,(331709/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[107, 103, 8],⟨areaIndex (2,4,9),true,(77523/250000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,5),false,(172477/250000)⟩⟩,
   .regular ⟨.polynomial 22,[24],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 23,[29],⟨areaIndex (3,4,5),false,(12027/40000)⟩⟩,
   .regular ⟨.polynomial 42,[4],⟨areaIndex (2,3,4),false,(668291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[93, 121, 132, 34, 19, 88],⟨areaIndex (0,8,9),false,(629491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[94, 122, 133, 35, 12, 53, 113],⟨areaIndex (2,7,8),true,(20391/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[95, 123, 134, 36, 34, 8],⟨areaIndex (4,8,9),true,(37159/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(37159/250000)⟩, ⟨areaIndex (2,7,8),true,(20391/200000)⟩, ⟨areaIndex (0,8,9),false,(629491/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(668291/1000000)⟩, ⟨areaIndex (3,4,5),false,(12027/40000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩,
   ⟨areaIndex (2,4,5),false,(172477/250000)⟩, ⟨areaIndex (2,4,9),true,(77523/250000)⟩, ⟨areaIndex (2,4,5),true,(331709/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(205837/500000)⟩, ⟨areaIndex (0,2,4),true,(360579/1000000)⟩, ⟨areaIndex (2,4,8),true,(24031/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[92, 104, 131, 13, 144, 30, 128],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[92, 1, 32, 136, 95, 85],⟨areaIndex (2,8,9),false,(144853/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 100, 133, 51, 37, 2],⟨areaIndex (4,7,9),true,(125241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[92, 107, 124, 129, 144, 140, 35],⟨areaIndex (0,5,7),true,(149451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[93, 108, 125, 130, 41, 140, 35],⟨areaIndex (0,7,8),true,(126273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[94, 109, 126, 131, 129, 113, 5],⟨areaIndex (4,7,8),true,(2007/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[94, 108, 45, 130, 132, 46, 30],⟨areaIndex (3,7,8),true,(120689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[10, 47, 122, 124, 151, 43, 40],⟨areaIndex (0,1,7),true,(135333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 48, 123, 125, 13, 135, 37],⟨areaIndex (1,5,7),true,(345807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[12, 49, 124, 126, 43, 17],⟨areaIndex (2,5,7),true,(143479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 50, 125, 127, 69, 120],⟨areaIndex (3,5,7),false,(641621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 51, 126, 128, 17, 15],⟨areaIndex (4,5,7),false,(269867/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(269867/500000)⟩, ⟨areaIndex (3,5,7),false,(641621/1000000)⟩, ⟨areaIndex (2,5,7),true,(143479/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(345807/1000000)⟩, ⟨areaIndex (0,1,7),true,(135333/1000000)⟩, ⟨areaIndex (3,7,8),true,(120689/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(2007/20000)⟩, ⟨areaIndex (0,7,8),true,(126273/1000000)⟩, ⟨areaIndex (0,5,7),true,(149451/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(125241/1000000)⟩, ⟨areaIndex (2,8,9),false,(144853/250000)⟩, ⟨areaIndex (1,2,7),true,(29393/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 110, 123, 13, 39, 120, 119],⟨areaIndex (3,4,7),true,(31911/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 113, 6, 118, 140, 4],⟨areaIndex (1,5,8),true,(8623/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 114, 7, 119, 48, 4],⟨areaIndex (2,5,8),true,(1527/12500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 115, 9, 117, 48, 156, 7],⟨areaIndex (0,1,8),true,(34749/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 116, 10, 118, 26, 35, 30],⟨areaIndex (0,2,8),true,(177489/1000000)⟩⟩, .support 24 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [50, 110] ⟨areaIndex (0,1,3),true,(38051/200000)⟩,
   .regular ⟨.polynomial 25,[12, 116],⟨areaIndex (0,4,9),true,(3501/5000)⟩⟩, .regular ⟨.polynomial 26,[20, 119],⟨areaIndex (2,3,5),true,(140361/200000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 155, 144],⟨areaIndex (0,1,4),true,(81249/250000)⟩⟩, .regular ⟨.polynomial 43,[4, 156, 32],⟨areaIndex (0,2,4),true,(97661/250000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 153, 121],⟨areaIndex (0,5,9),true,(335451/1000000)⟩⟩, .regular ⟨.polynomial 29,[18, 154, 121],⟨areaIndex (0,8,9),true,(312273/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(312273/1000000)⟩, ⟨areaIndex (0,5,9),true,(335451/1000000)⟩, ⟨areaIndex (0,2,4),true,(97661/250000)⟩,
   ⟨areaIndex (0,1,4),true,(81249/250000)⟩, ⟨areaIndex (2,3,5),true,(140361/200000)⟩, ⟨areaIndex (0,4,9),true,(3501/5000)⟩,
   ⟨areaIndex (0,1,3),true,(38051/200000)⟩, ⟨areaIndex (0,2,8),true,(177489/1000000)⟩, ⟨areaIndex (0,1,8),true,(34749/250000)⟩,
   ⟨areaIndex (2,5,8),true,(1527/12500)⟩, ⟨areaIndex (1,5,8),true,(8623/62500)⟩, ⟨areaIndex (3,4,7),true,(31911/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[23, 150, 141],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 31,[149, 11, 127],⟨areaIndex (1,4,5),true,(5062/15625)⟩⟩,
   .regular ⟨.polynomial 32,[38, 147, 23],⟨areaIndex (1,4,9),true,(412823/1000000)⟩⟩, .regular ⟨.polynomial 33,[144, 142, 14],⟨areaIndex (2,3,4),true,(78411/250000)⟩⟩,
   .regular ⟨.polynomial 34,[39, 13, 130],⟨areaIndex (2,4,5),true,(67063/200000)⟩⟩, .regular ⟨.polynomial 35,[144, 140, 26],⟨areaIndex (2,4,9),true,(311241/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[135, 23, 130],⟨areaIndex (3,5,7),true,(306689/1000000)⟩⟩, .regular ⟨.polynomial 37,[133, 25, 131],⟨areaIndex (4,5,7),true,(5727/20000)⟩⟩,
   .regular ⟨.polynomial 2,[176, 13, 11, 49, 127],⟨areaIndex (0,1,9),true,(23323/200000)⟩⟩, .regular ⟨.polynomial 4,[13, 148, 150, 4, 36],⟨areaIndex (2,5,7),true,(72163/500000)⟩⟩,
   .regular ⟨.polynomial 5,[169, 7, 15, 158, 130],⟨areaIndex (4,8,9),true,(74469/500000)⟩⟩, .regular ⟨.polynomial 38,[176, 15, 172, 40, 125],⟨areaIndex (0,2,5),true,(150721/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(150721/1000000)⟩, ⟨areaIndex (4,8,9),true,(74469/500000)⟩, ⟨areaIndex (2,5,7),true,(72163/500000)⟩,
   ⟨areaIndex (0,1,9),true,(23323/200000)⟩, ⟨areaIndex (4,5,7),true,(5727/20000)⟩, ⟨areaIndex (3,5,7),true,(306689/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(311241/1000000)⟩, ⟨areaIndex (2,4,5),true,(67063/200000)⟩, ⟨areaIndex (2,3,4),true,(78411/250000)⟩,
   ⟨areaIndex (1,4,9),true,(412823/1000000)⟩, ⟨areaIndex (1,4,5),true,(5062/15625)⟩, ⟨areaIndex (1,2,3),true,(75893/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 6,[16, 136, 2, 141, 25],⟨areaIndex (2,5,8),true,(61321/500000)⟩⟩, .regular ⟨.polynomial 8,[4, 7, 18, 165, 124],⟨areaIndex (0,2,9),true,(116189/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[19, 136, 169, 3, 40],⟨areaIndex (4,7,9),true,(2509/20000)⟩⟩, .regular ⟨.polynomial 44,[138, 17, 170, 10, 16, 154, 123],⟨areaIndex (0,5,7),true,(151433/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[19, 151, 21, 39, 7, 155, 127],⟨areaIndex (0,2,7),true,(141371/1000000)⟩⟩, .regular ⟨.polynomial 12,[20, 145, 22, 167, 8, 28, 128],⟨areaIndex (0,3,7),true,(7893/62500)⟩⟩,
   .regular ⟨.polynomial 13,[17, 10, 169, 157, 47, 29, 101],⟨areaIndex (1,4,7),true,(10017/50000)⟩⟩, .regular ⟨.polynomial 14,[18, 145, 23, 167, 48, 151, 133],⟨areaIndex (2,4,8),true,(15337/125000)⟩⟩,
   .regular ⟨.polynomial 45,[23, 144, 168, 4, 179, 35, 32],⟨areaIndex (0,1,8),true,(141677/1000000)⟩⟩, .regular ⟨.polynomial 15,[0, 180, 169],⟨areaIndex (0,1,4),true,(327677/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[29, 181, 2],⟨areaIndex (0,2,4),true,(78637/200000)⟩⟩, .regular ⟨.polynomial 16,[7, 178, 146],⟨areaIndex (0,5,9),true,(337433/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(337433/1000000)⟩, ⟨areaIndex (0,2,4),true,(78637/200000)⟩, ⟨areaIndex (0,1,4),true,(327677/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(141677/1000000)⟩, ⟨areaIndex (2,4,8),true,(15337/125000)⟩, ⟨areaIndex (1,4,7),true,(10017/50000)⟩,
   ⟨areaIndex (0,3,7),true,(7893/62500)⟩, ⟨areaIndex (0,2,7),true,(141371/1000000)⟩, ⟨areaIndex (0,5,7),true,(151433/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(2509/20000)⟩, ⟨areaIndex (0,2,9),true,(116189/1000000)⟩, ⟨areaIndex (2,5,8),true,(61321/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 18,[5, 169, 9],⟨areaIndex (1,4,9),true,(41879/100000)⟩⟩, .regular ⟨.polynomial 19,[5, 12, 151],⟨areaIndex (2,4,5),true,(169169/500000)⟩⟩,
   .regular ⟨.polynomial 22,[25],⟨areaIndex (1,2,5),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 23,[31],⟨areaIndex (3,4,5),false,(59639/200000)⟩⟩,
   .regular ⟨.polynomial 42,[24],⟨areaIndex (2,4,5),false,(171589/250000)⟩⟩, .regular ⟨.polynomial 42,[3],⟨areaIndex (2,3,4),false,(330831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[150, 178, 189, 9, 21, 145],⟨areaIndex (0,8,9),false,(628983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[151, 179, 190, 10, 14, 54, 170],⟨areaIndex (2,7,8),true,(2569/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[152, 180, 191, 11, 37, 7],⟨areaIndex (4,8,9),true,(149737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[149, 161, 188, 15, 201, 32, 185],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[149, 1, 34, 193, 152, 142],⟨areaIndex (2,8,9),false,(289693/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 157, 190, 54, 40, 2],⟨areaIndex (4,7,9),true,(125669/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(125669/1000000)⟩, ⟨areaIndex (2,8,9),false,(289693/500000)⟩, ⟨areaIndex (1,2,7),true,(117879/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(149737/1000000)⟩, ⟨areaIndex (2,7,8),true,(2569/25000)⟩, ⟨areaIndex (0,8,9),false,(628983/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(330831/500000)⟩, ⟨areaIndex (2,4,5),false,(171589/250000)⟩, ⟨areaIndex (3,4,5),false,(59639/200000)⟩,
   ⟨areaIndex (1,2,5),true,(75893/250000)⟩, ⟨areaIndex (2,4,5),true,(169169/500000)⟩, ⟨areaIndex (1,4,9),true,(41879/100000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[149, 164, 181, 186, 15, 196, 36],⟨areaIndex (0,7,8),true,(128399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[150, 165, 182, 187, 185, 169, 4],⟨areaIndex (4,7,8),true,(20099/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[150, 164, 48, 186, 188, 49, 31],⟨areaIndex (3,7,8),true,(24429/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 50, 178, 180, 207, 45, 17],⟨areaIndex (0,1,7),true,(69827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 51, 179, 181, 13, 191, 38],⟨areaIndex (1,5,7),true,(69791/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 52, 180, 182, 45, 15],⟨areaIndex (2,5,7),true,(146197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 53, 181, 183, 125, 176],⟨areaIndex (3,5,7),false,(319481/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 54, 182, 184, 14, 15],⟨areaIndex (4,5,7),false,(16729/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 166, 179, 12, 40, 176, 175],⟨areaIndex (3,4,7),true,(4013/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 169, 6, 174, 196, 4],⟨areaIndex (1,5,8),true,(139001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 170, 7, 175, 50, 4],⟨areaIndex (2,5,8),true,(4937/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 171, 9, 173, 25, 212, 7],⟨areaIndex (0,1,8),true,(70937/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(70937/500000)⟩, ⟨areaIndex (2,5,8),true,(4937/40000)⟩, ⟨areaIndex (1,5,8),true,(139001/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(4013/31250)⟩, ⟨areaIndex (4,5,7),false,(16729/31250)⟩, ⟨areaIndex (3,5,7),false,(319481/500000)⟩,
   ⟨areaIndex (2,5,7),true,(146197/1000000)⟩, ⟨areaIndex (1,5,7),true,(69791/200000)⟩, ⟨areaIndex (0,1,7),true,(69827/500000)⟩,
   ⟨areaIndex (3,7,8),true,(24429/200000)⟩, ⟨areaIndex (4,7,8),true,(20099/200000)⟩, ⟨areaIndex (0,7,8),true,(128399/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 172, 10, 174, 25, 36, 31],⟨areaIndex (0,2,8),true,(23359/125000)⟩⟩, .regular ⟨.polynomial 25,[11, 171],⟨areaIndex (0,4,9),true,(140069/200000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 174],⟨areaIndex (2,3,5),true,(70261/100000)⟩⟩, .regular ⟨.polynomial 27,[3, 210, 199],⟨areaIndex (0,1,4),true,(163937/500000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 211, 32],⟨areaIndex (0,2,4),true,(50321/125000)⟩⟩, .regular ⟨.polynomial 29,[16, 208, 175],⟨areaIndex (0,8,9),true,(314399/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[20, 204, 195],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 31,[203, 9, 181],⟨areaIndex (1,4,5),true,(325001/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[37, 201, 20],⟨areaIndex (1,4,9),true,(419009/1000000)⟩⟩, .regular ⟨.polynomial 33,[198, 196, 12],⟨areaIndex (2,3,4),true,(19651/62500)⟩⟩,
   .regular ⟨.polynomial 34,[38, 11, 184],⟨areaIndex (2,4,5),true,(339121/1000000)⟩⟩, .regular ⟨.polynomial 35,[198, 194, 23],⟨areaIndex (2,4,9),true,(311669/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(311669/1000000)⟩, ⟨areaIndex (2,4,5),true,(339121/1000000)⟩, ⟨areaIndex (2,3,4),true,(19651/62500)⟩,
   ⟨areaIndex (1,4,9),true,(419009/1000000)⟩, ⟨areaIndex (1,4,5),true,(325001/1000000)⟩, ⟨areaIndex (1,2,3),true,(303879/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(314399/1000000)⟩, ⟨areaIndex (0,2,4),true,(50321/125000)⟩, ⟨areaIndex (0,1,4),true,(163937/500000)⟩,
   ⟨areaIndex (2,3,5),true,(70261/100000)⟩, ⟨areaIndex (0,4,9),true,(140069/200000)⟩, ⟨areaIndex (0,2,8),true,(23359/125000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[189, 21, 184],⟨areaIndex (3,5,7),true,(61629/200000)⟩⟩, .regular ⟨.polynomial 37,[187, 23, 185],⟨areaIndex (4,5,7),true,(57299/200000)⟩⟩,
   .regular ⟨.polynomial 2,[230, 12, 10, 48, 181],⟨areaIndex (0,1,9),true,(23533/200000)⟩⟩, .regular ⟨.polynomial 4,[12, 202, 204, 4, 33],⟨areaIndex (2,5,7),true,(7321/50000)⟩⟩,
   .regular ⟨.polynomial 5,[223, 7, 14, 212, 184],⟨areaIndex (4,8,9),true,(29957/200000)⟩⟩, .regular ⟨.polynomial 38,[230, 14, 226, 38, 179],⟨areaIndex (0,2,5),true,(18941/125000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 190, 2, 195, 23],⟨areaIndex (2,5,8),true,(4943/40000)⟩⟩, .regular ⟨.polynomial 8,[4, 7, 17, 219, 178],⟨areaIndex (0,2,9),true,(116637/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 190, 223, 3, 37],⟨areaIndex (4,7,9),true,(62849/500000)⟩⟩, .regular ⟨.polynomial 44,[192, 16, 224, 10, 45, 208, 177],⟨areaIndex (0,5,7),true,(3849/25000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 205, 20, 36, 7, 209, 181],⟨areaIndex (0,2,7),true,(17757/125000)⟩⟩, .regular ⟨.polynomial 12,[19, 199, 21, 221, 8, 26, 182],⟨areaIndex (0,3,7),true,(31717/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(31717/250000)⟩, ⟨areaIndex (0,2,7),true,(17757/125000)⟩, ⟨areaIndex (0,5,7),true,(3849/25000)⟩,
   ⟨areaIndex (4,7,9),true,(62849/500000)⟩, ⟨areaIndex (0,2,9),true,(116637/1000000)⟩, ⟨areaIndex (2,5,8),true,(4943/40000)⟩,
   ⟨areaIndex (0,2,5),true,(18941/125000)⟩, ⟨areaIndex (4,8,9),true,(29957/200000)⟩, ⟨areaIndex (2,5,7),true,(7321/50000)⟩,
   ⟨areaIndex (0,1,9),true,(23533/200000)⟩, ⟨areaIndex (4,5,7),true,(57299/200000)⟩, ⟨areaIndex (3,5,7),true,(61629/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 13,[17, 10, 223, 211, 45, 27, 155],⟨areaIndex (1,4,7),true,(20111/100000)⟩⟩, .regular ⟨.polynomial 14,[18, 199, 22, 221, 46, 205, 187],⟨areaIndex (2,4,8),true,(24609/200000)⟩⟩,
   .regular ⟨.polynomial 45,[22, 198, 222, 4, 233, 33, 30],⟨areaIndex (0,1,8),true,(144329/1000000)⟩⟩, .regular ⟨.polynomial 15,[0, 234, 223],⟨areaIndex (0,1,4),true,(330329/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[27, 235, 2],⟨areaIndex (0,2,4),true,(402917/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 232, 200],⟨areaIndex (0,5,9),true,(8499/25000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 223, 9],⟨areaIndex (1,4,9),true,(13119/31250)⟩⟩, .regular ⟨.polynomial 19,[5, 12, 205],⟨areaIndex (2,4,5),true,(16981/50000)⟩⟩,
   .regular ⟨.polynomial 22,[25],⟨areaIndex (1,2,5),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 23,[30],⟨areaIndex (3,4,5),false,(29739/100000)⟩⟩,
   .regular ⟨.polynomial 42,[24],⟨areaIndex (2,4,5),false,(42849/62500)⟩⟩, .regular ⟨.polynomial 42,[3],⟨areaIndex (2,3,4),false,(33019/50000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(33019/50000)⟩, ⟨areaIndex (2,4,5),false,(42849/62500)⟩, ⟨areaIndex (3,4,5),false,(29739/100000)⟩,
   ⟨areaIndex (1,2,5),true,(303879/1000000)⟩, ⟨areaIndex (2,4,5),true,(16981/50000)⟩, ⟨areaIndex (1,4,9),true,(13119/31250)⟩,
   ⟨areaIndex (0,5,9),true,(8499/25000)⟩, ⟨areaIndex (0,2,4),true,(402917/1000000)⟩, ⟨areaIndex (0,1,4),true,(330329/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(144329/1000000)⟩, ⟨areaIndex (2,4,8),true,(24609/200000)⟩, ⟨areaIndex (1,4,7),true,(20111/100000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[204, 232, 243, 9, 21, 199],⟨areaIndex (0,8,9),false,(314421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[205, 233, 244, 10, 14, 51, 224],⟨areaIndex (2,7,8),true,(102893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[206, 234, 245, 11, 36, 7],⟨areaIndex (4,8,9),true,(37473/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[203, 215, 242, 15, 255, 32, 239],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[203, 1, 34, 247, 206, 196],⟨areaIndex (2,8,9),false,(289691/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 211, 244, 52, 39, 2],⟨areaIndex (4,7,9),true,(62871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[203, 218, 235, 240, 15, 250, 36],⟨areaIndex (0,7,8),true,(129031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[204, 219, 236, 241, 239, 223, 4],⟨areaIndex (4,7,8),true,(25129/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[204, 218, 46, 240, 242, 47, 31],⟨areaIndex (3,7,8),true,(61237/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 48, 232, 234, 12, 244, 37],⟨areaIndex (1,5,7),true,(349409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 49, 233, 235, 43, 14],⟨areaIndex (2,5,7),true,(5871/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 50, 234, 236, 178, 229],⟨areaIndex (3,5,7),false,(638441/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(638441/1000000)⟩, ⟨areaIndex (2,5,7),true,(5871/40000)⟩, ⟨areaIndex (1,5,7),true,(349409/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(61237/500000)⟩, ⟨areaIndex (4,7,8),true,(25129/250000)⟩, ⟨areaIndex (0,7,8),true,(129031/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(62871/500000)⟩, ⟨areaIndex (2,8,9),false,(289691/500000)⟩, ⟨areaIndex (1,2,7),true,(23583/200000)⟩,
   ⟨areaIndex (4,8,9),true,(37473/250000)⟩, ⟨areaIndex (2,7,8),true,(102893/1000000)⟩, ⟨areaIndex (0,8,9),false,(314421/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 51, 235, 237, 13, 14],⟨areaIndex (4,5,7),false,(267183/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 219, 232, 11, 39, 229, 228],⟨areaIndex (3,4,7),true,(6427/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 222, 5, 227, 249, 4],⟨areaIndex (1,5,8),true,(6959/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 223, 6, 228, 48, 4],⟨areaIndex (2,5,8),true,(123727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 224, 8, 226, 23, 34, 29],⟨areaIndex (0,2,8),true,(189237/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 223],⟨areaIndex (0,4,9),true,(350183/500000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 226],⟨areaIndex (2,3,5),true,(702743/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 262, 29],⟨areaIndex (0,2,4),true,(202641/500000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 259, 226],⟨areaIndex (0,8,9),true,(315031/1000000)⟩⟩, .regular ⟨.polynomial 30,[17, 255, 246],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩,
   .regular ⟨.polynomial 31,[254, 7, 232],⟨areaIndex (1,4,5),true,(16259/50000)⟩⟩, .regular ⟨.polynomial 32,[34, 252, 17],⟨areaIndex (1,4,9),true,(104963/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(104963/250000)⟩, ⟨areaIndex (1,4,5),true,(16259/50000)⟩, ⟨areaIndex (1,2,3),true,(60783/200000)⟩,
   ⟨areaIndex (0,8,9),true,(315031/1000000)⟩, ⟨areaIndex (0,2,4),true,(202641/500000)⟩, ⟨areaIndex (2,3,5),true,(702743/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(350183/500000)⟩, ⟨areaIndex (0,2,8),true,(189237/1000000)⟩, ⟨areaIndex (2,5,8),true,(123727/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(6959/50000)⟩, ⟨areaIndex (3,4,7),true,(6427/50000)⟩, ⟨areaIndex (4,5,7),false,(267183/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 33,[249, 247, 10],⟨areaIndex (2,3,4),true,(15727/50000)⟩⟩, .regular ⟨.polynomial 34,[35, 9, 235],⟨areaIndex (2,4,5),true,(84943/250000)⟩⟩,
   .regular ⟨.polynomial 35,[249, 245, 20],⟨areaIndex (2,4,9),true,(155871/500000)⟩⟩, .regular ⟨.polynomial 36,[240, 18, 235],⟨areaIndex (3,5,7),true,(154237/500000)⟩⟩,
   .regular ⟨.polynomial 37,[238, 20, 236],⟨areaIndex (4,5,7),true,(71629/250000)⟩⟩, .regular ⟨.polynomial 2,[281, 11, 37, 45, 232],⟨areaIndex (0,1,9),true,(118161/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 253, 255, 4, 30],⟨areaIndex (2,5,7),true,(29363/200000)⟩⟩, .regular ⟨.polynomial 5,[274, 7, 13, 263, 235],⟨areaIndex (4,8,9),true,(149901/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[281, 13, 277, 35, 230],⟨areaIndex (0,2,5),true,(151627/1000000)⟩⟩, .regular ⟨.polynomial 6,[14, 241, 2, 246, 21],⟨areaIndex (2,5,8),true,(15469/125000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 7, 16, 270, 229],⟨areaIndex (0,2,9),true,(58413/500000)⟩⟩, .regular ⟨.polynomial 9,[17, 241, 274, 3, 34],⟨areaIndex (4,7,9),true,(62873/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(62873/500000)⟩, ⟨areaIndex (0,2,9),true,(58413/500000)⟩, ⟨areaIndex (2,5,8),true,(15469/125000)⟩,
   ⟨areaIndex (0,2,5),true,(151627/1000000)⟩, ⟨areaIndex (4,8,9),true,(149901/1000000)⟩, ⟨areaIndex (2,5,7),true,(29363/200000)⟩,
   ⟨areaIndex (0,1,9),true,(118161/1000000)⟩, ⟨areaIndex (4,5,7),true,(71629/250000)⟩, ⟨areaIndex (3,5,7),true,(154237/500000)⟩,
   ⟨areaIndex (2,4,9),true,(155871/500000)⟩, ⟨areaIndex (2,4,5),true,(84943/250000)⟩, ⟨areaIndex (2,3,4),true,(15727/50000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 44,[243, 16, 275, 10, 42, 259, 228],⟨areaIndex (0,5,7),true,(387/2500)⟩⟩, .regular ⟨.polynomial 40,[45, 256, 19, 33, 7, 260, 232],⟨areaIndex (0,2,7),true,(71201/500000)⟩⟩,
   .regular ⟨.polynomial 12,[46, 250, 20, 272, 8, 24, 233],⟨areaIndex (0,3,7),true,(127221/1000000)⟩⟩, .regular ⟨.polynomial 13,[17, 10, 274, 262, 42, 25, 206],⟨areaIndex (1,4,7),true,(201213/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 250, 21, 272, 43, 256, 238],⟨areaIndex (2,4,8),true,(123089/1000000)⟩⟩, .regular ⟨.polynomial 45,[49, 249, 273, 4, 284, 31, 28],⟨areaIndex (0,1,8),true,(145241/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[0, 285, 274],⟨areaIndex (0,1,4),true,(331241/1000000)⟩⟩, .regular ⟨.polynomial 41,[26, 286, 2],⟨areaIndex (0,2,4),true,(202663/500000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 283, 251],⟨areaIndex (0,5,9),true,(213/625)⟩⟩, .regular ⟨.polynomial 18,[5, 274, 9],⟨areaIndex (1,4,9),true,(419959/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 12, 256],⟨areaIndex (2,4,5),true,(339841/1000000)⟩⟩, .regular ⟨.polynomial 22,[25],⟨areaIndex (1,2,5),true,(60783/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(60783/200000)⟩, ⟨areaIndex (2,4,5),true,(339841/1000000)⟩, ⟨areaIndex (1,4,9),true,(419959/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(213/625)⟩, ⟨areaIndex (0,2,4),true,(202663/500000)⟩, ⟨areaIndex (0,1,4),true,(331241/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(145241/1000000)⟩, ⟨areaIndex (2,4,8),true,(123089/1000000)⟩, ⟨areaIndex (1,4,7),true,(201213/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(127221/1000000)⟩, ⟨areaIndex (0,2,7),true,(71201/500000)⟩, ⟨areaIndex (0,5,7),true,(387/2500)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 23,[29],⟨areaIndex (3,4,5),false,(297257/1000000)⟩⟩, .regular ⟨.polynomial 42,[24],⟨areaIndex (2,4,5),false,(34273/50000)⟩⟩,
   .regular ⟨.polynomial 42,[3],⟨areaIndex (2,3,4),false,(660159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[255, 283, 294, 9, 21, 250],⟨areaIndex (0,8,9),false,(78597/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[256, 284, 295, 10, 14, 48, 275],⟨areaIndex (2,7,8),true,(3217/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[257, 285, 296, 11, 35, 7],⟨areaIndex (4,8,9),true,(29983/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[254, 266, 293, 15, 306, 32, 290],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 261, 294, 48, 37, 1],⟨areaIndex (4,7,9),true,(62881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[253, 268, 285, 290, 14, 300, 35],⟨areaIndex (0,7,8),true,(25847/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[254, 269, 286, 291, 289, 273, 3],⟨areaIndex (4,7,8),true,(100519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[254, 268, 43, 290, 292, 44, 30],⟨areaIndex (3,7,8),true,(61269/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 45, 282, 284, 11, 294, 36],⟨areaIndex (1,5,7),true,(13979/40000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(13979/40000)⟩, ⟨areaIndex (3,7,8),true,(61269/500000)⟩, ⟨areaIndex (4,7,8),true,(100519/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(25847/200000)⟩, ⟨areaIndex (4,7,9),true,(62881/500000)⟩, ⟨areaIndex (1,2,7),true,(117919/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(29983/200000)⟩, ⟨areaIndex (2,7,8),true,(3217/31250)⟩, ⟨areaIndex (0,8,9),false,(78597/125000)⟩,
   ⟨areaIndex (2,3,4),false,(660159/1000000)⟩, ⟨areaIndex (2,4,5),false,(34273/50000)⟩, ⟨areaIndex (3,4,5),false,(297257/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 46, 283, 285, 41, 13],⟨areaIndex (2,5,7),true,(73437/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 47, 284, 286, 228, 279],⟨areaIndex (3,5,7),false,(39897/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 48, 285, 287, 12, 13],⟨areaIndex (4,5,7),false,(8347/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[58, 269, 282, 10, 38, 279, 278],⟨areaIndex (3,4,7),true,(1607/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 272, 5, 277, 299, 4],⟨areaIndex (1,5,8),true,(139209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 273, 6, 278, 46, 4],⟨areaIndex (2,5,8),true,(61889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 274, 8, 276, 22, 33, 28],⟨areaIndex (0,2,8),true,(18991/100000)⟩⟩, .regular ⟨.polynomial 25,[9, 273],⟨areaIndex (0,4,9),true,(700369/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 276],⟨areaIndex (2,3,5),true,(351397/500000)⟩⟩, .regular ⟨.polynomial 43,[2, 312, 28],⟨areaIndex (0,2,4),true,(405999/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 309, 276],⟨areaIndex (0,8,9),true,(63047/200000)⟩⟩, .regular ⟨.polynomial 30,[16, 305, 296],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(303919/1000000)⟩, ⟨areaIndex (0,8,9),true,(63047/200000)⟩, ⟨areaIndex (0,2,4),true,(405999/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(351397/500000)⟩, ⟨areaIndex (0,4,9),true,(700369/1000000)⟩, ⟨areaIndex (0,2,8),true,(18991/100000)⟩,
   ⟨areaIndex (2,5,8),true,(61889/500000)⟩, ⟨areaIndex (1,5,8),true,(139209/1000000)⟩, ⟨areaIndex (3,4,7),true,(1607/12500)⟩,
   ⟨areaIndex (4,5,7),false,(8347/15625)⟩, ⟨areaIndex (3,5,7),false,(39897/62500)⟩, ⟨areaIndex (2,5,7),true,(73437/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[304, 7, 282],⟨areaIndex (1,4,5),true,(325209/1000000)⟩⟩, .regular ⟨.polynomial 33,[298, 296, 9],⟨areaIndex (2,3,4),true,(983/3125)⟩⟩,
   .regular ⟨.polynomial 34,[33, 8, 284],⟨areaIndex (2,4,5),true,(339867/1000000)⟩⟩, .regular ⟨.polynomial 35,[298, 294, 19],⟨areaIndex (2,4,9),true,(155881/500000)⟩⟩,
   .regular ⟨.polynomial 36,[289, 17, 284],⟨areaIndex (3,5,7),true,(154269/500000)⟩⟩, .regular ⟨.polynomial 37,[287, 19, 285],⟨areaIndex (4,5,7),true,(286519/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[330, 10, 35, 43, 281],⟨areaIndex (0,1,9),true,(59177/500000)⟩⟩, .regular ⟨.polynomial 4,[10, 302, 304, 4, 28],⟨areaIndex (2,5,7),true,(29377/200000)⟩⟩,
   .regular ⟨.polynomial 38,[329, 11, 325, 32, 278],⟨areaIndex (0,2,5),true,(75821/500000)⟩⟩, .regular ⟨.polynomial 6,[12, 289, 1, 294, 19],⟨areaIndex (2,5,8),true,(123787/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 6, 14, 318, 277],⟨areaIndex (0,2,9),true,(58449/500000)⟩⟩, .regular ⟨.polynomial 44,[290, 13, 322, 8, 38, 306, 275],⟨areaIndex (0,5,7),true,(38759/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(38759/250000)⟩, ⟨areaIndex (0,2,9),true,(58449/500000)⟩, ⟨areaIndex (2,5,8),true,(123787/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(75821/500000)⟩, ⟨areaIndex (2,5,7),true,(29377/200000)⟩, ⟨areaIndex (0,1,9),true,(59177/500000)⟩,
   ⟨areaIndex (4,5,7),true,(286519/1000000)⟩, ⟨areaIndex (3,5,7),true,(154269/500000)⟩, ⟨areaIndex (2,4,9),true,(155881/500000)⟩,
   ⟨areaIndex (2,4,5),true,(339867/1000000)⟩, ⟨areaIndex (2,3,4),true,(983/3125)⟩, ⟨areaIndex (1,4,5),true,(325209/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 40,[41, 303, 16, 29, 5, 307, 279],⟨areaIndex (0,2,7),true,(142523/1000000)⟩⟩, .regular ⟨.polynomial 12,[42, 297, 17, 319, 6, 21, 280],⟨areaIndex (0,3,7),true,(2547/20000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 8, 321, 309, 38, 22, 253],⟨areaIndex (1,4,7),true,(201227/1000000)⟩⟩, .regular ⟨.polynomial 14,[15, 297, 18, 319, 39, 303, 285],⟨areaIndex (2,4,8),true,(61549/500000)⟩⟩,
   .regular ⟨.polynomial 45,[45, 296, 320, 4, 331, 28, 25],⟨areaIndex (0,1,8),true,(29099/200000)⟩⟩, .regular ⟨.polynomial 15,[0, 332, 321],⟨areaIndex (0,1,4),true,(66299/200000)⟩⟩,
   .regular ⟨.polynomial 41,[23, 333, 2],⟨areaIndex (0,2,4),true,(50751/125000)⟩⟩, .regular ⟨.polynomial 16,[7, 330, 298],⟨areaIndex (0,5,9),true,(85259/250000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 321, 36],⟨areaIndex (1,4,9),true,(419989/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 11, 303],⟨areaIndex (2,4,5),true,(67977/200000)⟩⟩,
   .regular ⟨.polynomial 22,[22],⟨areaIndex (1,2,5),true,(303919/1000000)⟩⟩, .regular ⟨.polynomial 23,[26],⟨areaIndex (3,4,5),false,(148603/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(148603/500000)⟩, ⟨areaIndex (1,2,5),true,(303919/1000000)⟩, ⟨areaIndex (2,4,5),true,(67977/200000)⟩,
   ⟨areaIndex (1,4,9),true,(419989/1000000)⟩, ⟨areaIndex (0,5,9),true,(85259/250000)⟩, ⟨areaIndex (0,2,4),true,(50751/125000)⟩,
   ⟨areaIndex (0,1,4),true,(66299/200000)⟩, ⟨areaIndex (0,1,8),true,(29099/200000)⟩, ⟨areaIndex (2,4,8),true,(61549/500000)⟩,
   ⟨areaIndex (1,4,7),true,(201227/1000000)⟩, ⟨areaIndex (0,3,7),true,(2547/20000)⟩, ⟨areaIndex (0,2,7),true,(142523/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 42,[22],⟨areaIndex (2,4,5),false,(2142/3125)⟩⟩, .regular ⟨.polynomial 42,[3],⟨areaIndex (2,3,4),false,(132023/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[302, 330, 341, 9, 19, 297],⟨areaIndex (0,8,9),false,(503/800)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[303, 331, 342, 10, 14, 44, 322],⟨areaIndex (2,7,8),true,(102961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[304, 332, 343, 11, 32, 7],⟨areaIndex (4,8,9),true,(937/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[301, 313, 340, 15, 353, 29, 337],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 308, 341, 45, 34, 1],⟨areaIndex (4,7,9),true,(15721/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[300, 315, 332, 337, 14, 347, 32],⟨areaIndex (0,7,8),true,(25859/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[300, 314, 39, 336, 338, 40, 27],⟨areaIndex (3,7,8),true,(2451/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 41, 328, 330, 10, 340, 32],⟨areaIndex (1,5,7),true,(69897/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 42, 329, 331, 37, 12],⟨areaIndex (2,5,7),true,(146897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 43, 330, 332, 274, 325],⟨areaIndex (3,5,7),false,(319167/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(319167/500000)⟩, ⟨areaIndex (2,5,7),true,(146897/1000000)⟩, ⟨areaIndex (1,5,7),true,(69897/200000)⟩,
   ⟨areaIndex (3,7,8),true,(2451/20000)⟩, ⟨areaIndex (0,7,8),true,(25859/200000)⟩, ⟨areaIndex (4,7,9),true,(15721/125000)⟩,
   ⟨areaIndex (1,2,7),true,(737/6250)⟩, ⟨areaIndex (4,8,9),true,(937/6250)⟩, ⟨areaIndex (2,7,8),true,(102961/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(503/800)⟩, ⟨areaIndex (2,3,4),false,(132023/200000)⟩, ⟨areaIndex (2,4,5),false,(2142/3125)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 44, 331, 333, 11, 12],⟨areaIndex (4,5,7),false,(16693/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[104, 315, 328, 9, 35, 325, 324],⟨areaIndex (3,4,7),true,(128563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 318, 5, 323, 345, 4],⟨areaIndex (1,5,8),true,(27843/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 319, 6, 324, 42, 4],⟨areaIndex (2,5,8),true,(7737/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 320, 54, 322, 21, 31, 27],⟨areaIndex (0,2,8),true,(190111/1000000)⟩⟩, .regular ⟨.polynomial 26,[13, 321],⟨areaIndex (2,3,5),true,(702811/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 357, 26],⟨areaIndex (0,2,4),true,(406209/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 354, 321],⟨areaIndex (0,8,9),true,(63059/200000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 350, 341],⟨areaIndex (1,2,3),true,(3799/12500)⟩⟩, .regular ⟨.polynomial 31,[349, 6, 327],⟨areaIndex (1,4,5),true,(65043/200000)⟩⟩,
   .regular ⟨.polynomial 33,[343, 341, 8],⟨areaIndex (2,3,4),true,(314563/1000000)⟩⟩, .regular ⟨.polynomial 34,[31, 7, 329],⟨areaIndex (2,4,5),true,(33989/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(33989/100000)⟩, ⟨areaIndex (2,3,4),true,(314563/1000000)⟩, ⟨areaIndex (1,4,5),true,(65043/200000)⟩,
   ⟨areaIndex (1,2,3),true,(3799/12500)⟩, ⟨areaIndex (0,8,9),true,(63059/200000)⟩, ⟨areaIndex (0,2,4),true,(406209/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(702811/1000000)⟩, ⟨areaIndex (0,2,8),true,(190111/1000000)⟩, ⟨areaIndex (2,5,8),true,(7737/62500)⟩,
   ⟨areaIndex (1,5,8),true,(27843/200000)⟩, ⟨areaIndex (3,4,7),true,(128563/1000000)⟩, ⟨areaIndex (4,5,7),false,(16693/31250)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 35,[343, 339, 17],⟨areaIndex (2,4,9),true,(38971/125000)⟩⟩, .regular ⟨.polynomial 36,[334, 16, 329],⟨areaIndex (3,5,7),true,(6171/20000)⟩⟩,
   .regular ⟨.polynomial 2,[374, 54, 32, 39, 325],⟨areaIndex (0,1,9),true,(23683/200000)⟩⟩, .regular ⟨.polynomial 4,[9, 346, 348, 3, 25],⟨areaIndex (2,5,7),true,(1469/10000)⟩⟩,
   .regular ⟨.polynomial 38,[373, 10, 369, 29, 322],⟨areaIndex (0,2,5),true,(30329/200000)⟩⟩, .regular ⟨.polynomial 6,[11, 333, 1, 338, 17],⟨areaIndex (2,5,8),true,(24759/200000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 5, 58, 362, 321],⟨areaIndex (0,2,9),true,(2923/25000)⟩⟩, .regular ⟨.polynomial 44,[334, 12, 366, 7, 35, 350, 319],⟨areaIndex (0,5,7),true,(155103/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[38, 347, 60, 26, 5, 351, 323],⟨areaIndex (0,2,7),true,(142557/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 51, 364, 352, 34, 19, 296],⟨areaIndex (1,4,7),true,(201229/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 340, 16, 362, 35, 346, 328],⟨areaIndex (2,4,8),true,(1231/10000)⟩⟩, .regular ⟨.polynomial 45,[41, 339, 363, 3, 374, 25, 22],⟨areaIndex (0,1,8),true,(145561/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(145561/1000000)⟩, ⟨areaIndex (2,4,8),true,(1231/10000)⟩, ⟨areaIndex (1,4,7),true,(201229/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(142557/1000000)⟩, ⟨areaIndex (0,5,7),true,(155103/1000000)⟩, ⟨areaIndex (0,2,9),true,(2923/25000)⟩,
   ⟨areaIndex (2,5,8),true,(24759/200000)⟩, ⟨areaIndex (0,2,5),true,(30329/200000)⟩, ⟨areaIndex (2,5,7),true,(1469/10000)⟩,
   ⟨areaIndex (0,1,9),true,(23683/200000)⟩, ⟨areaIndex (3,5,7),true,(6171/20000)⟩, ⟨areaIndex (2,4,9),true,(38971/125000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 15,[0, 375, 364],⟨areaIndex (0,1,4),true,(331561/1000000)⟩⟩, .regular ⟨.polynomial 41,[20, 376, 2],⟨areaIndex (0,2,4),true,(406211/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 373, 341],⟨areaIndex (0,5,9),true,(341103/1000000)⟩⟩, .regular ⟨.polynomial 18,[5, 364, 32],⟨areaIndex (1,4,9),true,(419997/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 10, 346],⟨areaIndex (2,4,5),true,(67979/200000)⟩⟩, .regular ⟨.polynomial 22,[20],⟨areaIndex (1,2,5),true,(3799/12500)⟩⟩,
   .regular ⟨.polynomial 23,[24],⟨areaIndex (3,4,5),false,(297189/1000000)⟩⟩, .regular ⟨.polynomial 42,[20],⟨areaIndex (2,4,5),false,(685437/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[3],⟨areaIndex (2,3,4),false,(132021/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[345, 373, 384, 9, 18, 340],⟨areaIndex (0,8,9),false,(314371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[346, 374, 385, 10, 13, 40, 365],⟨areaIndex (2,7,8),true,(51483/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[347, 375, 386, 11, 75, 7],⟨areaIndex (4,8,9),true,(149921/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(149921/1000000)⟩, ⟨areaIndex (2,7,8),true,(51483/500000)⟩, ⟨areaIndex (0,8,9),false,(314371/500000)⟩,
   ⟨areaIndex (2,3,4),false,(132021/200000)⟩, ⟨areaIndex (2,4,5),false,(685437/1000000)⟩, ⟨areaIndex (3,4,5),false,(297189/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(3799/12500)⟩, ⟨areaIndex (2,4,5),true,(67979/200000)⟩, ⟨areaIndex (1,4,9),true,(419997/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(341103/1000000)⟩, ⟨areaIndex (0,2,4),true,(406211/1000000)⟩, ⟨areaIndex (0,1,4),true,(331561/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 350, 383, 40, 76, 0],⟨areaIndex (4,7,9),true,(12577/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[342, 357, 374, 379, 13, 389, 29],⟨areaIndex (0,7,8),true,(4041/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[343, 358, 375, 380, 378, 362, 2],⟨areaIndex (4,7,8),true,(2513/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[343, 357, 36, 379, 381, 37, 25],⟨areaIndex (3,7,8),true,(15319/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 38, 371, 373, 10, 383, 30],⟨areaIndex (1,5,7),true,(349487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 39, 372, 374, 35, 12],⟨areaIndex (2,5,7),true,(146903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 40, 373, 375, 317, 368],⟨areaIndex (3,5,7),false,(63833/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 41, 374, 376, 11, 12],⟨areaIndex (4,5,7),false,(53417/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[147, 358, 371, 9, 33, 368, 367],⟨areaIndex (3,4,7),true,(32141/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 361, 5, 366, 388, 4],⟨areaIndex (1,5,8),true,(8701/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 362, 6, 367, 40, 4],⟨areaIndex (2,5,8),true,(123797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 363, 8, 365, 21, 30, 26],⟨areaIndex (0,2,8),true,(190169/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(190169/1000000)⟩, ⟨areaIndex (2,5,8),true,(123797/1000000)⟩, ⟨areaIndex (1,5,8),true,(8701/62500)⟩,
   ⟨areaIndex (3,4,7),true,(32141/250000)⟩, ⟨areaIndex (4,5,7),false,(53417/100000)⟩, ⟨areaIndex (3,5,7),false,(63833/100000)⟩,
   ⟨areaIndex (2,5,7),true,(146903/1000000)⟩, ⟨areaIndex (1,5,7),true,(349487/1000000)⟩, ⟨areaIndex (3,7,8),true,(15319/125000)⟩,
   ⟨areaIndex (4,7,8),true,(2513/25000)⟩, ⟨areaIndex (0,7,8),true,(4041/31250)⟩, ⟨areaIndex (4,7,9),true,(12577/100000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 25,[9, 362],⟨areaIndex (0,4,9),true,(70037/100000)⟩⟩, .regular ⟨.polynomial 26,[14, 365],⟨areaIndex (2,3,5),true,(21963/31250)⟩⟩,
   .regular ⟨.polynomial 43,[2, 401, 27],⟨areaIndex (0,2,4),true,(406269/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 398, 365],⟨areaIndex (0,8,9),true,(19707/62500)⟩⟩,
   .regular ⟨.polynomial 31,[392, 6, 370],⟨areaIndex (1,4,5),true,(10163/31250)⟩⟩, .regular ⟨.polynomial 33,[386, 384, 8],⟨areaIndex (2,3,4),true,(78641/250000)⟩⟩,
   .regular ⟨.polynomial 34,[31, 7, 372],⟨areaIndex (2,4,5),true,(339897/1000000)⟩⟩, .regular ⟨.polynomial 35,[386, 382, 18],⟨areaIndex (2,4,9),true,(31177/100000)⟩⟩,
   .regular ⟨.polynomial 36,[377, 16, 372],⟨areaIndex (3,5,7),true,(38569/125000)⟩⟩, .regular ⟨.polynomial 2,[417, 8, 32, 38, 368],⟨areaIndex (0,1,9),true,(3701/31250)⟩⟩,
   .regular ⟨.polynomial 38,[415, 8, 411, 28, 364],⟨areaIndex (0,2,5),true,(75823/500000)⟩⟩, .regular ⟨.polynomial 8,[1, 3, 10, 403, 362],⟨areaIndex (0,2,9),true,(116927/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(116927/1000000)⟩, ⟨areaIndex (0,2,5),true,(75823/500000)⟩, ⟨areaIndex (0,1,9),true,(3701/31250)⟩,
   ⟨areaIndex (3,5,7),true,(38569/125000)⟩, ⟨areaIndex (2,4,9),true,(31177/100000)⟩, ⟨areaIndex (2,4,5),true,(339897/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(78641/250000)⟩, ⟨areaIndex (1,4,5),true,(10163/31250)⟩, ⟨areaIndex (0,8,9),true,(19707/62500)⟩,
   ⟨areaIndex (0,2,4),true,(406269/1000000)⟩, ⟨areaIndex (2,3,5),true,(21963/31250)⟩, ⟨areaIndex (0,4,9),true,(70037/100000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 44,[375, 9, 407, 5, 33, 391, 360],⟨areaIndex (0,5,7),true,(77561/500000)⟩⟩, .regular ⟨.polynomial 40,[36, 388, 12, 67, 3, 392, 364],⟨areaIndex (0,2,7),true,(71283/500000)⟩⟩,
   .regular ⟨.polynomial 14,[53, 380, 12, 402, 32, 386, 368],⟨areaIndex (2,4,8),true,(123101/1000000)⟩⟩, .regular ⟨.polynomial 45,[38, 379, 403, 2, 414, 22, 19],⟨areaIndex (0,1,8),true,(72789/500000)⟩⟩,
   .regular ⟨.polynomial 15,[0, 415, 404],⟨areaIndex (0,1,4),true,(165789/500000)⟩⟩, .regular ⟨.polynomial 41,[17, 416, 2],⟨areaIndex (0,2,4),true,(40627/100000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 413, 381],⟨areaIndex (0,5,9),true,(170561/500000)⟩⟩, .regular ⟨.polynomial 19,[4, 20, 385],⟨areaIndex (2,4,5),true,(169949/500000)⟩⟩,
   .regular ⟨.polynomial 23,[18],⟨areaIndex (3,4,5),false,(9287/31250)⟩⟩, .regular ⟨.polynomial 42,[15],⟨areaIndex (2,4,5),false,(171359/250000)⟩⟩,
   .regular ⟨.polynomial 42,[2],⟨areaIndex (2,3,4),false,(330051/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[376, 391, 408, 413, 7, 423, 19],⟨areaIndex (0,7,8),true,(32329/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(32329/250000)⟩, ⟨areaIndex (2,3,4),false,(330051/500000)⟩, ⟨areaIndex (2,4,5),false,(171359/250000)⟩,
   ⟨areaIndex (3,4,5),false,(9287/31250)⟩, ⟨areaIndex (2,4,5),true,(169949/500000)⟩, ⟨areaIndex (0,5,9),true,(170561/500000)⟩,
   ⟨areaIndex (0,2,4),true,(40627/100000)⟩, ⟨areaIndex (0,1,4),true,(165789/500000)⟩, ⟨areaIndex (0,1,8),true,(72789/500000)⟩,
   ⟨areaIndex (2,4,8),true,(123101/1000000)⟩, ⟨areaIndex (0,2,7),true,(71283/500000)⟩, ⟨areaIndex (0,5,7),true,(77561/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[376, 390, 26, 412, 63, 18, 22],⟨areaIndex (2,3,8),true,(349529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 28, 404, 406, 43, 416, 20],⟨areaIndex (1,5,7),true,(21843/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 29, 405, 407, 24, 6],⟨areaIndex (2,5,7),true,(29381/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 30, 406, 408, 350, 401],⟨areaIndex (3,5,7),false,(79791/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 31, 407, 409, 6, 7],⟨areaIndex (4,5,7),false,(534167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 393, 37, 398, 27, 2],⟨areaIndex (2,5,8),true,(61899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 394, 39, 396, 12, 19, 16],⟨areaIndex (0,2,8),true,(95093/500000)⟩⟩, .regular ⟨.polynomial 43,[0, 430, 16],⟨areaIndex (0,2,4),true,(406287/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 427, 394],⟨areaIndex (0,8,9),true,(78829/250000)⟩⟩, .regular ⟨.polynomial 34,[18, 3, 399],⟨areaIndex (2,4,5),true,(339899/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[442, 33, 17, 22, 393],⟨areaIndex (0,1,9),true,(118437/1000000)⟩⟩, .regular ⟨.polynomial 44,[398, 3, 430, 1, 16, 414, 383],⟨areaIndex (0,5,7),true,(155127/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(155127/1000000)⟩, ⟨areaIndex (0,1,9),true,(118437/1000000)⟩, ⟨areaIndex (2,4,5),true,(339899/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(78829/250000)⟩, ⟨areaIndex (0,2,4),true,(406287/1000000)⟩, ⟨areaIndex (0,2,8),true,(95093/500000)⟩,
   ⟨areaIndex (2,5,8),true,(61899/500000)⟩, ⟨areaIndex (4,5,7),false,(534167/1000000)⟩, ⟨areaIndex (3,5,7),false,(79791/125000)⟩,
   ⟨areaIndex (2,5,7),true,(29381/200000)⟩, ⟨areaIndex (1,5,7),true,(21843/62500)⟩, ⟨areaIndex (2,3,8),true,(349529/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 40,[19, 411, 35, 90, 1, 415, 387],⟨areaIndex (0,2,7),true,(142569/1000000)⟩⟩, .regular ⟨.polynomial 12,[20, 405, 36, 427, 2, 40, 388],⟨areaIndex (0,3,7),true,(127399/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[21, 402, 426, 2, 437, 12, 9],⟨areaIndex (0,1,8),true,(145583/1000000)⟩⟩, .regular ⟨.polynomial 15,[0, 438, 427],⟨areaIndex (0,1,4),true,(331583/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[2, 435, 408],⟨areaIndex (0,3,9),true,(313399/1000000)⟩⟩, .regular ⟨.polynomial 16,[5, 436, 404],⟨areaIndex (0,5,9),true,(341127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[395, 410, 427, 432, 3, 442, 9],⟨areaIndex (0,7,8),true,(129317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[14, 407, 52, 409, 11, 32, 6],⟨areaIndex (0,2,8),true,(190191/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 443, 29],⟨areaIndex (0,2,4),true,(101573/250000)⟩⟩, .regular ⟨.polynomial 29,[2, 440, 407],⟨areaIndex (0,8,9),true,(315317/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[409, 1, 441, 12, 4, 425, 394],⟨areaIndex (0,5,7),true,(155129/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 411, 435, 0, 446, 21, 18],⟨areaIndex (0,1,8),true,(9099/62500)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(9099/62500)⟩, ⟨areaIndex (0,5,7),true,(155129/1000000)⟩, ⟨areaIndex (0,8,9),true,(315317/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(101573/250000)⟩, ⟨areaIndex (0,2,8),true,(190191/1000000)⟩, ⟨areaIndex (0,7,8),true,(129317/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(341127/1000000)⟩, ⟨areaIndex (0,3,9),true,(313399/1000000)⟩, ⟨areaIndex (0,1,4),true,(331583/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(145583/1000000)⟩, ⟨areaIndex (0,3,7),true,(127399/1000000)⟩, ⟨areaIndex (0,2,7),true,(142569/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 15,[0, 447, 436],⟨areaIndex (0,1,4),true,(5181/15625)⟩⟩, .regular ⟨.polynomial 16,[2, 444, 412],⟨areaIndex (0,5,9),true,(341129/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[1],⟨areaIndex (1,3,4),false,(10444/15625)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(10444/15625)⟩, ⟨areaIndex (0,5,9),true,(341129/1000000)⟩, ⟨areaIndex (0,1,4),true,(5181/15625)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(313399/1000000)⟩, ⟨areaIndex (0,4,9),true,(70037/100000)⟩, ⟨areaIndex (0,5,9),true,(341129/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(315317/1000000)⟩, ⟨areaIndex (1,3,4),false,(10444/15625)⟩, ⟨areaIndex (2,3,4),true,(78641/250000)⟩,
   ⟨areaIndex (2,3,8),true,(349529/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(38569/125000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmppStage1
