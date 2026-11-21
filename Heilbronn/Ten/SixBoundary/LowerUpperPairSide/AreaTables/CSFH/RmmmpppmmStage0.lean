module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmmmpppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmpppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((201531/1000000),(7689/10000)), ((14559/125000),(201211/500000)), ((29609/50000),(881577/1000000)), ((324093/500000),(907/1000)), ((29609/50000),(881577/1000000)), ((324093/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((337413/1000000),(788577/1000000)), ((121551/1000000),(565851/1000000)), ((5689/40000),(143449/250000)), ((302503/1000000),(377571/500000)), ((749369/1000000),(1)), ((121551/1000000),(6603/12500))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(808757683/1000000000)⟩, ⟨areaIndex (2,8,9),false,(13641155991/25000000000)⟩, ⟨areaIndex (2,5,8),false,(116554120917/250000000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(47246363/50000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(138790047/200000000)⟩, ⟨areaIndex (0,3,9),false,(785449/1000000)⟩, ⟨areaIndex (0,2,9),false,(1565964903/2500000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,9),false,(4630436553/6250000000)⟩,
   ⟨areaIndex (0,1,8),false,(3434291583/7812500000)⟩, ⟨areaIndex (0,1,4),false,(1541688559/2000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(324093/500000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(30749619747/250000000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(9697774249/31250000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(1093542163/10000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (808757683/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (13641155991/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (116554120917/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (47246363/50000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (138790047/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (785449/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (1565964903/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (4630436553/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (3434291583/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1541688559/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (324093/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (30749619747/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (9697774249/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1093542163/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 2 1 3 4 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 2 4 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 3 2 4 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 3 2 5 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 9 2 3 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 9 2 4 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 4 0 3 5 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 0 5 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 5 0 3 4 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 5 1 3 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 7 0 2 4 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 0 2 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 8 9 0 2 4 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,3,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,1,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,2,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,2,4,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,4,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,5,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (4,5,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (4,5,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def terms37 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .fan (0,1,9) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,2,9) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,3,9) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (2,3,8) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,4,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (2,5,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 0 8 2 3 4 5

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 5 1 3 4 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 2 8 0 1 7 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 7 9 0 2 3 4

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 7 9 0 2 4 5

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,1,7,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (0,3,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (1,2,3,7)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (3,5,9) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (4,5,9) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨0,1,5,8,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 5 9 2 3 7 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 5 9 2 4 7 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 2 4 0 5 8 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 4 8 0 2 3 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (1,2,4) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 2 7 3 4 5 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 2 7 4 5 8 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (2,4,5) 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,2,4,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (0,2,8,9)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (0,4,8,9)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (0,2,3) 8

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (4,5,7) 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨2,1,4,5,8⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 2 7 0 4 8 9

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 5 9 0 2 4 8

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .affine (0,2,3,8)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (2,3,5,8)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (3,5,8,9)

def clause93 : Clause := [(relation93.index facts false).getD []]

def terms94 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause94 : Clause := [(terms94.index facts).getD []]

theorem clause94_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause94).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms94 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms94,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   clause37_holds S hbox hs,
   clause38_holds S hbox hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   clause94_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 58, 51],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 29, 27],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[67, 54, 66, 61, 15],⟨areaIndex (0,2,5),true,(94949/1000000)⟩⟩, .regular ⟨.polynomial 3,[63, 48, 60, 57, 10],⟨areaIndex (0,2,8),true,(57603/500000)⟩⟩,
   .regular ⟨.polynomial 4,[63, 34, 61, 38, 14],⟨areaIndex (2,4,9),true,(109563/1000000)⟩⟩, .regular ⟨.polynomial 5,[64, 28, 1, 33, 4],⟨areaIndex (0,2,7),true,(3381/31250)⟩⟩,
   .regular ⟨.polynomial 6,[35, 29, 34, 31, 5],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 7,[62, 38, 61, 40, 17],⟨areaIndex (3,5,8),true,(101599/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 23, 44, 0, 8],⟨areaIndex (1,5,8),true,(6849/62500)⟩⟩, .regular ⟨.polynomial 9,[42, 24, 33, 1, 9],⟨areaIndex (2,5,8),true,(28713/250000)⟩⟩,
   .regular ⟨.polynomial 10,[41, 25, 31, 2, 12],⟨areaIndex (3,8,9),true,(58227/500000)⟩⟩, .regular ⟨.polynomial 11,[51, 5, 30, 76, 49, 70, 21],⟨areaIndex (1,4,7),true,(12747/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(12747/125000)⟩, ⟨areaIndex (3,8,9),true,(58227/500000)⟩, ⟨areaIndex (2,5,8),true,(28713/250000)⟩,
   ⟨areaIndex (1,5,8),true,(6849/62500)⟩, ⟨areaIndex (3,5,8),true,(101599/1000000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(3381/31250)⟩, ⟨areaIndex (2,4,9),true,(109563/1000000)⟩, ⟨areaIndex (0,2,8),true,(57603/500000)⟩,
   ⟨areaIndex (0,2,5),true,(94949/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[41, 66, 2, 68, 39, 67, 22],⟨areaIndex (4,5,8),true,(1157/10000)⟩⟩, .regular ⟨.polynomial 13,[40, 66, 34, 69, 8, 67, 23],⟨areaIndex (4,8,9),true,(66547/500000)⟩⟩,
   .regular ⟨.polynomial 14,[29, 74, 35, 69, 38, 68, 21],⟨areaIndex (2,5,8),true,(148241/1000000)⟩⟩, .regular ⟨.polynomial 15,[47, 60, 38, 68, 46, 61, 23],⟨areaIndex (3,7,8),true,(48327/500000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 61, 39, 66, 43, 62, 24],⟨areaIndex (4,7,8),true,(20261/200000)⟩⟩, .regular ⟨.polynomial 17,[72, 44, 65, 51, 71, 46, 26],⟨areaIndex (3,5,8),true,(115137/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 13, 64, 47, 65, 46, 27],⟨areaIndex (5,7,9),true,(4729/50000)⟩⟩, .regular ⟨.polynomial 19,[75, 4, 37, 16, 73, 48, 23],⟨areaIndex (0,4,8),true,(23701/250000)⟩⟩,
   .regular ⟨.polynomial 20,[60, 5, 38, 63, 57, 53, 23],⟨areaIndex (1,3,8),true,(113593/1000000)⟩⟩, .regular ⟨.polynomial 21,[80, 37, 48, 70, 1, 14, 19],⟨areaIndex (0,2,8),true,(144433/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[81, 38, 74, 45, 19, 5, 25],⟨areaIndex (0,7,8),true,(93933/1000000)⟩⟩, .regular ⟨.polynomial 23,[82, 38, 75, 44, 20, 9, 26],⟨areaIndex (0,8,9),true,(116979/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(116979/1000000)⟩, ⟨areaIndex (0,7,8),true,(93933/1000000)⟩, ⟨areaIndex (0,2,8),true,(144433/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(113593/1000000)⟩, ⟨areaIndex (0,4,8),true,(23701/250000)⟩, ⟨areaIndex (5,7,9),true,(4729/50000)⟩,
   ⟨areaIndex (3,5,8),true,(115137/1000000)⟩, ⟨areaIndex (4,7,8),true,(20261/200000)⟩, ⟨areaIndex (3,7,8),true,(48327/500000)⟩,
   ⟨areaIndex (2,5,8),true,(148241/1000000)⟩, ⟨areaIndex (4,8,9),true,(66547/500000)⟩, ⟨areaIndex (4,5,8),true,(1157/10000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[86, 78, 3],⟨areaIndex (0,1,3),true,(299593/1000000)⟩⟩, .regular ⟨.polynomial 25,[87, 5, 62],⟨areaIndex (0,1,4),true,(70201/250000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 72, 48],⟨areaIndex (0,2,9),true,(18387/62500)⟩⟩, .regular ⟨.polynomial 27,[81, 3, 16],⟨areaIndex (0,3,9),true,(326433/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 5, 11],⟨areaIndex (0,4,7),true,(145021/500000)⟩⟩, .regular ⟨.polynomial 29,[71, 17, 57],⟨areaIndex (1,2,4),true,(35997/125000)⟩⟩,
   .regular ⟨.polynomial 30,[62, 53, 14],⟨areaIndex (2,3,8),true,(141327/500000)⟩⟩, .regular ⟨.polynomial 31,[34, 16, 18],⟨areaIndex (2,4,8),false,(154409/250000)⟩⟩,
   .regular ⟨.polynomial 32,[60, 55, 15],⟨areaIndex (2,4,8),true,(57461/200000)⟩⟩, .regular ⟨.polynomial 33,[26, 55, 14],⟨areaIndex (2,5,9),true,(292803/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 18, 50],⟨areaIndex (3,5,7),true,(304791/1000000)⟩⟩, .regular ⟨.polynomial 35,[22, 18, 51],⟨areaIndex (4,5,7),true,(62001/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(62001/200000)⟩, ⟨areaIndex (3,5,7),true,(304791/1000000)⟩, ⟨areaIndex (2,5,9),true,(292803/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(57461/200000)⟩, ⟨areaIndex (2,4,8),false,(154409/250000)⟩, ⟨areaIndex (2,3,8),true,(141327/500000)⟩,
   ⟨areaIndex (1,2,4),true,(35997/125000)⟩, ⟨areaIndex (0,4,7),true,(145021/500000)⟩, ⟨areaIndex (0,3,9),true,(326433/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(18387/62500)⟩, ⟨areaIndex (0,1,4),true,(70201/250000)⟩, ⟨areaIndex (0,1,3),true,(299593/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[23, 22, 51],⟨areaIndex (4,5,9),true,(170897/500000)⟩⟩, .regular ⟨.polynomial 37,[66],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 38,[1],⟨areaIndex (2,5,9),false,(329103/500000)⟩⟩, .regular ⟨.polynomial 38,[5],⟨areaIndex (4,5,9),false,(707197/1000000)⟩⟩,
   .support 39 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [61, 8] ⟨areaIndex (2,4,9),true,(110553/1000000)⟩, .support 40 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [8, 42] ⟨areaIndex (4,8,9),true,(67031/500000)⟩,
   .regular ⟨.polynomial 41,[86],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 42,[63],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[55, 79, 90, 107, 100, 84, 61],⟨areaIndex (3,4,7),true,(103837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[55, 14, 99, 23, 97, 74, 65],⟨areaIndex (4,5,8),true,(31151/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[55, 74, 17, 40, 18, 76, 63],⟨areaIndex (3,7,9),true,(941/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[56, 14, 27, 25, 19, 77, 64],⟨areaIndex (3,8,9),true,(6763/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(6763/40000)⟩, ⟨areaIndex (3,7,9),true,(941/8000)⟩, ⟨areaIndex (4,5,8),true,(31151/200000)⟩,
   ⟨areaIndex (3,4,7),true,(103837/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (4,8,9),true,(67031/500000)⟩, ⟨areaIndex (2,4,9),true,(110553/1000000)⟩, ⟨areaIndex (4,5,9),false,(707197/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(329103/500000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,9),true,(170897/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[56, 70, 94, 42, 96, 33, 63],⟨areaIndex (5,7,8),true,(101201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[56, 1, 25, 103, 59, 79],⟨areaIndex (2,3,8),false,(641533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[56, 82, 88, 92, 87, 17, 68],⟨areaIndex (4,7,8),true,(119039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[56, 5, 42, 88, 89, 6, 16],⟨areaIndex (3,7,8),true,(116689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 34, 37, 21, 117, 27, 116],⟨areaIndex (0,1,8),true,(25353/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[3, 1, 76, 85, 86, 38],⟨areaIndex (2,5,7),true,(24419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[57, 18, 0, 82, 57],⟨areaIndex (4,5,7),false,(333241/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[58, 9, 40, 22, 114, 52],⟨areaIndex (0,2,8),true,(73821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[59, 10, 41, 23, 59],⟨areaIndex (2,4,8),false,(577581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[60, 11, 42, 24, 19, 18],⟨areaIndex (2,8,9),false,(482691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 7, 81, 86, 117, 2],⟨areaIndex (0,2,7),true,(67759/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[2, 8, 82, 87, 56, 111, 107],⟨areaIndex (0,5,7),true,(93401/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(93401/1000000)⟩, ⟨areaIndex (0,2,7),true,(67759/500000)⟩, ⟨areaIndex (2,8,9),false,(482691/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(577581/1000000)⟩, ⟨areaIndex (0,2,8),true,(73821/500000)⟩, ⟨areaIndex (4,5,7),false,(333241/500000)⟩,
   ⟨areaIndex (2,5,7),true,(24419/200000)⟩, ⟨areaIndex (0,1,8),true,(25353/200000)⟩, ⟨areaIndex (3,7,8),true,(116689/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(119039/1000000)⟩, ⟨areaIndex (2,3,8),false,(641533/1000000)⟩, ⟨areaIndex (5,7,8),true,(101201/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[3, 9, 83, 88, 89, 45],⟨areaIndex (2,5,7),true,(67807/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[3, 75, 83, 84, 126, 8, 122],⟨areaIndex (0,1,7),true,(67671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[7, 13, 11, 16, 32, 19, 104],⟨areaIndex (1,2,8),true,(77913/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[23, 78, 21, 17, 37, 127, 124],⟨areaIndex (0,1,8),true,(79331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[24, 79, 22, 18, 123, 61, 37],⟨areaIndex (0,2,8),true,(217609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 80, 23, 19, 36, 5, 111],⟨areaIndex (0,7,8),true,(29747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[26, 81, 24, 20, 69, 25],⟨areaIndex (2,4,8),false,(8549/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[27, 82, 25, 21, 96, 33],⟨areaIndex (2,5,8),true,(19469/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[28, 83, 26, 22, 30, 29],⟨areaIndex (2,8,9),false,(18677/40000)⟩⟩, .regular ⟨.polynomial 43,[3, 92],⟨areaIndex (0,2,3),true,(359419/500000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 93],⟨areaIndex (0,2,4),true,(359419/500000)⟩⟩, .regular ⟨.polynomial 45,[94, 22],⟨areaIndex (2,4,5),true,(701051/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(701051/1000000)⟩, ⟨areaIndex (0,2,4),true,(359419/500000)⟩, ⟨areaIndex (0,2,3),true,(359419/500000)⟩,
   ⟨areaIndex (2,8,9),false,(18677/40000)⟩, ⟨areaIndex (2,5,8),true,(19469/125000)⟩, ⟨areaIndex (2,4,8),false,(8549/15625)⟩,
   ⟨areaIndex (0,7,8),true,(29747/250000)⟩, ⟨areaIndex (0,2,8),true,(217609/1000000)⟩, ⟨areaIndex (0,1,8),true,(79331/500000)⟩,
   ⟨areaIndex (1,2,8),true,(77913/500000)⟩, ⟨areaIndex (0,1,7),true,(67671/500000)⟩, ⟨areaIndex (2,5,7),true,(67807/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[10, 118, 107],⟨areaIndex (0,1,9),true,(160671/500000)⟩⟩, .regular ⟨.polynomial 47,[14, 119, 95],⟨areaIndex (0,2,9),true,(160759/500000)⟩⟩,
   .regular ⟨.polynomial 48,[128, 50, 26],⟨areaIndex (0,3,9),true,(189527/500000)⟩⟩, .regular ⟨.polynomial 49,[107, 98, 23],⟨areaIndex (2,3,8),true,(302689/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[104, 99, 25],⟨areaIndex (2,4,8),true,(305039/1000000)⟩⟩, .regular ⟨.polynomial 51,[16, 99, 58],⟨areaIndex (2,5,9),true,(161597/500000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 106, 19, 112, 87],⟨areaIndex (2,3,7),true,(23509/250000)⟩⟩, .regular ⟨.polynomial 4,[8, 109, 5, 113, 89],⟨areaIndex (2,4,9),true,(11781/100000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 103, 15, 108, 13],⟨areaIndex (0,2,7),true,(159173/1000000)⟩⟩, .regular ⟨.polynomial 6,[9, 104, 109, 13, 14],⟨areaIndex (2,5,7),true,(29127/200000)⟩⟩,
   .regular ⟨.polynomial 53,[146, 10, 134, 39, 87],⟨areaIndex (0,2,5),true,(25847/250000)⟩⟩, .regular ⟨.polynomial 54,[11, 98, 5, 37, 43],⟨areaIndex (2,5,8),true,(40843/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(40843/250000)⟩, ⟨areaIndex (0,2,5),true,(25847/250000)⟩, ⟨areaIndex (2,5,7),true,(29127/200000)⟩,
   ⟨areaIndex (0,2,7),true,(159173/1000000)⟩, ⟨areaIndex (2,4,9),true,(11781/100000)⟩, ⟨areaIndex (2,3,7),true,(23509/250000)⟩,
   ⟨areaIndex (2,5,9),true,(161597/500000)⟩, ⟨areaIndex (2,4,8),true,(305039/1000000)⟩, ⟨areaIndex (2,3,8),true,(302689/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(189527/500000)⟩, ⟨areaIndex (0,2,9),true,(160759/500000)⟩, ⟨areaIndex (0,1,9),true,(160671/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[7, 9, 105, 140, 4, 138, 94],⟨areaIndex (4,8,9),true,(8819/50000)⟩⟩, .regular ⟨.polynomial 55,[119, 133, 105, 20, 13, 139, 41],⟨areaIndex (0,4,8),true,(53169/500000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 62, 109, 11, 10, 132, 94],⟨areaIndex (3,7,8),true,(5939/50000)⟩⟩, .regular ⟨.polynomial 17,[142, 10, 135, 121, 141, 15, 96],⟨areaIndex (3,5,8),true,(118627/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[128, 6, 43, 45, 126, 16, 44],⟨areaIndex (1,4,7),true,(129993/1000000)⟩⟩, .regular ⟨.polynomial 57,[124, 24, 135, 26, 16, 112, 20],⟨areaIndex (0,1,7),true,(69191/500000)⟩⟩,
   .regular ⟨.polynomial 58,[124, 136, 146, 112, 19, 43, 100],⟨areaIndex (4,7,9),true,(118719/1000000)⟩⟩, .regular ⟨.polynomial 59,[19, 137, 143, 113, 8, 0, 100],⟨areaIndex (5,7,9),true,(97689/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[21, 107, 144, 113, 9, 7, 95],⟨areaIndex (0,8,9),true,(125949/1000000)⟩⟩, .regular ⟨.polynomial 25,[29, 7, 130],⟨areaIndex (0,1,4),true,(179/500)⟩⟩,
   .regular ⟨.polynomial 60,[4, 140, 129],⟨areaIndex (0,1,9),true,(162191/500000)⟩⟩, .regular ⟨.polynomial 26,[14, 141, 117],⟨areaIndex (0,2,9),true,(345173/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(345173/1000000)⟩, ⟨areaIndex (0,1,9),true,(162191/500000)⟩, ⟨areaIndex (0,1,4),true,(179/500)⟩,
   ⟨areaIndex (0,8,9),true,(125949/1000000)⟩, ⟨areaIndex (5,7,9),true,(97689/1000000)⟩, ⟨areaIndex (4,7,9),true,(118719/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(69191/500000)⟩, ⟨areaIndex (1,4,7),true,(129993/1000000)⟩, ⟨areaIndex (3,5,8),true,(118627/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(5939/50000)⟩, ⟨areaIndex (0,4,8),true,(53169/500000)⟩, ⟨areaIndex (4,8,9),true,(8819/50000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 61,[150, 30, 9],⟨areaIndex (0,3,7),true,(20673/62500)⟩⟩, .regular ⟨.polynomial 27,[151, 4, 49],⟨areaIndex (0,3,9),true,(48503/125000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 32, 47],⟨areaIndex (0,4,7),true,(68873/200000)⟩⟩, .regular ⟨.polynomial 62,[141, 137, 20],⟨areaIndex (1,2,3),true,(70009/250000)⟩⟩,
   .regular ⟨.polynomial 29,[142, 11, 128],⟨areaIndex (1,2,4),true,(315993/1000000)⟩⟩, .regular ⟨.polynomial 30,[22, 124, 14],⟨areaIndex (2,3,8),true,(38227/125000)⟩⟩,
   .regular ⟨.polynomial 33,[20, 124, 10],⟨areaIndex (2,5,9),true,(84081/250000)⟩⟩, .regular ⟨.polynomial 36,[57, 18, 118],⟨areaIndex (4,5,9),true,(85027/200000)⟩⟩,
   .regular ⟨.polynomial 37,[32],⟨areaIndex (2,4,9),false,(298949/1000000)⟩⟩, .regular ⟨.polynomial 38,[1],⟨areaIndex (2,5,9),false,(114973/200000)⟩⟩,
   .regular ⟨.polynomial 38,[3],⟨areaIndex (4,5,9),false,(165919/250000)⟩⟩, .support 39 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [128, 40] ⟨areaIndex (2,4,9),true,(129781/1000000)⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(129781/1000000)⟩, ⟨areaIndex (4,5,9),false,(165919/250000)⟩, ⟨areaIndex (2,5,9),false,(114973/200000)⟩,
   ⟨areaIndex (2,4,9),false,(298949/1000000)⟩, ⟨areaIndex (4,5,9),true,(85027/200000)⟩, ⟨areaIndex (2,5,9),true,(84081/250000)⟩,
   ⟨areaIndex (2,3,8),true,(38227/125000)⟩, ⟨areaIndex (1,2,4),true,(315993/1000000)⟩, ⟨areaIndex (1,2,3),true,(70009/250000)⟩,
   ⟨areaIndex (0,4,7),true,(68873/200000)⟩, ⟨areaIndex (0,3,9),true,(48503/125000)⟩, ⟨areaIndex (0,3,7),true,(20673/62500)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 41,[8],⟨areaIndex (1,2,5),true,(70009/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[122, 146, 23, 45, 12, 147, 64],⟨areaIndex (3,7,8),true,(30979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[120, 8, 164, 45, 119, 144],⟨areaIndex (2,4,8),false,(545197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[121, 9, 165, 46, 163, 39, 131],⟨areaIndex (4,5,8),true,(156491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[121, 140, 13, 31, 42, 146],⟨areaIndex (2,3,7),true,(48607/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[122, 141, 14, 32, 15, 143, 130],⟨areaIndex (3,7,9),true,(62061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[123, 37, 28, 49, 16, 144, 131],⟨areaIndex (3,8,9),true,(97541/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[123, 137, 161, 34, 163, 31, 130],⟨areaIndex (5,7,8),true,(12931/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[122, 3, 154, 158, 153, 39, 134],⟨areaIndex (4,7,8),true,(15177/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[120, 5, 33, 40, 12, 11],⟨areaIndex (2,8,9),false,(52711/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[7, 1, 141, 146, 47, 53],⟨areaIndex (0,2,7),true,(159739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[8, 2, 142, 147, 36, 171, 167],⟨areaIndex (0,5,7),true,(95313/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(95313/1000000)⟩, ⟨areaIndex (0,2,7),true,(159739/1000000)⟩, ⟨areaIndex (2,8,9),false,(52711/125000)⟩,
   ⟨areaIndex (4,7,8),true,(15177/125000)⟩, ⟨areaIndex (5,7,8),true,(12931/125000)⟩, ⟨areaIndex (3,8,9),true,(97541/500000)⟩,
   ⟨areaIndex (3,7,9),true,(62061/500000)⟩, ⟨areaIndex (2,3,7),true,(48607/500000)⟩, ⟨areaIndex (4,5,8),true,(156491/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(545197/1000000)⟩, ⟨areaIndex (3,7,8),true,(30979/250000)⟩, ⟨areaIndex (1,2,5),true,(70009/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[9, 3, 143, 148, 48, 36],⟨areaIndex (2,5,7),true,(147453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[3, 135, 143, 144, 186, 57, 26],⟨areaIndex (0,1,7),true,(15851/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[15, 137, 37, 10, 28, 186, 27],⟨areaIndex (0,1,8),true,(46173/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[16, 138, 38, 11, 52, 40, 27],⟨areaIndex (0,2,8),true,(246641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[17, 139, 39, 12, 25, 4, 170],⟨areaIndex (0,7,8),true,(64419/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[18, 140, 40, 13, 24, 16, 166],⟨areaIndex (1,2,8),true,(86977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[19, 141, 41, 14, 129, 18],⟨areaIndex (2,4,8),false,(519571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[20, 142, 42, 15, 55, 24],⟨areaIndex (2,5,8),true,(8877/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[21, 143, 43, 16, 23, 22],⟨areaIndex (2,8,9),false,(100163/250000)⟩⟩, .regular ⟨.polynomial 43,[4, 152],⟨areaIndex (0,2,3),true,(45543/62500)⟩⟩,
   .regular ⟨.polynomial 44,[5, 153],⟨areaIndex (0,2,4),true,(45543/62500)⟩⟩, .regular ⟨.polynomial 45,[154, 15],⟨areaIndex (2,4,5),true,(351649/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(351649/500000)⟩, ⟨areaIndex (0,2,4),true,(45543/62500)⟩, ⟨areaIndex (0,2,3),true,(45543/62500)⟩,
   ⟨areaIndex (2,8,9),false,(100163/250000)⟩, ⟨areaIndex (2,5,8),true,(8877/50000)⟩, ⟨areaIndex (2,4,8),false,(519571/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(86977/500000)⟩, ⟨areaIndex (0,7,8),true,(64419/500000)⟩, ⟨areaIndex (0,2,8),true,(246641/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(46173/250000)⟩, ⟨areaIndex (0,1,7),true,(15851/100000)⟩, ⟨areaIndex (2,5,7),true,(147453/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[10, 178, 167],⟨areaIndex (0,1,9),true,(34451/100000)⟩⟩, .regular ⟨.polynomial 48,[187, 40, 18],⟨areaIndex (0,3,9),true,(414031/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[21, 157, 24],⟨areaIndex (2,3,8),true,(31413/100000)⟩⟩, .regular ⟨.polynomial 50,[163, 158, 18],⟨areaIndex (2,4,8),true,(38427/125000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 158, 44],⟨areaIndex (2,5,9),true,(169071/500000)⟩⟩, .regular ⟨.polynomial 63,[49, 22, 152],⟨areaIndex (3,5,9),true,(406709/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[26, 53, 153],⟨areaIndex (4,5,9),true,(425871/1000000)⟩⟩, .regular ⟨.polynomial 65,[203, 46, 6, 187, 151],⟨areaIndex (0,5,9),true,(9953/100000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 168, 21, 174, 149],⟨areaIndex (2,3,7),true,(98329/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 164, 17, 169, 14],⟨areaIndex (0,2,7),true,(174577/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 165, 170, 14, 15],⟨areaIndex (2,5,7),true,(4927/31250)⟩⟩, .regular ⟨.polynomial 53,[207, 11, 195, 34, 148],⟨areaIndex (0,2,5),true,(51867/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(51867/500000)⟩, ⟨areaIndex (2,5,7),true,(4927/31250)⟩, ⟨areaIndex (0,2,7),true,(174577/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(98329/1000000)⟩, ⟨areaIndex (0,5,9),true,(9953/100000)⟩, ⟨areaIndex (4,5,9),true,(425871/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(406709/1000000)⟩, ⟨areaIndex (2,5,9),true,(169071/500000)⟩, ⟨areaIndex (2,4,8),true,(38427/125000)⟩,
   ⟨areaIndex (2,3,8),true,(31413/100000)⟩, ⟨areaIndex (0,3,9),true,(414031/1000000)⟩, ⟨areaIndex (0,1,9),true,(34451/100000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 54,[12, 159, 7, 32, 37],⟨areaIndex (2,5,8),true,(44571/250000)⟩⟩, .regular ⟨.polynomial 13,[9, 11, 166, 201, 37, 199, 155],⟨areaIndex (4,8,9),true,(95357/500000)⟩⟩,
   .regular ⟨.polynomial 55,[180, 194, 166, 22, 14, 200, 102],⟨areaIndex (0,4,8),true,(21909/200000)⟩⟩, .regular ⟨.polynomial 17,[202, 11, 195, 181, 201, 15, 156],⟨areaIndex (3,5,8),true,(23823/200000)⟩⟩,
   .regular ⟨.polynomial 18,[28, 40, 194, 16, 8, 176, 157],⟨areaIndex (5,7,9),true,(24681/250000)⟩⟩, .regular ⟨.polynomial 56,[189, 6, 104, 40, 187, 17, 105],⟨areaIndex (1,4,7),true,(16563/125000)⟩⟩,
   .regular ⟨.polynomial 57,[185, 26, 196, 24, 17, 173, 21],⟨areaIndex (0,1,7),true,(177597/1000000)⟩⟩, .regular ⟨.polynomial 66,[10, 166, 174, 13, 16, 2, 45],⟨areaIndex (3,7,8),true,(2713/20000)⟩⟩,
   .regular ⟨.polynomial 67,[180, 167, 175, 13, 16, 3, 46],⟨areaIndex (4,7,8),true,(27347/200000)⟩⟩, .regular ⟨.polynomial 58,[187, 199, 209, 175, 22, 39, 163],⟨areaIndex (4,7,9),true,(25067/200000)⟩⟩,
   .regular ⟨.polynomial 59,[22, 200, 206, 176, 10, 0, 163],⟨areaIndex (5,7,9),true,(98751/1000000)⟩⟩, .regular ⟨.polynomial 23,[24, 170, 207, 176, 11, 9, 158],⟨areaIndex (0,8,9),true,(16093/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(16093/125000)⟩, ⟨areaIndex (5,7,9),true,(98751/1000000)⟩, ⟨areaIndex (4,7,9),true,(25067/200000)⟩,
   ⟨areaIndex (4,7,8),true,(27347/200000)⟩, ⟨areaIndex (3,7,8),true,(2713/20000)⟩, ⟨areaIndex (0,1,7),true,(177597/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(16563/125000)⟩, ⟨areaIndex (5,7,9),true,(24681/250000)⟩, ⟨areaIndex (3,5,8),true,(23823/200000)⟩,
   ⟨areaIndex (0,4,8),true,(21909/200000)⟩, ⟨areaIndex (4,8,9),true,(95357/500000)⟩, ⟨areaIndex (2,5,8),true,(44571/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[33, 9, 193],⟨areaIndex (0,1,4),true,(387237/1000000)⟩⟩, .regular ⟨.polynomial 60,[6, 203, 192],⟨areaIndex (0,1,9),true,(363597/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 204, 180],⟨areaIndex (0,2,9),true,(360577/1000000)⟩⟩, .regular ⟨.polynomial 27,[213, 3, 44],⟨areaIndex (0,3,9),true,(208413/500000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 35, 7],⟨areaIndex (0,4,7),true,(187559/500000)⟩⟩, .regular ⟨.polynomial 62,[203, 199, 20],⟨areaIndex (1,2,3),true,(284329/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[204, 12, 190],⟨areaIndex (1,2,4),true,(39813/125000)⟩⟩, .regular ⟨.polynomial 30,[22, 186, 11],⟨areaIndex (2,3,8),true,(326979/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[192, 187, 11],⟨areaIndex (2,4,8),true,(64547/200000)⟩⟩, .regular ⟨.polynomial 33,[22, 187, 10],⟨areaIndex (2,5,9),true,(69883/200000)⟩⟩,
   .regular ⟨.polynomial 36,[54, 20, 181],⟨areaIndex (4,5,9),true,(88041/200000)⟩⟩, .regular ⟨.polynomial 37,[35],⟨areaIndex (2,4,9),false,(148351/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(148351/500000)⟩, ⟨areaIndex (4,5,9),true,(88041/200000)⟩, ⟨areaIndex (2,5,9),true,(69883/200000)⟩,
   ⟨areaIndex (2,4,8),true,(64547/200000)⟩, ⟨areaIndex (2,3,8),true,(326979/1000000)⟩, ⟨areaIndex (1,2,4),true,(39813/125000)⟩,
   ⟨areaIndex (1,2,3),true,(284329/1000000)⟩, ⟨areaIndex (0,4,7),true,(187559/500000)⟩, ⟨areaIndex (0,3,9),true,(208413/500000)⟩,
   ⟨areaIndex (0,2,9),true,(360577/1000000)⟩, ⟨areaIndex (0,1,9),true,(363597/1000000)⟩, ⟨areaIndex (0,1,4),true,(387237/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 37,[60],⟨areaIndex (2,4,5),false,(870219/1000000)⟩⟩, .regular ⟨.polynomial 38,[2],⟨areaIndex (2,5,9),false,(111959/200000)⟩⟩,
   .regular ⟨.polynomial 38,[4],⟨areaIndex (4,5,9),false,(130117/200000)⟩⟩, .support 39 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [192, 44] ⟨areaIndex (2,4,9),true,(68649/500000)⟩,
   .support 40 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [7, 43] ⟨areaIndex (4,8,9),true,(196337/1000000)⟩, .regular ⟨.polynomial 41,[11],⟨areaIndex (1,2,5),true,(284329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[184, 10, 228, 50, 183, 208],⟨areaIndex (2,4,8),false,(512601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[185, 11, 229, 51, 227, 43, 195],⟨areaIndex (4,5,8),true,(78363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[185, 204, 15, 34, 46, 210],⟨areaIndex (2,3,7),true,(50161/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[186, 12, 30, 53, 17, 207, 194],⟨areaIndex (3,8,9),true,(52887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[186, 200, 224, 36, 226, 33, 193],⟨areaIndex (5,7,8),true,(52831/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[10, 3, 34, 14, 10],⟨areaIndex (2,5,8),false,(195379/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(195379/500000)⟩, ⟨areaIndex (5,7,8),true,(52831/500000)⟩, ⟨areaIndex (3,8,9),true,(52887/250000)⟩,
   ⟨areaIndex (2,3,7),true,(50161/500000)⟩, ⟨areaIndex (4,5,8),true,(78363/500000)⟩, ⟨areaIndex (2,4,8),false,(512601/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(284329/1000000)⟩, ⟨areaIndex (4,8,9),true,(196337/1000000)⟩, ⟨areaIndex (2,4,9),true,(68649/500000)⟩,
   ⟨areaIndex (4,5,9),false,(130117/200000)⟩, ⟨areaIndex (2,5,9),false,(111959/200000)⟩, ⟨areaIndex (2,4,5),false,(870219/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[5, 27, 203, 208, 49, 56],⟨areaIndex (0,2,7),true,(176951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[6, 28, 204, 209, 49, 36],⟨areaIndex (2,5,7),true,(159943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[53, 196, 204, 205, 38, 230, 42],⟨areaIndex (0,5,7),true,(97007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[12, 198, 10, 7, 26, 247, 25],⟨areaIndex (0,1,8),true,(200247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[13, 199, 11, 8, 53, 40, 25],⟨areaIndex (0,2,8),true,(254943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[14, 200, 12, 9, 24, 2, 231],⟨areaIndex (0,7,8),true,(134537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[15, 201, 13, 10, 23, 12, 227],⟨areaIndex (1,2,8),true,(7319/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[16, 202, 14, 11, 18, 15],⟨areaIndex (2,4,8),false,(62889/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[17, 203, 15, 12, 56, 22],⟨areaIndex (2,5,8),true,(184709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[18, 204, 16, 13, 21, 19],⟨areaIndex (2,8,9),false,(96833/250000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 213],⟨areaIndex (0,2,3),true,(734387/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 214],⟨areaIndex (0,2,4),true,(734387/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(734387/1000000)⟩, ⟨areaIndex (0,2,3),true,(734387/1000000)⟩, ⟨areaIndex (2,8,9),false,(96833/250000)⟩,
   ⟨areaIndex (2,5,8),true,(184709/1000000)⟩, ⟨areaIndex (2,4,8),false,(62889/125000)⟩, ⟨areaIndex (1,2,8),true,(7319/40000)⟩,
   ⟨areaIndex (0,7,8),true,(134537/1000000)⟩, ⟨areaIndex (0,2,8),true,(254943/1000000)⟩, ⟨areaIndex (0,1,8),true,(200247/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(97007/1000000)⟩, ⟨areaIndex (2,5,7),true,(159943/1000000)⟩, ⟨areaIndex (0,2,7),true,(176951/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 45,[215, 13],⟨areaIndex (2,4,5),true,(88189/125000)⟩⟩, .regular ⟨.polynomial 47,[12, 239, 215],⟨areaIndex (0,2,9),true,(362951/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[248, 38, 16],⟨areaIndex (0,3,9),true,(108323/250000)⟩⟩, .regular ⟨.polynomial 49,[18, 218, 43],⟨areaIndex (2,3,8),true,(82243/250000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 218, 41],⟨areaIndex (2,5,9),true,(175847/500000)⟩⟩, .regular ⟨.polynomial 63,[49, 19, 212],⟨areaIndex (3,5,9),true,(423663/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[22, 25, 213],⟨areaIndex (4,5,9),true,(446063/1000000)⟩⟩, .regular ⟨.polynomial 52,[8, 227, 18, 233, 208],⟨areaIndex (2,3,7),true,(50621/500000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 223, 15, 228, 12],⟨areaIndex (0,2,7),true,(182877/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 224, 229, 12, 13],⟨areaIndex (2,5,7),true,(41139/250000)⟩⟩,
   .regular ⟨.polynomial 68,[9, 219, 30, 222, 31],⟨areaIndex (2,3,4),true,(60239/500000)⟩⟩, .regular ⟨.polynomial 53,[267, 10, 255, 29, 208],⟨areaIndex (0,2,5),true,(104421/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(104421/1000000)⟩, ⟨areaIndex (2,3,4),true,(60239/500000)⟩, ⟨areaIndex (2,5,7),true,(41139/250000)⟩,
   ⟨areaIndex (0,2,7),true,(182877/1000000)⟩, ⟨areaIndex (2,3,7),true,(50621/500000)⟩, ⟨areaIndex (4,5,9),true,(446063/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(423663/1000000)⟩, ⟨areaIndex (2,5,9),true,(175847/500000)⟩, ⟨areaIndex (2,3,8),true,(82243/250000)⟩,
   ⟨areaIndex (0,3,9),true,(108323/250000)⟩, ⟨areaIndex (0,2,9),true,(362951/1000000)⟩, ⟨areaIndex (2,4,5),true,(88189/125000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 69,[0, 219, 252, 7, 24],⟨areaIndex (0,5,9),true,(54277/500000)⟩⟩, .regular ⟨.polynomial 54,[12, 220, 8, 29, 34],⟨areaIndex (2,5,8),true,(92787/500000)⟩⟩,
   .regular ⟨.polynomial 55,[3, 254, 226, 21, 13, 260, 162],⟨areaIndex (0,4,8),true,(55417/500000)⟩⟩, .regular ⟨.polynomial 17,[262, 42, 255, 4, 261, 14, 216],⟨areaIndex (3,5,8),true,(60591/500000)⟩⟩,
   .regular ⟨.polynomial 18,[25, 36, 254, 15, 3, 236, 217],⟨areaIndex (5,7,9),true,(50493/500000)⟩⟩, .regular ⟨.polynomial 70,[257, 37, 224, 17, 4, 44, 40],⟨areaIndex (0,8,9),true,(26683/200000)⟩⟩,
   .regular ⟨.polynomial 56,[250, 8, 165, 36, 248, 17, 166],⟨areaIndex (1,4,7),true,(134461/1000000)⟩⟩, .regular ⟨.polynomial 57,[246, 26, 257, 24, 53, 234, 21],⟨areaIndex (0,1,7),true,(192447/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[242, 5, 17, 47, 18, 230, 222],⟨areaIndex (4,8,9),true,(206479/1000000)⟩⟩, .regular ⟨.polynomial 66,[13, 228, 236, 15, 17, 4, 43],⟨areaIndex (3,7,8),true,(146549/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[242, 229, 237, 15, 49, 5, 44],⟨areaIndex (4,7,8),true,(2309/15625)⟩⟩, .regular ⟨.polynomial 25,[31, 8, 252],⟨areaIndex (0,1,4),true,(404081/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(404081/1000000)⟩, ⟨areaIndex (4,7,8),true,(2309/15625)⟩, ⟨areaIndex (3,7,8),true,(146549/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(206479/1000000)⟩, ⟨areaIndex (0,1,7),true,(192447/1000000)⟩, ⟨areaIndex (1,4,7),true,(134461/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(26683/200000)⟩, ⟨areaIndex (5,7,9),true,(50493/500000)⟩, ⟨areaIndex (3,5,8),true,(60591/500000)⟩,
   ⟨areaIndex (0,4,8),true,(55417/500000)⟩, ⟨areaIndex (2,5,8),true,(92787/500000)⟩, ⟨areaIndex (0,5,9),true,(54277/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 60,[4, 262, 251],⟨areaIndex (0,1,9),true,(378447/1000000)⟩⟩, .regular ⟨.polynomial 26,[16, 263, 239],⟨areaIndex (0,2,9),true,(368877/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[272, 8, 40],⟨areaIndex (0,3,9),true,(437963/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 33, 4],⟨areaIndex (0,4,7),true,(393147/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[262, 258, 20],⟨areaIndex (1,2,3),true,(143621/500000)⟩⟩, .regular ⟨.polynomial 29,[263, 10, 249],⟨areaIndex (1,2,4),true,(320461/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[22, 245, 8],⟨areaIndex (2,3,8),true,(340791/1000000)⟩⟩, .regular ⟨.polynomial 32,[251, 246, 8],⟨areaIndex (2,4,8),true,(20861/62500)⟩⟩,
   .regular ⟨.polynomial 33,[22, 246, 15],⟨areaIndex (2,5,9),true,(179271/500000)⟩⟩, .regular ⟨.polynomial 36,[49, 12, 240],⟨areaIndex (4,5,9),true,(91241/200000)⟩⟩,
   .regular ⟨.polynomial 37,[33],⟨areaIndex (2,4,9),false,(36811/125000)⟩⟩, .regular ⟨.polynomial 37,[55],⟨areaIndex (2,4,5),false,(431351/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(431351/500000)⟩, ⟨areaIndex (2,4,9),false,(36811/125000)⟩, ⟨areaIndex (4,5,9),true,(91241/200000)⟩,
   ⟨areaIndex (2,5,9),true,(179271/500000)⟩, ⟨areaIndex (2,4,8),true,(20861/62500)⟩, ⟨areaIndex (2,3,8),true,(340791/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(320461/1000000)⟩, ⟨areaIndex (1,2,3),true,(143621/500000)⟩, ⟨areaIndex (0,4,7),true,(393147/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(437963/1000000)⟩, ⟨areaIndex (0,2,9),true,(368877/1000000)⟩, ⟨areaIndex (0,1,9),true,(378447/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 38,[2],⟨areaIndex (2,5,9),false,(108759/200000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (4,5,9),false,(320729/500000)⟩⟩,
   .support 39 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [251, 42] ⟨areaIndex (2,4,9),true,(141787/1000000)⟩, .support 40 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [7, 41] ⟨areaIndex (4,8,9),true,(1037/5000)⟩,
   .regular ⟨.polynomial 41,[11],⟨areaIndex (1,2,5),true,(143621/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[243, 10, 287, 48, 242, 30],⟨areaIndex (2,4,8),false,(502691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[244, 11, 288, 49, 286, 41, 254],⟨areaIndex (4,5,8),true,(156957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[244, 263, 15, 34, 44, 32],⟨areaIndex (2,3,7),true,(1601/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[245, 12, 29, 51, 17, 266, 253],⟨areaIndex (3,8,9),true,(223607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[245, 259, 283, 36, 285, 31, 252],⟨areaIndex (5,7,8),true,(13343/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[10, 3, 32, 14, 10],⟨areaIndex (2,5,8),false,(371969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[5, 24, 262, 267, 47, 54],⟨areaIndex (0,2,7),true,(18303/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(18303/100000)⟩, ⟨areaIndex (2,5,8),false,(371969/1000000)⟩, ⟨areaIndex (5,7,8),true,(13343/125000)⟩,
   ⟨areaIndex (3,8,9),true,(223607/1000000)⟩, ⟨areaIndex (2,3,7),true,(1601/15625)⟩, ⟨areaIndex (4,5,8),true,(156957/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(502691/1000000)⟩, ⟨areaIndex (1,2,5),true,(143621/500000)⟩, ⟨areaIndex (4,8,9),true,(1037/5000)⟩,
   ⟨areaIndex (2,4,9),true,(141787/1000000)⟩, ⟨areaIndex (4,5,9),false,(320729/500000)⟩, ⟨areaIndex (2,5,9),false,(108759/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[6, 25, 263, 268, 18, 53],⟨areaIndex (1,2,7),true,(93137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[7, 26, 264, 269, 48, 35],⟨areaIndex (2,5,7),true,(82427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[52, 256, 264, 265, 38, 290, 37],⟨areaIndex (0,5,7),true,(24869/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[13, 258, 11, 8, 27, 307, 26],⟨areaIndex (0,1,8),true,(103973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[14, 259, 12, 9, 52, 40, 26],⟨areaIndex (0,2,8),true,(16279/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[15, 260, 13, 10, 25, 2, 291],⟨areaIndex (0,7,8),true,(138609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[16, 261, 14, 11, 24, 13, 287],⟨areaIndex (1,2,8),true,(188781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[17, 262, 15, 12, 19, 16],⟨areaIndex (2,4,8),false,(1537/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[18, 263, 16, 13, 55, 23],⟨areaIndex (2,5,8),true,(190017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[19, 264, 17, 14, 22, 20],⟨areaIndex (2,8,9),false,(37459/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[20, 265, 18, 15, 20],⟨areaIndex (4,8,9),false,(391501/1000000)⟩⟩, .regular ⟨.polynomial 43,[5, 274],⟨areaIndex (0,2,3),true,(738459/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(738459/1000000)⟩, ⟨areaIndex (4,8,9),false,(391501/1000000)⟩, ⟨areaIndex (2,8,9),false,(37459/100000)⟩,
   ⟨areaIndex (2,5,8),true,(190017/1000000)⟩, ⟨areaIndex (2,4,8),false,(1537/3125)⟩, ⟨areaIndex (1,2,8),true,(188781/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(138609/1000000)⟩, ⟨areaIndex (0,2,8),true,(16279/62500)⟩, ⟨areaIndex (0,1,8),true,(103973/500000)⟩,
   ⟨areaIndex (0,5,7),true,(24869/250000)⟩, ⟨areaIndex (2,5,7),true,(82427/500000)⟩, ⟨areaIndex (1,2,7),true,(93137/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 44,[6, 275],⟨areaIndex (0,2,4),true,(738459/1000000)⟩⟩, .regular ⟨.polynomial 45,[276, 15],⟨areaIndex (2,4,5),true,(353297/500000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 300, 276],⟨areaIndex (0,2,9),true,(36903/100000)⟩⟩, .regular ⟨.polynomial 48,[309, 45, 18],⟨areaIndex (0,3,9),true,(225011/500000)⟩⟩,
   .regular ⟨.polynomial 72,[15, 45, 284],⟨areaIndex (1,2,4),true,(160299/500000)⟩⟩, .regular ⟨.polynomial 49,[21, 280, 43],⟨areaIndex (2,3,8),true,(342013/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 280, 49],⟨areaIndex (2,5,9),true,(8971/25000)⟩⟩, .regular ⟨.polynomial 63,[51, 22, 274],⟨areaIndex (3,5,9),true,(437789/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[25, 28, 275],⟨areaIndex (4,5,9),true,(457357/1000000)⟩⟩, .regular ⟨.polynomial 52,[9, 289, 21, 58, 270],⟨areaIndex (2,3,7),true,(20583/200000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 285, 17, 290, 14],⟨areaIndex (0,2,7),true,(94441/500000)⟩⟩, .regular ⟨.polynomial 73,[6, 286, 16, 291, 15],⟨areaIndex (1,2,7),true,(24079/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(24079/250000)⟩, ⟨areaIndex (0,2,7),true,(94441/500000)⟩, ⟨areaIndex (2,3,7),true,(20583/200000)⟩,
   ⟨areaIndex (4,5,9),true,(457357/1000000)⟩, ⟨areaIndex (3,5,9),true,(437789/1000000)⟩, ⟨areaIndex (2,5,9),true,(8971/25000)⟩,
   ⟨areaIndex (2,3,8),true,(342013/1000000)⟩, ⟨areaIndex (1,2,4),true,(160299/500000)⟩, ⟨areaIndex (0,3,9),true,(225011/500000)⟩,
   ⟨areaIndex (0,2,9),true,(36903/100000)⟩, ⟨areaIndex (2,4,5),true,(353297/500000)⟩, ⟨areaIndex (0,2,4),true,(738459/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 6,[10, 287, 292, 15, 16],⟨areaIndex (2,5,7),true,(2649/15625)⟩⟩, .regular ⟨.polynomial 68,[11, 282, 34, 285, 35],⟨areaIndex (2,3,4),true,(123/1000)⟩⟩,
   .regular ⟨.polynomial 53,[330, 12, 318, 33, 271],⟨areaIndex (0,2,5),true,(52421/500000)⟩⟩, .regular ⟨.polynomial 69,[0, 282, 315, 8, 28],⟨areaIndex (0,5,9),true,(11593/100000)⟩⟩,
   .regular ⟨.polynomial 74,[44, 283, 289, 33, 17],⟨areaIndex (2,5,8),true,(191141/1000000)⟩⟩, .regular ⟨.polynomial 55,[3, 317, 289, 24, 15, 323, 225],⟨areaIndex (0,4,8),true,(11177/100000)⟩⟩,
   .regular ⟨.polynomial 17,[325, 46, 318, 4, 324, 16, 279],⟨areaIndex (3,5,8),true,(122727/1000000)⟩⟩, .regular ⟨.polynomial 18,[28, 40, 317, 17, 3, 299, 280],⟨areaIndex (5,7,9),true,(102769/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[320, 41, 287, 19, 4, 48, 44],⟨areaIndex (0,8,9),true,(4367/31250)⟩⟩, .regular ⟨.polynomial 56,[313, 8, 228, 40, 311, 19, 229],⟨areaIndex (1,4,7),true,(679/5000)⟩⟩,
   .regular ⟨.polynomial 57,[309, 29, 320, 27, 57, 297, 24],⟨areaIndex (0,1,7),true,(51373/250000)⟩⟩, .regular ⟨.polynomial 71,[305, 5, 19, 51, 20, 293, 285],⟨areaIndex (4,8,9),true,(218853/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(218853/1000000)⟩, ⟨areaIndex (0,1,7),true,(51373/250000)⟩, ⟨areaIndex (1,4,7),true,(679/5000)⟩,
   ⟨areaIndex (0,8,9),true,(4367/31250)⟩, ⟨areaIndex (5,7,9),true,(102769/1000000)⟩, ⟨areaIndex (3,5,8),true,(122727/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(11177/100000)⟩, ⟨areaIndex (2,5,8),true,(191141/1000000)⟩, ⟨areaIndex (0,5,9),true,(11593/100000)⟩,
   ⟨areaIndex (0,2,5),true,(52421/500000)⟩, ⟨areaIndex (2,3,4),true,(123/1000)⟩, ⟨areaIndex (2,5,7),true,(2649/15625)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 66,[14, 291, 299, 16, 18, 4, 47],⟨areaIndex (3,7,8),true,(78553/500000)⟩⟩, .regular ⟨.polynomial 67,[305, 292, 300, 16, 53, 5, 48],⟨areaIndex (4,7,8),true,(393/2500)⟩⟩,
   .regular ⟨.polynomial 25,[34, 8, 315],⟨areaIndex (0,1,4),true,(103179/250000)⟩⟩, .regular ⟨.polynomial 60,[4, 325, 314],⟨areaIndex (0,1,9),true,(97873/250000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 326, 302],⟨areaIndex (0,2,9),true,(187441/500000)⟩⟩, .regular ⟨.polynomial 27,[335, 8, 44],⟨areaIndex (0,3,9),true,(456351/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 36, 4],⟨areaIndex (0,4,7),true,(407579/1000000)⟩⟩, .regular ⟨.polynomial 62,[19, 321, 21],⟨areaIndex (1,2,3),true,(292231/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 10, 312],⟨areaIndex (1,2,4),true,(81279/250000)⟩⟩, .regular ⟨.polynomial 30,[23, 308, 8],⟨areaIndex (2,3,8),true,(353021/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[314, 309, 8],⟨areaIndex (2,4,8),true,(429/1250)⟩⟩, .regular ⟨.polynomial 33,[22, 309, 15],⟨areaIndex (2,5,9),true,(73061/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(73061/200000)⟩, ⟨areaIndex (2,4,8),true,(429/1250)⟩, ⟨areaIndex (2,3,8),true,(353021/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(81279/250000)⟩, ⟨areaIndex (1,2,3),true,(292231/1000000)⟩, ⟨areaIndex (0,4,7),true,(407579/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(456351/1000000)⟩, ⟨areaIndex (0,2,9),true,(187441/500000)⟩, ⟨areaIndex (0,1,9),true,(97873/250000)⟩,
   ⟨areaIndex (0,1,4),true,(103179/250000)⟩, ⟨areaIndex (4,7,8),true,(393/2500)⟩, ⟨areaIndex (3,7,8),true,(78553/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 36,[53, 12, 303],⟨areaIndex (4,5,9),true,(46881/100000)⟩⟩, .regular ⟨.polynomial 37,[35],⟨areaIndex (2,4,9),false,(146703/500000)⟩⟩,
   .regular ⟨.polynomial 37,[59],⟨areaIndex (2,4,5),false,(858213/1000000)⟩⟩, .regular ⟨.polynomial 38,[2],⟨areaIndex (2,5,9),false,(53119/100000)⟩⟩,
   .regular ⟨.polynomial 38,[4],⟨areaIndex (4,5,9),false,(126939/200000)⟩⟩, .support 39 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [314, 45] ⟨areaIndex (2,4,9),true,(144861/1000000)⟩,
   .regular ⟨.polynomial 41,[10],⟨areaIndex (1,2,5),true,(292231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[305, 9, 349, 50, 347, 41, 315],⟨areaIndex (4,5,8),true,(15707/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[305, 324, 13, 33, 44, 30],⟨areaIndex (2,3,7),true,(20851/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[306, 10, 27, 52, 15, 327, 314],⟨areaIndex (3,8,9),true,(234453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[306, 320, 344, 35, 346, 29, 313],⟨areaIndex (5,7,8),true,(107571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[8, 3, 30, 12, 14, 4],⟨areaIndex (1,2,8),true,(189273/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(189273/1000000)⟩, ⟨areaIndex (5,7,8),true,(107571/1000000)⟩, ⟨areaIndex (3,8,9),true,(234453/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(20851/200000)⟩, ⟨areaIndex (4,5,8),true,(15707/100000)⟩, ⟨areaIndex (1,2,5),true,(292231/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(144861/1000000)⟩, ⟨areaIndex (4,5,9),false,(126939/200000)⟩, ⟨areaIndex (2,5,9),false,(53119/100000)⟩,
   ⟨areaIndex (2,4,5),false,(858213/1000000)⟩, ⟨areaIndex (2,4,9),false,(146703/500000)⟩, ⟨areaIndex (4,5,9),true,(46881/100000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[9, 4, 31, 13, 9],⟨areaIndex (2,5,8),false,(357943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[53, 23, 324, 329, 16, 1],⟨areaIndex (1,2,7),true,(97263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[54, 24, 325, 330, 48, 33],⟨areaIndex (2,5,7),true,(169749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[53, 317, 325, 326, 36, 351, 35],⟨areaIndex (0,5,7),true,(1588/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[11, 319, 28, 8, 25, 368, 24],⟨areaIndex (0,1,8),true,(42743/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[12, 320, 29, 9, 52, 38, 24],⟨areaIndex (0,2,8),true,(264511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[13, 321, 30, 10, 23, 2, 352],⟨areaIndex (0,7,8),true,(14207/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[14, 322, 31, 11, 22, 12, 348],⟨areaIndex (1,2,8),true,(195709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[15, 323, 32, 12, 17, 14],⟨areaIndex (2,4,8),false,(121057/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[16, 324, 33, 13, 55, 21],⟨areaIndex (2,5,8),true,(96969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[17, 325, 34, 14, 20, 18],⟨areaIndex (2,8,9),false,(364893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[18, 326, 35, 15, 18],⟨areaIndex (4,8,9),false,(3077/8000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(3077/8000)⟩, ⟨areaIndex (2,8,9),false,(364893/1000000)⟩, ⟨areaIndex (2,5,8),true,(96969/500000)⟩,
   ⟨areaIndex (2,4,8),false,(121057/250000)⟩, ⟨areaIndex (1,2,8),true,(195709/1000000)⟩, ⟨areaIndex (0,7,8),true,(14207/100000)⟩,
   ⟨areaIndex (0,2,8),true,(264511/1000000)⟩, ⟨areaIndex (0,1,8),true,(42743/200000)⟩, ⟨areaIndex (0,5,7),true,(1588/15625)⟩,
   ⟨areaIndex (2,5,7),true,(169749/1000000)⟩, ⟨areaIndex (1,2,7),true,(97263/1000000)⟩, ⟨areaIndex (2,5,8),false,(357943/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 43,[5, 335],⟨areaIndex (0,2,3),true,(4637/6250)⟩⟩, .regular ⟨.polynomial 44,[6, 336],⟨areaIndex (0,2,4),true,(4637/6250)⟩⟩,
   .regular ⟨.polynomial 45,[337, 15],⟨areaIndex (2,4,5),true,(707421/1000000)⟩⟩, .regular ⟨.polynomial 48,[369, 42, 17],⟨areaIndex (0,3,9),true,(467197/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[14, 42, 344],⟨areaIndex (1,2,4),true,(326063/1000000)⟩⟩, .regular ⟨.polynomial 49,[20, 340, 40],⟨areaIndex (2,3,8),true,(354361/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 340, 46],⟨areaIndex (2,5,9),true,(182759/500000)⟩⟩, .regular ⟨.polynomial 63,[48, 21, 334],⟨areaIndex (3,5,9),true,(22509/50000)⟩⟩,
   .regular ⟨.polynomial 64,[24, 44, 335],⟨areaIndex (4,5,9),true,(468923/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 344, 15, 349, 12],⟨areaIndex (0,2,7),true,(193293/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[5, 345, 14, 350, 13],⟨areaIndex (1,2,7),true,(10021/100000)⟩⟩, .regular ⟨.polynomial 6,[8, 346, 351, 13, 14],⟨areaIndex (2,5,7),true,(173113/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(173113/1000000)⟩, ⟨areaIndex (1,2,7),true,(10021/100000)⟩, ⟨areaIndex (0,2,7),true,(193293/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(468923/1000000)⟩, ⟨areaIndex (3,5,9),true,(22509/50000)⟩, ⟨areaIndex (2,5,9),true,(182759/500000)⟩,
   ⟨areaIndex (2,3,8),true,(354361/1000000)⟩, ⟨areaIndex (1,2,4),true,(326063/1000000)⟩, ⟨areaIndex (0,3,9),true,(467197/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(707421/1000000)⟩, ⟨areaIndex (0,2,4),true,(4637/6250)⟩, ⟨areaIndex (0,2,3),true,(4637/6250)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 68,[9, 341, 30, 344, 31],⟨areaIndex (2,3,4),true,(62441/500000)⟩⟩, .regular ⟨.polynomial 53,[389, 10, 377, 30, 330],⟨areaIndex (0,2,5),true,(6591/62500)⟩⟩,
   .regular ⟨.polynomial 69,[0, 341, 374, 7, 25],⟨areaIndex (0,5,9),true,(122367/1000000)⟩⟩, .regular ⟨.polynomial 74,[40, 342, 348, 31, 15],⟨areaIndex (2,5,8),true,(196919/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[3, 376, 348, 22, 13, 382, 284],⟨areaIndex (0,4,8),true,(56231/500000)⟩⟩, .regular ⟨.polynomial 17,[384, 42, 377, 4, 383, 14, 338],⟨areaIndex (3,5,8),true,(124007/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[26, 36, 376, 15, 3, 358, 339],⟨areaIndex (5,7,9),true,(26059/250000)⟩⟩, .regular ⟨.polynomial 70,[379, 37, 346, 17, 4, 44, 40],⟨areaIndex (0,8,9),true,(14503/100000)⟩⟩,
   .regular ⟨.polynomial 56,[372, 8, 287, 37, 370, 17, 288],⟨areaIndex (1,4,7),true,(137099/1000000)⟩⟩, .regular ⟨.polynomial 75,[353, 355, 13, 361, 350, 9, 40],⟨areaIndex (2,3,7),true,(26239/250000)⟩⟩,
   .regular ⟨.polynomial 76,[38, 356, 349, 362, 13, 357, 22],⟨areaIndex (2,5,7),true,(21731/125000)⟩⟩, .regular ⟨.polynomial 57,[370, 29, 381, 27, 55, 358, 24],⟨areaIndex (0,1,7),true,(8683/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(8683/40000)⟩, ⟨areaIndex (2,5,7),true,(21731/125000)⟩, ⟨areaIndex (2,3,7),true,(26239/250000)⟩,
   ⟨areaIndex (1,4,7),true,(137099/1000000)⟩, ⟨areaIndex (0,8,9),true,(14503/100000)⟩, ⟨areaIndex (5,7,9),true,(26059/250000)⟩,
   ⟨areaIndex (3,5,8),true,(124007/1000000)⟩, ⟨areaIndex (0,4,8),true,(56231/500000)⟩, ⟨areaIndex (2,5,8),true,(196919/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(122367/1000000)⟩, ⟨areaIndex (0,2,5),true,(6591/62500)⟩, ⟨areaIndex (2,3,4),true,(62441/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 71,[366, 7, 20, 49, 55, 354, 346],⟨areaIndex (4,8,9),true,(57729/250000)⟩⟩, .regular ⟨.polynomial 66,[3, 352, 360, 17, 19, 6, 45],⟨areaIndex (3,7,8),true,(166729/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[366, 353, 361, 17, 51, 7, 46],⟨areaIndex (4,7,8),true,(165727/1000000)⟩⟩, .regular ⟨.polynomial 25,[34, 10, 376],⟨areaIndex (0,1,4),true,(419177/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[4, 386, 375],⟨areaIndex (0,1,9),true,(16123/40000)⟩⟩, .regular ⟨.polynomial 26,[19, 387, 363],⟨areaIndex (0,2,9),true,(379293/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[396, 10, 44],⟨areaIndex (0,3,9),true,(472483/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 36, 4],⟨areaIndex (0,4,7),true,(420259/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[21, 382, 10],⟨areaIndex (1,2,3),true,(149083/500000)⟩⟩, .regular ⟨.polynomial 29,[22, 12, 373],⟨areaIndex (1,2,4),true,(330309/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 369, 8],⟨areaIndex (2,3,8),true,(72937/200000)⟩⟩, .regular ⟨.polynomial 32,[375, 370, 8],⟨areaIndex (2,4,8),true,(351727/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(351727/1000000)⟩, ⟨areaIndex (2,3,8),true,(72937/200000)⟩, ⟨areaIndex (1,2,4),true,(330309/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(149083/500000)⟩, ⟨areaIndex (0,4,7),true,(420259/1000000)⟩, ⟨areaIndex (0,3,9),true,(472483/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(379293/1000000)⟩, ⟨areaIndex (0,1,9),true,(16123/40000)⟩, ⟨areaIndex (0,1,4),true,(419177/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(165727/1000000)⟩, ⟨areaIndex (3,7,8),true,(166729/1000000)⟩, ⟨areaIndex (4,8,9),true,(57729/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 33,[13, 370, 17],⟨areaIndex (2,5,9),true,(92771/250000)⟩⟩, .regular ⟨.polynomial 36,[53, 12, 364],⟨areaIndex (4,5,9),true,(240493/500000)⟩⟩,
   .regular ⟨.polynomial 37,[35],⟨areaIndex (2,4,9),false,(292579/1000000)⟩⟩, .regular ⟨.polynomial 37,[57],⟨areaIndex (2,4,5),false,(855139/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[2],⟨areaIndex (2,5,9),false,(259507/500000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (4,5,9),false,(157229/250000)⟩⟩,
   .support 39 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [375, 45] ⟨areaIndex (2,4,9),true,(146937/1000000)⟩, .regular ⟨.polynomial 41,[10],⟨areaIndex (1,2,5),true,(149083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[366, 9, 410, 50, 408, 41, 376],⟨areaIndex (4,5,8),true,(39289/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[366, 385, 13, 35, 44, 32],⟨areaIndex (2,3,7),true,(6603/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[367, 10, 29, 52, 367],⟨areaIndex (0,2,8),false,(104347/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[368, 11, 30, 53, 16, 389, 376],⟨areaIndex (3,8,9),true,(61101/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(61101/250000)⟩, ⟨areaIndex (0,2,8),false,(104347/250000)⟩, ⟨areaIndex (2,3,7),true,(6603/62500)⟩,
   ⟨areaIndex (4,5,8),true,(39289/250000)⟩, ⟨areaIndex (1,2,5),true,(149083/500000)⟩, ⟨areaIndex (2,4,9),true,(146937/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(157229/250000)⟩, ⟨areaIndex (2,5,9),false,(259507/500000)⟩, ⟨areaIndex (2,4,5),false,(855139/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(292579/1000000)⟩, ⟨areaIndex (4,5,9),true,(240493/500000)⟩, ⟨areaIndex (2,5,9),true,(92771/250000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[368, 382, 406, 38, 408, 32, 375],⟨areaIndex (5,7,8),true,(27107/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[9, 4, 33, 13, 15, 5],⟨areaIndex (1,2,8),true,(198701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[10, 5, 34, 14, 10],⟨areaIndex (2,5,8),false,(21641/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[54, 24, 386, 391, 17, 1],⟨areaIndex (1,2,7),true,(127/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[53, 378, 386, 387, 38, 412, 37],⟨areaIndex (0,5,7),true,(103659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[11, 380, 28, 8, 25, 429, 24],⟨areaIndex (0,1,8),true,(43743/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[12, 381, 29, 9, 52, 40, 24],⟨areaIndex (0,2,8),true,(267999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[13, 382, 30, 10, 23, 2, 413],⟨areaIndex (0,7,8),true,(72653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[14, 383, 31, 11, 22, 12, 409],⟨areaIndex (1,2,8),true,(203421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[15, 384, 32, 12, 17, 14],⟨areaIndex (2,4,8),false,(119571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[16, 385, 33, 13, 55, 21],⟨areaIndex (2,5,8),true,(24667/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[17, 386, 34, 14, 20, 18],⟨areaIndex (2,8,9),false,(177919/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(177919/500000)⟩, ⟨areaIndex (2,5,8),true,(24667/125000)⟩, ⟨areaIndex (2,4,8),false,(119571/250000)⟩,
   ⟨areaIndex (1,2,8),true,(203421/1000000)⟩, ⟨areaIndex (0,7,8),true,(72653/500000)⟩, ⟨areaIndex (0,2,8),true,(267999/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(43743/200000)⟩, ⟨areaIndex (0,5,7),true,(103659/1000000)⟩, ⟨areaIndex (1,2,7),true,(127/1250)⟩,
   ⟨areaIndex (2,5,8),false,(21641/62500)⟩, ⟨areaIndex (1,2,8),true,(198701/1000000)⟩, ⟨areaIndex (5,7,8),true,(27107/250000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[18, 387, 35, 15, 18],⟨areaIndex (4,8,9),false,(9469/25000)⟩⟩, .regular ⟨.polynomial 44,[5, 396],⟨areaIndex (0,2,4),true,(186289/250000)⟩⟩,
   .regular ⟨.polynomial 45,[397, 13],⟨areaIndex (2,4,5),true,(354139/500000)⟩⟩, .regular ⟨.polynomial 48,[429, 43, 15],⟨areaIndex (0,3,9),true,(241217/500000)⟩⟩,
   .regular ⟨.polynomial 72,[12, 43, 404],⟨areaIndex (1,2,4),true,(331699/1000000)⟩⟩, .regular ⟨.polynomial 49,[19, 400, 39],⟨areaIndex (2,3,8),true,(365377/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[48, 18, 393],⟨areaIndex (3,5,9),true,(461411/1000000)⟩⟩, .regular ⟨.polynomial 64,[22, 42, 394],⟨areaIndex (4,5,9),true,(30067/62500)⟩⟩,
   .regular ⟨.polynomial 5,[6, 403, 13, 408, 10],⟨areaIndex (0,2,7),true,(197003/1000000)⟩⟩, .regular ⟨.polynomial 73,[4, 404, 12, 409, 11],⟨areaIndex (1,2,7),true,(104051/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 405, 410, 11, 12],⟨areaIndex (2,5,7),true,(44023/250000)⟩⟩, .regular ⟨.polynomial 68,[8, 400, 28, 403, 29],⟨areaIndex (2,3,4),true,(126463/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(126463/1000000)⟩, ⟨areaIndex (2,5,7),true,(44023/250000)⟩, ⟨areaIndex (1,2,7),true,(104051/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(197003/1000000)⟩, ⟨areaIndex (4,5,9),true,(30067/62500)⟩, ⟨areaIndex (3,5,9),true,(461411/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(365377/1000000)⟩, ⟨areaIndex (1,2,4),true,(331699/1000000)⟩, ⟨areaIndex (0,3,9),true,(241217/500000)⟩,
   ⟨areaIndex (2,4,5),true,(354139/500000)⟩, ⟨areaIndex (0,2,4),true,(186289/250000)⟩, ⟨areaIndex (4,8,9),false,(9469/25000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 53,[448, 9, 436, 28, 389],⟨areaIndex (0,2,5),true,(26543/250000)⟩⟩, .regular ⟨.polynomial 69,[0, 400, 433, 36, 22],⟨areaIndex (0,5,9),true,(16023/125000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 401, 37, 29, 32],⟨areaIndex (2,5,8),true,(197463/1000000)⟩⟩, .regular ⟨.polynomial 77,[441, 0, 435, 9, 28],⟨areaIndex (3,5,8),true,(3919/31250)⟩⟩,
   .regular ⟨.polynomial 74,[40, 403, 409, 31, 15],⟨areaIndex (2,5,8),true,(1617/8000)⟩⟩, .regular ⟨.polynomial 55,[5, 437, 409, 22, 14, 443, 345],⟨areaIndex (0,4,8),true,(11307/100000)⟩⟩,
   .regular ⟨.polynomial 18,[25, 35, 436, 15, 4, 418, 399],⟨areaIndex (5,7,9),true,(52759/500000)⟩⟩, .regular ⟨.polynomial 70,[439, 36, 406, 17, 5, 43, 39],⟨areaIndex (0,8,9),true,(74871/500000)⟩⟩,
   .regular ⟨.polynomial 56,[432, 9, 347, 36, 430, 17, 348],⟨areaIndex (1,4,7),true,(69201/500000)⟩⟩, .regular ⟨.polynomial 75,[413, 415, 14, 421, 410, 10, 39],⟨areaIndex (2,3,7),true,(54011/500000)⟩⟩,
   .regular ⟨.polynomial 76,[37, 416, 409, 422, 14, 417, 21],⟨areaIndex (2,5,7),true,(22443/125000)⟩⟩, .regular ⟨.polynomial 57,[430, 28, 441, 26, 54, 418, 23],⟨areaIndex (0,1,7),true,(228553/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(228553/1000000)⟩, ⟨areaIndex (2,5,7),true,(22443/125000)⟩, ⟨areaIndex (2,3,7),true,(54011/500000)⟩,
   ⟨areaIndex (1,4,7),true,(69201/500000)⟩, ⟨areaIndex (0,8,9),true,(74871/500000)⟩, ⟨areaIndex (5,7,9),true,(52759/500000)⟩,
   ⟨areaIndex (0,4,8),true,(11307/100000)⟩, ⟨areaIndex (2,5,8),true,(1617/8000)⟩, ⟨areaIndex (3,5,8),true,(3919/31250)⟩,
   ⟨areaIndex (2,5,8),true,(197463/1000000)⟩, ⟨areaIndex (0,5,9),true,(16023/125000)⟩, ⟨areaIndex (0,2,5),true,(26543/250000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 71,[426, 6, 20, 48, 54, 414, 406],⟨areaIndex (4,8,9),true,(24193/100000)⟩⟩, .regular ⟨.polynomial 66,[3, 412, 420, 18, 19, 6, 44],⟨areaIndex (3,7,8),true,(176317/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[426, 413, 421, 18, 50, 7, 45],⟨areaIndex (4,7,8),true,(174373/1000000)⟩⟩, .regular ⟨.polynomial 25,[33, 9, 436],⟨areaIndex (0,1,4),true,(84957/200000)⟩⟩,
   .regular ⟨.polynomial 60,[4, 446, 435],⟨areaIndex (0,1,9),true,(414553/1000000)⟩⟩, .regular ⟨.polynomial 26,[20, 447, 423],⟨areaIndex (0,2,9),true,(383003/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[456, 10, 42],⟨areaIndex (0,3,9),true,(243573/500000)⟩⟩, .regular ⟨.polynomial 28,[13, 35, 4],⟨areaIndex (0,4,7),true,(432749/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[22, 442, 10],⟨areaIndex (1,2,3),true,(305073/1000000)⟩⟩, .regular ⟨.polynomial 29,[23, 12, 433],⟨areaIndex (1,2,4),true,(335453/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 429, 8],⟨areaIndex (2,3,8),true,(377339/1000000)⟩⟩, .regular ⟨.polynomial 31,[59, 18, 50],⟨areaIndex (2,4,5),true,(22219/31250)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(22219/31250)⟩, ⟨areaIndex (2,3,8),true,(377339/1000000)⟩, ⟨areaIndex (1,2,4),true,(335453/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(305073/1000000)⟩, ⟨areaIndex (0,4,7),true,(432749/1000000)⟩, ⟨areaIndex (0,3,9),true,(243573/500000)⟩,
   ⟨areaIndex (0,2,9),true,(383003/1000000)⟩, ⟨areaIndex (0,1,9),true,(414553/1000000)⟩, ⟨areaIndex (0,1,4),true,(84957/200000)⟩,
   ⟨areaIndex (4,7,8),true,(174373/1000000)⟩, ⟨areaIndex (3,7,8),true,(176317/1000000)⟩, ⟨areaIndex (4,8,9),true,(24193/100000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 32,[436, 431, 9],⟨areaIndex (2,4,8),true,(360373/1000000)⟩⟩, .regular ⟨.polynomial 33,[14, 431, 18],⟨areaIndex (2,5,9),true,(189031/500000)⟩⟩,
   .regular ⟨.polynomial 36,[53, 13, 425],⟨areaIndex (4,5,9),true,(246043/500000)⟩⟩, .regular ⟨.polynomial 37,[3],⟨areaIndex (2,4,9),false,(9031/31250)⟩⟩,
   .regular ⟨.polynomial 37,[57],⟨areaIndex (2,4,5),false,(853063/1000000)⟩⟩, .regular ⟨.polynomial 38,[2],⟨areaIndex (2,5,9),false,(253957/500000)⟩⟩,
   .regular ⟨.polynomial 38,[4],⟨areaIndex (4,5,9),false,(310969/500000)⟩⟩, .support 39 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [436, 45] ⟨areaIndex (2,4,9),true,(74279/500000)⟩,
   .regular ⟨.polynomial 41,[11],⟨areaIndex (1,2,5),true,(305073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[427, 10, 471, 50, 469, 9, 437],⟨areaIndex (4,5,8),true,(157531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[427, 9, 28, 51, 427],⟨areaIndex (0,2,8),false,(204067/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[428, 10, 29, 52, 16, 449, 436],⟨areaIndex (3,8,9),true,(254119/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(254119/1000000)⟩, ⟨areaIndex (0,2,8),false,(204067/500000)⟩, ⟨areaIndex (4,5,8),true,(157531/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(305073/1000000)⟩, ⟨areaIndex (2,4,9),true,(74279/500000)⟩, ⟨areaIndex (4,5,9),false,(310969/500000)⟩,
   ⟨areaIndex (2,5,9),false,(253957/500000)⟩, ⟨areaIndex (2,4,5),false,(853063/1000000)⟩, ⟨areaIndex (2,4,9),false,(9031/31250)⟩,
   ⟨areaIndex (4,5,9),true,(246043/500000)⟩, ⟨areaIndex (2,5,9),true,(189031/500000)⟩, ⟨areaIndex (2,4,8),true,(360373/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[7, 2, 31, 11, 14, 3],⟨areaIndex (1,2,8),true,(208359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[8, 3, 32, 12, 8],⟨areaIndex (2,5,8),false,(335159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[52, 23, 445, 450, 16, 1],⟨areaIndex (1,2,7),true,(105741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[51, 437, 445, 446, 38, 471, 37],⟨areaIndex (0,5,7),true,(52819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[9, 439, 27, 6, 24, 488, 23],⟨areaIndex (0,1,8),true,(112029/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[10, 440, 28, 7, 51, 40, 23],⟨areaIndex (0,2,8),true,(271839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[11, 441, 29, 8, 22, 2, 472],⟨areaIndex (0,7,8),true,(148719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[12, 442, 30, 9, 21, 10, 468],⟨areaIndex (1,2,8),true,(211749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[13, 443, 31, 10, 15, 12],⟨areaIndex (2,4,8),false,(235901/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[14, 444, 32, 11, 17, 15],⟨areaIndex (2,8,9),false,(346529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[15, 445, 33, 12, 15],⟨areaIndex (4,8,9),false,(371407/1000000)⟩⟩, .regular ⟨.polynomial 44,[4, 454],⟨areaIndex (0,2,4),true,(748569/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(748569/1000000)⟩, ⟨areaIndex (4,8,9),false,(371407/1000000)⟩, ⟨areaIndex (2,8,9),false,(346529/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(235901/500000)⟩, ⟨areaIndex (1,2,8),true,(211749/1000000)⟩, ⟨areaIndex (0,7,8),true,(148719/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(271839/1000000)⟩, ⟨areaIndex (0,1,8),true,(112029/500000)⟩, ⟨areaIndex (0,5,7),true,(52819/500000)⟩,
   ⟨areaIndex (1,2,7),true,(105741/1000000)⟩, ⟨areaIndex (2,5,8),false,(335159/1000000)⟩, ⟨areaIndex (1,2,8),true,(208359/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 48,[486, 40, 12],⟨areaIndex (0,3,9),true,(496861/1000000)⟩⟩, .regular ⟨.polynomial 72,[10, 40, 461],⟨areaIndex (1,2,4),true,(337143/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[25, 45, 16],⟨areaIndex (2,4,5),true,(720029/1000000)⟩⟩, .regular ⟨.polynomial 63,[47, 15, 450],⟨areaIndex (3,5,9),true,(472527/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[18, 39, 451],⟨areaIndex (4,5,9),true,(492461/1000000)⟩⟩, .regular ⟨.polynomial 5,[5, 460, 11, 465, 8],⟨areaIndex (0,2,7),true,(201139/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[4, 461, 10, 466, 9],⟨areaIndex (1,2,7),true,(21639/200000)⟩⟩, .regular ⟨.polynomial 6,[4, 462, 467, 50, 10],⟨areaIndex (2,5,7),true,(181771/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[5, 457, 24, 460, 25],⟨areaIndex (2,3,4),true,(64941/500000)⟩⟩, .regular ⟨.polynomial 53,[505, 6, 493, 24, 446],⟨areaIndex (0,2,5),true,(5407/50000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 457, 490, 32, 20],⟨areaIndex (0,5,9),true,(134911/1000000)⟩⟩, .regular ⟨.polynomial 54,[8, 458, 33, 25, 28],⟨areaIndex (2,5,8),true,(203427/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(203427/1000000)⟩, ⟨areaIndex (0,5,9),true,(134911/1000000)⟩, ⟨areaIndex (0,2,5),true,(5407/50000)⟩,
   ⟨areaIndex (2,3,4),true,(64941/500000)⟩, ⟨areaIndex (2,5,7),true,(181771/1000000)⟩, ⟨areaIndex (1,2,7),true,(21639/200000)⟩,
   ⟨areaIndex (0,2,7),true,(201139/1000000)⟩, ⟨areaIndex (4,5,9),true,(492461/1000000)⟩, ⟨areaIndex (3,5,9),true,(472527/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(720029/1000000)⟩, ⟨areaIndex (1,2,4),true,(337143/1000000)⟩, ⟨areaIndex (0,3,9),true,(496861/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 77,[498, 0, 492, 37, 25],⟨areaIndex (3,5,8),true,(132337/1000000)⟩⟩, .regular ⟨.polynomial 74,[36, 460, 466, 27, 14],⟨areaIndex (2,5,8),true,(208573/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 494, 466, 20, 11, 500, 402],⟨areaIndex (0,4,8),true,(115019/1000000)⟩⟩, .regular ⟨.polynomial 18,[23, 31, 493, 12, 4, 475, 456],⟨areaIndex (5,7,9),true,(107991/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[496, 32, 463, 16, 5, 39, 35],⟨areaIndex (0,8,9),true,(38699/250000)⟩⟩, .regular ⟨.polynomial 56,[489, 9, 404, 32, 487, 14, 405],⟨areaIndex (1,4,7),true,(70709/500000)⟩⟩,
   .regular ⟨.polynomial 75,[470, 472, 14, 478, 467, 10, 35],⟨areaIndex (2,3,7),true,(22349/200000)⟩⟩, .regular ⟨.polynomial 76,[33, 473, 466, 479, 14, 474, 20],⟨areaIndex (2,5,7),true,(46511/250000)⟩⟩,
   .regular ⟨.polynomial 57,[487, 26, 498, 24, 51, 475, 22],⟨areaIndex (0,1,7),true,(241039/1000000)⟩⟩, .regular ⟨.polynomial 71,[483, 6, 20, 44, 51, 471, 463],⟨areaIndex (4,8,9),true,(126521/500000)⟩⟩,
   .regular ⟨.polynomial 66,[3, 469, 477, 18, 47, 6, 40],⟨areaIndex (3,7,8),true,(187209/1000000)⟩⟩, .regular ⟨.polynomial 67,[483, 470, 478, 18, 46, 7, 41],⟨areaIndex (4,7,8),true,(9191/50000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(9191/50000)⟩, ⟨areaIndex (3,7,8),true,(187209/1000000)⟩, ⟨areaIndex (4,8,9),true,(126521/500000)⟩,
   ⟨areaIndex (0,1,7),true,(241039/1000000)⟩, ⟨areaIndex (2,5,7),true,(46511/250000)⟩, ⟨areaIndex (2,3,7),true,(22349/200000)⟩,
   ⟨areaIndex (1,4,7),true,(70709/500000)⟩, ⟨areaIndex (0,8,9),true,(38699/250000)⟩, ⟨areaIndex (5,7,9),true,(107991/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(115019/1000000)⟩, ⟨areaIndex (2,5,8),true,(208573/1000000)⟩, ⟨areaIndex (3,5,8),true,(132337/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 25,[31, 9, 493],⟨areaIndex (0,1,4),true,(432077/1000000)⟩⟩, .regular ⟨.polynomial 60,[4, 503, 492],⟨areaIndex (0,1,9),true,(427039/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 504, 480],⟨areaIndex (0,2,9),true,(387139/1000000)⟩⟩, .regular ⟨.polynomial 27,[513, 10, 39],⟨areaIndex (0,3,9),true,(100383/200000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 33, 4],⟨areaIndex (0,4,7),true,(223779/500000)⟩⟩, .regular ⟨.polynomial 62,[22, 499, 10],⟨areaIndex (1,2,3),true,(15647/50000)⟩⟩,
   .regular ⟨.polynomial 29,[23, 12, 490],⟨areaIndex (1,2,4),true,(342613/1000000)⟩⟩, .regular ⟨.polynomial 30,[12, 486, 8],⟨areaIndex (2,3,8),true,(195977/500000)⟩⟩,
   .regular ⟨.polynomial 31,[55, 18, 46],⟨areaIndex (2,4,5),true,(726477/1000000)⟩⟩, .regular ⟨.polynomial 32,[493, 488, 9],⟨areaIndex (2,4,8),true,(18491/50000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 488, 18],⟨areaIndex (2,5,9),true,(77407/200000)⟩⟩, .regular ⟨.polynomial 36,[49, 13, 482],⟨areaIndex (4,5,9),true,(503573/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(503573/1000000)⟩, ⟨areaIndex (2,5,9),true,(77407/200000)⟩, ⟨areaIndex (2,4,8),true,(18491/50000)⟩,
   ⟨areaIndex (2,4,5),true,(726477/1000000)⟩, ⟨areaIndex (2,3,8),true,(195977/500000)⟩, ⟨areaIndex (1,2,4),true,(342613/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(15647/50000)⟩, ⟨areaIndex (0,4,7),true,(223779/500000)⟩, ⟨areaIndex (0,3,9),true,(100383/200000)⟩,
   ⟨areaIndex (0,2,9),true,(387139/1000000)⟩, ⟨areaIndex (0,1,9),true,(427039/1000000)⟩, ⟨areaIndex (0,1,4),true,(432077/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 37,[3],⟨areaIndex (2,4,9),false,(273523/1000000)⟩⟩, .regular ⟨.polynomial 37,[53],⟨areaIndex (2,4,5),false,(425721/500000)⟩⟩,
   .regular ⟨.polynomial 38,[2],⟨areaIndex (2,5,9),false,(496427/1000000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (4,5,9),false,(122593/200000)⟩⟩,
   .support 39 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [493, 43] ⟨areaIndex (2,4,9),true,(75163/500000)⟩, .regular ⟨.polynomial 41,[11],⟨areaIndex (1,2,5),true,(15647/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[484, 10, 528, 48, 526, 9, 494],⟨areaIndex (4,5,8),true,(79573/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[484, 9, 28, 49, 484],⟨areaIndex (0,2,8),false,(198369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[485, 10, 29, 50, 16, 506, 493],⟨areaIndex (3,8,9),true,(264539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[7, 2, 31, 11, 14, 3],⟨areaIndex (1,2,8),true,(54963/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[8, 3, 32, 12, 8],⟨areaIndex (2,5,8),false,(80619/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[50, 23, 502, 507, 16, 1],⟨areaIndex (1,2,7),true,(110871/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(110871/1000000)⟩, ⟨areaIndex (2,5,8),false,(80619/250000)⟩, ⟨areaIndex (1,2,8),true,(54963/250000)⟩,
   ⟨areaIndex (3,8,9),true,(264539/1000000)⟩, ⟨areaIndex (0,2,8),false,(198369/500000)⟩, ⟨areaIndex (4,5,8),true,(79573/500000)⟩,
   ⟨areaIndex (1,2,5),true,(15647/50000)⟩, ⟨areaIndex (2,4,9),true,(75163/500000)⟩, ⟨areaIndex (4,5,9),false,(122593/200000)⟩,
   ⟨areaIndex (2,5,9),false,(496427/1000000)⟩, ⟨areaIndex (2,4,5),false,(425721/500000)⟩, ⟨areaIndex (2,4,9),false,(273523/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[50, 494, 502, 503, 38, 528, 37],⟨areaIndex (0,5,7),true,(108311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[9, 496, 27, 6, 24, 545, 23],⟨areaIndex (0,1,8),true,(57793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[10, 497, 28, 7, 50, 40, 23],⟨areaIndex (0,2,8),true,(17359/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[11, 498, 29, 8, 22, 2, 529],⟨areaIndex (0,7,8),true,(76557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[12, 499, 30, 9, 21, 10, 525],⟨areaIndex (1,2,8),true,(110833/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[13, 500, 31, 10, 15, 12],⟨areaIndex (2,4,8),false,(57771/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[14, 501, 32, 11, 21, 19],⟨areaIndex (2,5,8),true,(210709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[15, 502, 33, 12, 18, 16],⟨areaIndex (2,8,9),false,(333719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[16, 503, 34, 13, 16],⟨areaIndex (4,8,9),false,(360819/1000000)⟩⟩, .regular ⟨.polynomial 0,[6, 42, 23],⟨areaIndex (0,2,4),true,(762583/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[544, 41, 13],⟨areaIndex (0,3,9),true,(102467/200000)⟩⟩, .regular ⟨.polynomial 72,[11, 41, 519],⟨areaIndex (1,2,4),true,(345289/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(345289/1000000)⟩, ⟨areaIndex (0,3,9),true,(102467/200000)⟩, ⟨areaIndex (0,2,4),true,(762583/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(360819/1000000)⟩, ⟨areaIndex (2,8,9),false,(333719/1000000)⟩, ⟨areaIndex (2,5,8),true,(210709/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(57771/125000)⟩, ⟨areaIndex (1,2,8),true,(110833/500000)⟩, ⟨areaIndex (0,7,8),true,(76557/500000)⟩,
   ⟨areaIndex (0,2,8),true,(17359/62500)⟩, ⟨areaIndex (0,1,8),true,(57793/250000)⟩, ⟨areaIndex (0,5,7),true,(108311/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 78,[26, 5, 17],⟨areaIndex (2,4,5),true,(29587/40000)⟩⟩, .regular ⟨.polynomial 63,[48, 16, 508],⟨areaIndex (3,5,9),true,(122469/250000)⟩⟩,
   .regular ⟨.polynomial 64,[19, 40, 509],⟨areaIndex (4,5,9),true,(126297/250000)⟩⟩, .regular ⟨.polynomial 5,[5, 518, 12, 523, 9],⟨areaIndex (0,2,7),true,(10467/50000)⟩⟩,
   .regular ⟨.polynomial 73,[4, 519, 11, 524, 10],⟨areaIndex (1,2,7),true,(22817/200000)⟩⟩, .regular ⟨.polynomial 6,[4, 520, 525, 10, 11],⟨areaIndex (2,5,7),true,(191241/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[5, 515, 25, 518, 26],⟨areaIndex (2,3,4),true,(16879/125000)⟩⟩, .regular ⟨.polynomial 53,[563, 6, 551, 25, 504],⟨areaIndex (0,2,5),true,(111043/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 515, 548, 33, 21],⟨areaIndex (0,5,9),true,(71821/500000)⟩⟩, .regular ⟨.polynomial 54,[8, 516, 34, 26, 29],⟨areaIndex (2,5,8),true,(212711/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[556, 0, 550, 38, 26],⟨areaIndex (3,5,8),true,(7087/50000)⟩⟩, .regular ⟨.polynomial 74,[37, 518, 524, 28, 14],⟨areaIndex (2,5,8),true,(109189/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(109189/500000)⟩, ⟨areaIndex (3,5,8),true,(7087/50000)⟩, ⟨areaIndex (2,5,8),true,(212711/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(71821/500000)⟩, ⟨areaIndex (0,2,5),true,(111043/1000000)⟩, ⟨areaIndex (2,3,4),true,(16879/125000)⟩,
   ⟨areaIndex (2,5,7),true,(191241/1000000)⟩, ⟨areaIndex (1,2,7),true,(22817/200000)⟩, ⟨areaIndex (0,2,7),true,(10467/50000)⟩,
   ⟨areaIndex (4,5,9),true,(126297/250000)⟩, ⟨areaIndex (3,5,9),true,(122469/250000)⟩, ⟨areaIndex (2,4,5),true,(29587/40000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 55,[5, 552, 524, 21, 11, 558, 460],⟨areaIndex (0,4,8),true,(118167/1000000)⟩⟩, .regular ⟨.polynomial 18,[24, 32, 551, 12, 4, 533, 514],⟨areaIndex (5,7,9),true,(27913/250000)⟩⟩,
   .regular ⟨.polynomial 70,[554, 33, 521, 16, 5, 40, 36],⟨areaIndex (0,8,9),true,(20263/125000)⟩⟩, .regular ⟨.polynomial 56,[547, 9, 462, 33, 545, 14, 463],⟨areaIndex (1,4,7),true,(29207/200000)⟩⟩,
   .regular ⟨.polynomial 75,[528, 530, 14, 536, 525, 10, 36],⟨areaIndex (2,3,7),true,(2349/20000)⟩⟩, .regular ⟨.polynomial 76,[34, 531, 524, 537, 14, 532, 20],⟨areaIndex (2,5,7),true,(122/625)⟩⟩,
   .regular ⟨.polynomial 57,[545, 27, 556, 25, 52, 533, 22],⟨areaIndex (0,1,7),true,(12909/50000)⟩⟩, .regular ⟨.polynomial 71,[541, 6, 20, 45, 52, 529, 521],⟨areaIndex (4,8,9),true,(132749/500000)⟩⟩,
   .regular ⟨.polynomial 66,[3, 527, 535, 18, 48, 6, 41],⟨areaIndex (3,7,8),true,(20193/100000)⟩⟩, .regular ⟨.polynomial 67,[541, 528, 536, 18, 47, 7, 42],⟨areaIndex (4,7,8),true,(4881/25000)⟩⟩,
   .regular ⟨.polynomial 25,[32, 9, 551],⟨areaIndex (0,1,4),true,(442339/1000000)⟩⟩, .regular ⟨.polynomial 60,[4, 561, 550],⟨areaIndex (0,1,9),true,(22209/50000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(22209/50000)⟩, ⟨areaIndex (0,1,4),true,(442339/1000000)⟩, ⟨areaIndex (4,7,8),true,(4881/25000)⟩,
   ⟨areaIndex (3,7,8),true,(20193/100000)⟩, ⟨areaIndex (4,8,9),true,(132749/500000)⟩, ⟨areaIndex (0,1,7),true,(12909/50000)⟩,
   ⟨areaIndex (2,5,7),true,(122/625)⟩, ⟨areaIndex (2,3,7),true,(2349/20000)⟩, ⟨areaIndex (1,4,7),true,(29207/200000)⟩,
   ⟨areaIndex (0,8,9),true,(20263/125000)⟩, ⟨areaIndex (5,7,9),true,(27913/250000)⟩, ⟨areaIndex (0,4,8),true,(118167/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 79,[33, 11, 50],⟨areaIndex (0,2,4),true,(765731/1000000)⟩⟩, .regular ⟨.polynomial 79,[526, 12, 51],⟨areaIndex (0,2,8),false,(39359/100000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 564, 540],⟨areaIndex (0,2,9),true,(19767/50000)⟩⟩, .regular ⟨.polynomial 80,[1, 12, 31],⟨areaIndex (0,2,9),false,(113041/200000)⟩⟩,
   .regular ⟨.polynomial 27,[574, 13, 43],⟨areaIndex (0,3,9),true,(519643/1000000)⟩⟩, .regular ⟨.polynomial 28,[16, 37, 7],⟨areaIndex (0,4,7),true,(466521/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[17, 15, 10],⟨areaIndex (0,4,9),true,(545769/1000000)⟩⟩, .regular ⟨.polynomial 62,[26, 561, 14],⟨areaIndex (1,2,3),true,(64907/200000)⟩⟩,
   .regular ⟨.polynomial 29,[27, 16, 552],⟨areaIndex (1,2,4),true,(2207/6250)⟩⟩, .regular ⟨.polynomial 30,[16, 548, 12],⟨areaIndex (2,3,8),true,(20619/50000)⟩⟩,
   .regular ⟨.polynomial 31,[60, 22, 51],⟨areaIndex (2,4,5),true,(46709/62500)⟩⟩, .regular ⟨.polynomial 32,[555, 550, 13],⟨areaIndex (2,4,8),true,(9531/25000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(9531/25000)⟩, ⟨areaIndex (2,4,5),true,(46709/62500)⟩, ⟨areaIndex (2,3,8),true,(20619/50000)⟩,
   ⟨areaIndex (1,2,4),true,(2207/6250)⟩, ⟨areaIndex (1,2,3),true,(64907/200000)⟩, ⟨areaIndex (0,4,9),true,(545769/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(466521/1000000)⟩, ⟨areaIndex (0,3,9),true,(519643/1000000)⟩, ⟨areaIndex (0,2,9),false,(113041/200000)⟩,
   ⟨areaIndex (0,2,9),true,(19767/50000)⟩, ⟨areaIndex (0,2,8),false,(39359/100000)⟩, ⟨areaIndex (0,2,4),true,(765731/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 33,[18, 550, 22],⟨areaIndex (2,5,9),true,(99963/250000)⟩⟩, .regular ⟨.polynomial 36,[54, 17, 544],⟨areaIndex (4,5,9),true,(129411/250000)⟩⟩,
   .regular ⟨.polynomial 37,[3],⟨areaIndex (2,4,9),false,(15791/62500)⟩⟩, .regular ⟨.polynomial 37,[58],⟨areaIndex (2,4,5),false,(424837/500000)⟩⟩,
   .regular ⟨.polynomial 38,[2],⟨areaIndex (2,5,9),false,(120589/250000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (4,5,9),false,(150037/250000)⟩⟩,
   .support 39 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [555, 48] ⟨areaIndex (2,4,9),true,(76477/500000)⟩, .regular ⟨.polynomial 41,[11],⟨areaIndex (1,2,5),true,(64907/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[546, 10, 590, 53, 588, 9, 556],⟨areaIndex (4,5,8),true,(6453/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[546, 9, 32, 54, 546],⟨areaIndex (0,2,8),false,(38217/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[547, 10, 33, 55, 17, 568, 555],⟨areaIndex (3,8,9),true,(138751/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[19, 561, 585, 43, 587, 35, 554],⟨areaIndex (5,7,8),true,(113629/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(113629/1000000)⟩, ⟨areaIndex (3,8,9),true,(138751/500000)⟩, ⟨areaIndex (0,2,8),false,(38217/100000)⟩,
   ⟨areaIndex (4,5,8),true,(6453/40000)⟩, ⟨areaIndex (1,2,5),true,(64907/200000)⟩, ⟨areaIndex (2,4,9),true,(76477/500000)⟩,
   ⟨areaIndex (4,5,9),false,(150037/250000)⟩, ⟨areaIndex (2,5,9),false,(120589/250000)⟩, ⟨areaIndex (2,4,5),false,(424837/500000)⟩,
   ⟨areaIndex (2,4,9),false,(15791/62500)⟩, ⟨areaIndex (4,5,9),true,(129411/250000)⟩, ⟨areaIndex (2,5,9),true,(99963/250000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[8, 3, 36, 12, 15, 4],⟨areaIndex (1,2,8),true,(59093/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[9, 4, 37, 13, 9],⟨areaIndex (2,5,8),false,(307109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[10, 5, 38, 14, 11, 9],⟨areaIndex (2,8,9),false,(331737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[57, 29, 566, 571, 26, 60],⟨areaIndex (0,2,7),true,(209973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[58, 30, 567, 572, 19, 3],⟨areaIndex (1,2,7),true,(5931/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[2, 559, 567, 568, 45, 593, 44],⟨areaIndex (0,5,7),true,(22451/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[3, 560, 568, 569, 47, 564, 563],⟨areaIndex (3,4,7),true,(104783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[13, 562, 35, 10, 32, 611, 31],⟨areaIndex (0,1,8),true,(120767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[14, 563, 36, 11, 31, 48, 29],⟨areaIndex (0,2,8),true,(72229/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[15, 564, 37, 12, 27, 3, 595],⟨areaIndex (0,7,8),true,(159399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[16, 565, 38, 13, 18, 15],⟨areaIndex (2,4,8),false,(112123/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[17, 566, 39, 14, 24, 22],⟨areaIndex (2,5,8),true,(223293/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(223293/1000000)⟩, ⟨areaIndex (2,4,8),false,(112123/250000)⟩, ⟨areaIndex (0,7,8),true,(159399/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(72229/250000)⟩, ⟨areaIndex (0,1,8),true,(120767/500000)⟩, ⟨areaIndex (3,4,7),true,(104783/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(22451/200000)⟩, ⟨areaIndex (1,2,7),true,(5931/50000)⟩, ⟨areaIndex (0,2,7),true,(209973/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(331737/1000000)⟩, ⟨areaIndex (2,5,8),false,(307109/1000000)⟩, ⟨areaIndex (1,2,8),true,(59093/250000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[18, 567, 40, 15, 21, 19],⟨areaIndex (2,8,9),false,(3171/10000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[19, 568, 41, 16, 19],⟨areaIndex (4,8,9),false,(345823/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[564, 5, 608],⟨areaIndex (2,3,8),false,(50873/100000)⟩⟩, .regular ⟨.polynomial 0,[6, 50, 27],⟨areaIndex (0,2,4),true,(788323/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 602, 578],⟨areaIndex (0,2,9),true,(395973/1000000)⟩⟩, .regular ⟨.polynomial 48,[611, 50, 18],⟨areaIndex (0,3,9),true,(266303/500000)⟩⟩,
   .regular ⟨.polynomial 72,[13, 50, 586],⟨areaIndex (1,2,4),true,(71531/200000)⟩⟩, .regular ⟨.polynomial 78,[31, 7, 22],⟨areaIndex (2,4,5),true,(382929/500000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 588, 583],⟨areaIndex (4,7,8),false,(65623/250000)⟩⟩, .regular ⟨.polynomial 63,[58, 22, 576],⟨areaIndex (3,5,9),true,(256121/500000)⟩⟩,
   .regular ⟨.polynomial 83,[25, 48, 22],⟨areaIndex (4,5,7),true,(235097/500000)⟩⟩, .regular ⟨.polynomial 64,[26, 51, 578],⟨areaIndex (4,5,9),true,(519823/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(519823/1000000)⟩, ⟨areaIndex (4,5,7),true,(235097/500000)⟩, ⟨areaIndex (3,5,9),true,(256121/500000)⟩,
   ⟨areaIndex (4,7,8),false,(65623/250000)⟩, ⟨areaIndex (2,4,5),true,(382929/500000)⟩, ⟨areaIndex (1,2,4),true,(71531/200000)⟩,
   ⟨areaIndex (0,3,9),true,(266303/500000)⟩, ⟨areaIndex (0,2,9),true,(395973/1000000)⟩, ⟨areaIndex (0,2,4),true,(788323/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(50873/100000)⟩, ⟨areaIndex (4,8,9),false,(345823/1000000)⟩, ⟨areaIndex (2,8,9),false,(3171/10000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 84,[5, 12, 28, 36, 32],⟨areaIndex (1,2,8),true,(119803/500000)⟩⟩, .regular ⟨.polynomial 73,[6, 588, 0, 593, 14],⟨areaIndex (1,2,7),true,(15481/125000)⟩⟩,
   .regular ⟨.polynomial 85,[38, 583, 31, 584, 12],⟨areaIndex (2,3,4),true,(143657/1000000)⟩⟩, .regular ⟨.polynomial 53,[631, 7, 619, 31, 572],⟨areaIndex (0,2,5),true,(28757/250000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 583, 616, 39, 26],⟨areaIndex (0,5,9),true,(77959/500000)⟩⟩, .regular ⟨.polynomial 54,[9, 584, 40, 32, 35],⟨areaIndex (2,5,8),true,(113081/500000)⟩⟩,
   .regular ⟨.polynomial 86,[598, 30, 593, 7, 9],⟨areaIndex (2,5,7),true,(103423/500000)⟩⟩, .regular ⟨.polynomial 87,[22, 589, 625, 43, 16],⟨areaIndex (0,4,8),true,(122509/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[626, 2, 620, 46, 34],⟨areaIndex (3,5,8),true,(155387/1000000)⟩⟩, .regular ⟨.polynomial 88,[1, 3, 621, 45, 35],⟨areaIndex (4,5,8),true,(20659/125000)⟩⟩,
   .regular ⟨.polynomial 74,[46, 589, 595, 0, 20],⟨areaIndex (2,5,8),true,(235861/1000000)⟩⟩, .regular ⟨.polynomial 55,[8, 623, 595, 26, 15, 629, 531],⟨areaIndex (0,4,8),true,(61441/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(61441/500000)⟩, ⟨areaIndex (2,5,8),true,(235861/1000000)⟩, ⟨areaIndex (4,5,8),true,(20659/125000)⟩,
   ⟨areaIndex (3,5,8),true,(155387/1000000)⟩, ⟨areaIndex (0,4,8),true,(122509/1000000)⟩, ⟨areaIndex (2,5,7),true,(103423/500000)⟩,
   ⟨areaIndex (2,5,8),true,(113081/500000)⟩, ⟨areaIndex (0,5,9),true,(77959/500000)⟩, ⟨areaIndex (0,2,5),true,(28757/250000)⟩,
   ⟨areaIndex (2,3,4),true,(143657/1000000)⟩, ⟨areaIndex (1,2,7),true,(15481/125000)⟩, ⟨areaIndex (1,2,8),true,(119803/500000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 18,[30, 41, 622, 16, 7, 604, 585],⟨areaIndex (5,7,9),true,(29179/250000)⟩⟩, .regular ⟨.polynomial 70,[625, 42, 592, 21, 8, 49, 45],⟨areaIndex (0,8,9),true,(34597/200000)⟩⟩,
   .regular ⟨.polynomial 56,[618, 7, 31, 42, 616, 18, 534],⟨areaIndex (1,4,7),true,(153189/1000000)⟩⟩, .regular ⟨.polynomial 89,[3, 601, 1, 607, 56, 602, 25],⟨areaIndex (0,2,7),true,(45267/200000)⟩⟩,
   .regular ⟨.polynomial 75,[600, 602, 18, 608, 597, 9, 46],⟨areaIndex (2,3,7),true,(62921/500000)⟩⟩, .regular ⟨.polynomial 76,[7, 603, 596, 609, 17, 604, 27],⟨areaIndex (2,5,7),true,(6539/31250)⟩⟩,
   .regular ⟨.polynomial 57,[617, 33, 628, 17, 66, 605, 29],⟨areaIndex (0,1,7),true,(71319/250000)⟩⟩, .regular ⟨.polynomial 71,[613, 7, 25, 55, 26, 601, 593],⟨areaIndex (4,8,9),true,(282159/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[28, 599, 56, 15, 8, 55, 50],⟨areaIndex (0,2,8),true,(75769/250000)⟩⟩, .regular ⟨.polynomial 66,[4, 600, 608, 23, 59, 8, 52],⟨areaIndex (3,7,8),true,(27851/125000)⟩⟩,
   .regular ⟨.polynomial 67,[614, 601, 609, 22, 58, 9, 53],⟨areaIndex (4,7,8),true,(210403/1000000)⟩⟩, .regular ⟨.polynomial 25,[39, 11, 624],⟨areaIndex (0,1,4),true,(57177/125000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(57177/125000)⟩, ⟨areaIndex (4,7,8),true,(210403/1000000)⟩, ⟨areaIndex (3,7,8),true,(27851/125000)⟩,
   ⟨areaIndex (0,2,8),true,(75769/250000)⟩, ⟨areaIndex (4,8,9),true,(282159/1000000)⟩, ⟨areaIndex (0,1,7),true,(71319/250000)⟩,
   ⟨areaIndex (2,5,7),true,(6539/31250)⟩, ⟨areaIndex (2,3,7),true,(62921/500000)⟩, ⟨areaIndex (0,2,7),true,(45267/200000)⟩,
   ⟨areaIndex (1,4,7),true,(153189/1000000)⟩, ⟨areaIndex (0,8,9),true,(34597/200000)⟩, ⟨areaIndex (5,7,9),true,(29179/250000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 60,[5, 634, 623],⟨areaIndex (0,1,9),true,(117819/250000)⟩⟩, .regular ⟨.polynomial 91,[4, 643, 63],⟨areaIndex (0,2,3),true,(101057/125000)⟩⟩,
   .regular ⟨.polynomial 91,[600, 5, 644],⟨areaIndex (2,3,8),false,(49457/100000)⟩⟩, .regular ⟨.polynomial 79,[6, 15, 63],⟨areaIndex (0,2,4),true,(403599/500000)⟩⟩,
   .regular ⟨.polynomial 79,[601, 16, 64],⟨areaIndex (0,2,8),false,(75491/200000)⟩⟩, .regular ⟨.polynomial 26,[13, 639, 615],⟨areaIndex (0,2,9),true,(82467/200000)⟩⟩,
   .regular ⟨.polynomial 80,[1, 16, 41],⟨areaIndex (0,2,9),false,(52157/100000)⟩⟩, .regular ⟨.polynomial 61,[649, 45, 9],⟨areaIndex (0,3,7),true,(475207/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[650, 18, 57],⟨areaIndex (0,3,9),true,(543487/1000000)⟩⟩, .regular ⟨.polynomial 28,[21, 47, 10],⟨areaIndex (0,4,7),true,(123171/250000)⟩⟩,
   .regular ⟨.polynomial 62,[32, 636, 17],⟨areaIndex (1,2,3),true,(34269/100000)⟩⟩, .regular ⟨.polynomial 29,[33, 20, 627],⟨areaIndex (1,2,4),true,(370037/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(370037/1000000)⟩, ⟨areaIndex (1,2,3),true,(34269/100000)⟩, ⟨areaIndex (0,4,7),true,(123171/250000)⟩,
   ⟨areaIndex (0,3,9),true,(543487/1000000)⟩, ⟨areaIndex (0,3,7),true,(475207/1000000)⟩, ⟨areaIndex (0,2,9),false,(52157/100000)⟩,
   ⟨areaIndex (0,2,9),true,(82467/200000)⟩, ⟨areaIndex (0,2,8),false,(75491/200000)⟩, ⟨areaIndex (0,2,4),true,(403599/500000)⟩,
   ⟨areaIndex (2,3,8),false,(49457/100000)⟩, ⟨areaIndex (0,2,3),true,(101057/125000)⟩, ⟨areaIndex (0,1,9),true,(117819/250000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 92,[74, 25, 27],⟨areaIndex (2,3,5),true,(200907/250000)⟩⟩, .regular ⟨.polynomial 30,[20, 624, 15],⟨areaIndex (2,3,8),true,(8833/20000)⟩⟩,
   .regular ⟨.polynomial 31,[74, 27, 28],⟨areaIndex (2,4,5),true,(782373/1000000)⟩⟩, .regular ⟨.polynomial 32,[631, 626, 16],⟨areaIndex (2,4,8),true,(396403/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 626, 27],⟨areaIndex (2,5,9),true,(104741/250000)⟩⟩, .regular ⟨.polynomial 93,[32, 66, 620],⟨areaIndex (3,5,9),true,(525889/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[32, 19, 66],⟨areaIndex (4,5,7),true,(61163/125000)⟩⟩, .regular ⟨.polynomial 36,[33, 23, 622],⟨areaIndex (4,5,9),true,(540431/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[73],⟨areaIndex (2,4,5),false,(423523/500000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (4,5,9),false,(145259/250000)⟩⟩,
   .support 39 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [631, 59] ⟨areaIndex (2,4,9),true,(39171/250000)⟩, .regular ⟨.polynomial 41,[12],⟨areaIndex (1,2,5),true,(34269/100000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(34269/100000)⟩, ⟨areaIndex (2,4,9),true,(39171/250000)⟩, ⟨areaIndex (4,5,9),false,(145259/250000)⟩,
   ⟨areaIndex (2,4,5),false,(423523/500000)⟩, ⟨areaIndex (4,5,9),true,(540431/1000000)⟩, ⟨areaIndex (4,5,7),true,(61163/125000)⟩,
   ⟨areaIndex (3,5,9),true,(525889/1000000)⟩, ⟨areaIndex (2,5,9),true,(104741/250000)⟩, ⟨areaIndex (2,4,8),true,(396403/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(782373/1000000)⟩, ⟨areaIndex (2,3,8),true,(8833/20000)⟩, ⟨areaIndex (2,3,5),true,(200907/250000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 94,[9],⟨areaIndex (2,3,4),false,(217627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[623, 11, 667, 28, 622, 46],⟨areaIndex (2,4,8),false,(8813/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[19, 636, 660, 34, 662, 39, 629],⟨areaIndex (5,7,8),true,(118473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[24, 29, 638, 34, 14, 40],⟨areaIndex (2,5,7),true,(21113/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 9, 0, 644, 646, 633, 10],⟨areaIndex (3,7,9),true,(8783/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[8, 43, 42, 13, 17, 5],⟨areaIndex (1,2,8),true,(26341/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[9, 44, 43, 14, 574, 638],⟨areaIndex (3,5,8),false,(204089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 45, 44, 15, 649, 636, 13],⟨areaIndex (3,8,9),true,(9237/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[11, 46, 45, 16, 11],⟨areaIndex (4,5,8),false,(107391/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[12, 47, 46, 17, 10, 13],⟨areaIndex (4,8,9),true,(283483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[8, 35, 645, 650, 30, 37],⟨areaIndex (0,2,7),true,(9373/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[9, 36, 646, 651, 23, 5],⟨areaIndex (1,2,7),true,(13369/100000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(13369/100000)⟩, ⟨areaIndex (0,2,7),true,(9373/40000)⟩, ⟨areaIndex (4,8,9),true,(283483/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(107391/500000)⟩, ⟨areaIndex (3,8,9),true,(9237/31250)⟩, ⟨areaIndex (3,5,8),false,(204089/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(26341/100000)⟩, ⟨areaIndex (3,7,9),true,(8783/62500)⟩, ⟨areaIndex (2,5,7),true,(21113/100000)⟩,
   ⟨areaIndex (5,7,8),true,(118473/1000000)⟩, ⟨areaIndex (2,4,8),false,(8813/20000)⟩, ⟨areaIndex (2,3,4),false,(217627/1000000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 37, 647, 652, 21, 49],⟨areaIndex (2,5,7),true,(2149/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[11, 38, 648, 653, 581, 645, 6],⟨areaIndex (3,5,7),false,(273799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[12, 39, 649, 654, 17, 5],⟨areaIndex (4,5,7),false,(106967/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 12, 40, 53, 27, 15, 3],⟨areaIndex (1,2,8),true,(33533/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[18, 643, 6, 54, 40, 692, 39],⟨areaIndex (0,1,8),true,(129463/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[19, 644, 7, 55, 37, 61, 35],⟨areaIndex (0,2,8),true,(310383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[20, 645, 8, 56, 27, 25],⟨areaIndex (2,5,8),true,(244397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,5, true⟩,[21, 646, 9, 57, 21],⟨areaIndex (4,5,8),false,(204553/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(204553/1000000)⟩, ⟨areaIndex (2,5,8),true,(244397/1000000)⟩, ⟨areaIndex (0,2,8),true,(310383/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(129463/500000)⟩, ⟨areaIndex (1,2,8),true,(33533/125000)⟩, ⟨areaIndex (4,5,7),false,(106967/200000)⟩,
   ⟨areaIndex (3,5,7),false,(273799/500000)⟩, ⟨areaIndex (2,5,7),true,(2149/10000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(71319/250000)⟩, ⟨areaIndex (0,1,8),true,(129463/500000)⟩,
   ⟨areaIndex (0,1,9),true,(117819/250000)⟩, ⟨areaIndex (0,2,3),true,(101057/125000)⟩, ⟨areaIndex (0,2,4),true,(403599/500000)⟩,
   ⟨areaIndex (0,2,7),true,(9373/40000)⟩, ⟨areaIndex (0,2,8),true,(310383/1000000)⟩, ⟨areaIndex (0,2,9),true,(82467/200000)⟩,
   ⟨areaIndex (0,3,7),true,(475207/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(543487/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(123171/250000)⟩, ⟨areaIndex (1,2,7),true,(13369/100000)⟩, ⟨areaIndex (1,2,8),true,(33533/125000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(143657/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(217627/1000000)⟩, ⟨areaIndex (2,3,8),true,(8833/20000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(423523/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(396403/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(2149/10000)⟩, ⟨areaIndex (2,5,8),true,(244397/1000000)⟩, ⟨areaIndex (2,5,9),true,(104741/250000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(273799/500000)⟩, ⟨areaIndex (3,7,9),true,(8783/62500)⟩,
   ⟨areaIndex (3,8,9),true,(9237/31250)⟩, ⟨areaIndex (4,5,7),true,(61163/125000)⟩, ⟨areaIndex (4,5,7),false,(106967/200000)⟩,
   ⟨areaIndex (4,5,8),false,(204553/1000000)⟩, ⟨areaIndex (4,5,9),false,(145259/250000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hsub : exported.all (state52.contains) = true := by decide +kernel
  intro e he
  exact hb53 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmpppmmStage0
