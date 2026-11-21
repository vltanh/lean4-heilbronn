module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmppppm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppppmStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((233203/1000000),(721/1000)), ((121283/1000000),(589857/1000000)), ((93/250),(881479/1000000)), ((26459/62500),(907/1000)), ((89403/500000),(198393/250000)), ((32909/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((180033/500000),(872321/1000000)), ((3823/31250),(570307/1000000)), ((121283/1000000),(679329/1000000)), ((349263/1000000),(895721/1000000)), ((71/100),(1)), ((30583/250000),(56077/100000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(405819/500000)⟩, ⟨areaIndex (2,5,9),false,(20915161/25000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(401613479/500000000)⟩, ⟨areaIndex (1,5,9),false,(94672886791/100000000000)⟩, ⟨areaIndex (1,4,5),false,(198393/250000)⟩,
   ⟨areaIndex (1,3,5),false,(988720681/1000000000)⟩, ⟨areaIndex (1,3,4),false,(53397811443/62500000000)⟩, ⟨areaIndex (0,3,5),false,(766797/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(16534861/25000000)⟩, ⟨areaIndex (0,1,9),false,(70156682491/100000000000)⟩, ⟨areaIndex (0,1,5),false,(452300578029/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(415356701/500000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(75983863/250000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (405819/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (20915161/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (401613479/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (94672886791/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (198393/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (988720681/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (53397811443/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (766797/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (16534861/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (70156682491/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (452300578029/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (415356701/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (75983863/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 0 7 2 3 5 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 9 2 3 4 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 0 4 7 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 0 5 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 2 4 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 4 3 5 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 1 3 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 7 1 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 5 9 2 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 9 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 8 9 0 2 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,1,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((219417/250000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,1,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,1,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,1,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,2,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,2,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,4,7) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,3,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,3,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,5,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,8,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (3,5,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (4,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,0,3,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 1 3 0 2 4 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 3 5 2 4 8 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,2,7,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (1,3,4,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,4,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (2,3,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (2,4,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (4,5,8,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (0,2,3) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (0,3,4) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (0,4,9) 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (2,3,4) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 1 7 2 3 5 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 2 4 3 5 8 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,1,7,9)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (0,3,4,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def terms70 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation71 : Relation := .fan (1,4,9) 7

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def terms74 : SignedPoly := [((-1),[(0,1,4),(0,4,7)]), ((-1023/1000),[(0,1,4)]), ((1023/1000),[(0,1,7)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation75 : Relation := .plucker ⟨1,0,2,4,7⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .fan (2,3,8) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (4,5,9) 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 4 8 0 1 2 3

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (0,2,4,8)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (1,5,9) 7

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 5 8 1 3 4 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 5 9 0 1 4 8

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (0,1,4,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 5 9 2 3 7 8

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .affine (1,3,7,8)

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 0 7 2 5 8 9

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (0,2,3,7)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (0,2,4,7)

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .affine (0,4,7,9)

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .affine (1,5,7,9)

def clause95 : Clause := [(relation95.index facts true).getD []]

def terms96 : SignedPoly := [((-1),[(2,3,9),(3,7,9)]), ((1023/1000),[(2,3,9)]), ((-1023/1000),[(2,7,9)])]

def clause96 : Clause := [(terms96.index facts).getD []]

theorem clause96_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause96).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms96 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 7) (e := 3) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms96,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   clause70_holds S hs,
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   clause74_holds S hs,
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   clause96_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[65, 20, 59, 32, 2],⟨areaIndex (0,3,9),true,(114713/1000000)⟩⟩, .regular ⟨.polynomial 1,[52, 21, 45, 33, 3],⟨areaIndex (1,3,9),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[65, 22, 61, 30, 4],⟨areaIndex (0,5,9),true,(107507/1000000)⟩⟩, .regular ⟨.polynomial 3,[47, 16, 42, 24, 3],⟨areaIndex (1,5,8),true,(111489/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 17, 32, 25, 4],⟨areaIndex (2,5,8),true,(111489/1000000)⟩⟩, .regular ⟨.polynomial 5,[40, 57, 25, 67, 37, 59, 6],⟨areaIndex (0,3,7),true,(237/2000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 58, 36, 5, 40, 61, 15],⟨areaIndex (3,4,7),true,(94591/1000000)⟩⟩, .regular ⟨.polynomial 7,[64, 5, 59, 52, 62, 50, 19],⟨areaIndex (4,7,9),true,(93949/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 6, 60, 52, 5, 51, 20],⟨areaIndex (5,7,9),true,(100223/1000000)⟩⟩, .regular ⟨.polynomial 9,[40, 52, 27, 60, 39, 53, 16],⟨areaIndex (2,5,7),true,(136283/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[31, 50, 23, 55, 30, 51, 15],⟨areaIndex (3,8,9),true,(98089/1000000)⟩⟩, .regular ⟨.polynomial 11,[55, 41, 33, 61, 54, 42, 14],⟨areaIndex (1,5,7),true,(453/3125)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(453/3125)⟩, ⟨areaIndex (3,8,9),true,(98089/1000000)⟩, ⟨areaIndex (2,5,7),true,(136283/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(100223/1000000)⟩, ⟨areaIndex (4,7,9),true,(93949/1000000)⟩, ⟨areaIndex (3,4,7),true,(94591/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(237/2000)⟩, ⟨areaIndex (2,5,8),true,(111489/1000000)⟩, ⟨areaIndex (1,5,8),true,(111489/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(107507/1000000)⟩, ⟨areaIndex (1,3,9),true,(93731/1000000)⟩, ⟨areaIndex (0,3,9),true,(114713/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[63, 30, 56, 42, 61, 5, 14],⟨areaIndex (1,4,7),true,(102843/1000000)⟩⟩, .regular ⟨.polynomial 13,[49, 4, 43, 33, 47, 29, 14],⟨areaIndex (3,4,7),true,(23863/250000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 66, 73, 51, 82, 33, 26],⟨areaIndex (5,7,9),true,(5967/50000)⟩⟩, .regular ⟨.polynomial 15,[80, 28, 74, 41, 78, 4, 17],⟨areaIndex (0,8,9),true,(59679/500000)⟩⟩,
   .regular ⟨.polynomial 16,[83, 10, 59],⟨areaIndex (0,1,3),true,(609/2000)⟩⟩, .regular ⟨.polynomial 17,[73, 1, 31],⟨areaIndex (0,4,9),true,(152679/500000)⟩⟩,
   .regular ⟨.polynomial 18,[59, 14, 35],⟨areaIndex (1,4,5),true,(297489/1000000)⟩⟩, .regular ⟨.polynomial 19,[53, 49, 5],⟨areaIndex (2,3,4),true,(70363/250000)⟩⟩,
   .regular ⟨.polynomial 20,[49, 15, 37],⟨areaIndex (2,4,5),true,(297489/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 48, 6],⟨areaIndex (2,5,9),true,(348623/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[43, 11, 35],⟨areaIndex (3,5,9),true,(284089/1000000)⟩⟩, .regular ⟨.polynomial 23,[83],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (3,5,9),true,(284089/1000000)⟩, ⟨areaIndex (2,5,9),true,(348623/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(297489/1000000)⟩, ⟨areaIndex (2,3,4),true,(70363/250000)⟩, ⟨areaIndex (1,4,5),true,(297489/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(152679/500000)⟩, ⟨areaIndex (0,1,3),true,(609/2000)⟩, ⟨areaIndex (0,8,9),true,(59679/500000)⟩,
   ⟨areaIndex (5,7,9),true,(5967/50000)⟩, ⟨areaIndex (3,4,7),true,(23863/250000)⟩, ⟨areaIndex (1,4,7),true,(102843/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[7],⟨areaIndex (0,3,4),false,(1391/2000)⟩⟩, .regular ⟨.polynomial 24,[94],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,9),false,(702511/1000000)⟩⟩, .regular ⟨.polynomial 26,[43],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (4,5,9),false,(651377/1000000)⟩⟩, .regular ⟨.polynomial 27,[54],⟨areaIndex (3,5,9),false,(196167/250000)⟩⟩,
   .regular ⟨.polynomial 28,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 28,[66],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 29,[12],⟨areaIndex (2,4,5),false,(179637/250000)⟩⟩, .regular ⟨.polynomial 29,[12],⟨areaIndex (2,3,4),false,(702511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[10, 77, 28, 101, 95, 80, 66],⟨areaIndex (2,7,9),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[44, 0, 87, 97, 95, 15, 58],⟨areaIndex (3,4,7),true,(152399/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(152399/1000000)⟩, ⟨areaIndex (2,7,9),true,(116991/1000000)⟩, ⟨areaIndex (2,3,4),false,(702511/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(179637/250000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (3,5,9),false,(196167/250000)⟩, ⟨areaIndex (4,5,9),false,(651377/1000000)⟩, ⟨areaIndex (2,5,9),false,(721/1000)⟩,
   ⟨areaIndex (2,4,9),false,(702511/1000000)⟩, ⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,3,4),false,(1391/2000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[45, 1, 88, 98, 95, 71, 13],⟨areaIndex (3,5,7),true,(338069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[46, 2, 89, 99, 95, 70, 26],⟨areaIndex (3,7,8),true,(119869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[47, 3, 90, 100, 91, 33, 51],⟨areaIndex (5,7,8),true,(95599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[14, 63, 95, 97, 15, 13],⟨areaIndex (1,3,8),false,(624591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[48, 61, 93, 98, 92, 59, 25],⟨areaIndex (7,8,9),true,(48097/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[47, 4, 29, 84, 15, 22],⟨areaIndex (1,4,7),false,(23667/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[48, 5, 30, 85, 93, 77],⟨areaIndex (2,3,7),true,(97077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 5, 81, 86, 111, 102, 96],⟨areaIndex (0,5,7),true,(60347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 6, 82, 87, 90, 76, 70],⟨areaIndex (2,7,9),true,(60347/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[50, 62, 41, 86, 93, 75, 35],⟨areaIndex (2,7,8),true,(12259/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 10, 76, 3, 95, 90, 27],⟨areaIndex (1,5,7),true,(200819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[13, 11, 77, 4, 94, 89, 88],⟨areaIndex (1,7,8),true,(117623/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(117623/1000000)⟩, ⟨areaIndex (1,5,7),true,(200819/1000000)⟩, ⟨areaIndex (2,7,8),true,(12259/125000)⟩,
   ⟨areaIndex (2,7,9),true,(60347/500000)⟩, ⟨areaIndex (0,5,7),true,(60347/500000)⟩, ⟨areaIndex (2,3,7),true,(97077/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(23667/62500)⟩, ⟨areaIndex (7,8,9),true,(48097/500000)⟩, ⟨areaIndex (1,3,8),false,(624591/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(95599/1000000)⟩, ⟨areaIndex (3,7,8),true,(119869/1000000)⟩, ⟨areaIndex (3,5,7),true,(338069/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[14, 12, 78, 5, 17, 73],⟨areaIndex (3,5,7),false,(81093/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[15, 13, 79, 6, 16, 17],⟨areaIndex (4,5,7),false,(564641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[17, 67, 45, 79, 82, 73, 27],⟨areaIndex (3,8,9),true,(29433/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[24, 43, 6, 81, 121, 120, 117],⟨areaIndex (0,1,7),true,(74789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[22, 65, 1, 73, 87, 30],⟨areaIndex (2,5,8),true,(123573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 14, 68, 70, 76, 30, 72],⟨areaIndex (3,8,9),true,(124473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[25, 67, 68, 71, 123, 122, 120],⟨areaIndex (0,1,8),true,(2283/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[26, 68, 69, 72, 119, 118, 116],⟨areaIndex (0,2,8),true,(2283/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[27, 69, 70, 73, 113, 12, 108],⟨areaIndex (0,7,8),true,(12351/100000)⟩⟩, .regular ⟨.polynomial 30,[9, 18],⟨areaIndex (1,3,5),true,(90009/125000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 19],⟨areaIndex (2,3,5),true,(700521/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 53, 102],⟨areaIndex (0,1,3),true,(180539/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(180539/500000)⟩, ⟨areaIndex (2,3,5),true,(700521/1000000)⟩, ⟨areaIndex (1,3,5),true,(90009/125000)⟩,
   ⟨areaIndex (0,7,8),true,(12351/100000)⟩, ⟨areaIndex (0,2,8),true,(2283/15625)⟩, ⟨areaIndex (0,1,8),true,(2283/15625)⟩,
   ⟨areaIndex (3,8,9),true,(124473/1000000)⟩, ⟨areaIndex (2,5,8),true,(123573/1000000)⟩, ⟨areaIndex (0,1,7),true,(74789/500000)⟩,
   ⟨areaIndex (3,8,9),true,(29433/250000)⟩, ⟨areaIndex (4,5,7),false,(564641/1000000)⟩, ⟨areaIndex (3,5,7),false,(81093/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[5, 116, 101],⟨areaIndex (0,1,4),true,(20757/62500)⟩⟩, .regular ⟨.polynomial 34,[9, 113, 98],⟨areaIndex (0,1,9),true,(167789/500000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 118, 91],⟨areaIndex (0,2,4),true,(20757/62500)⟩⟩, .regular ⟨.polynomial 36,[125, 115, 18],⟨areaIndex (0,2,9),true,(153347/500000)⟩⟩,
   .regular ⟨.polynomial 37,[120, 7, 79],⟨areaIndex (0,4,7),true,(30951/100000)⟩⟩, .regular ⟨.polynomial 38,[108, 52, 29],⟨areaIndex (1,3,4),true,(174121/500000)⟩⟩,
   .regular ⟨.polynomial 39,[109, 18, 28],⟨areaIndex (1,3,8),true,(82623/250000)⟩⟩, .regular ⟨.polynomial 40,[96, 14, 84],⟨areaIndex (2,4,5),true,(309573/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[98, 23, 60],⟨areaIndex (2,4,9),true,(307643/1000000)⟩⟩, .regular ⟨.polynomial 42,[59, 24, 54],⟨areaIndex (2,5,9),true,(376317/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[24, 25, 29],⟨areaIndex (2,8,9),true,(3937/12500)⟩⟩, .regular ⟨.polynomial 44,[92, 17, 84],⟨areaIndex (3,5,9),true,(310473/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(310473/1000000)⟩, ⟨areaIndex (2,8,9),true,(3937/12500)⟩, ⟨areaIndex (2,5,9),true,(376317/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(307643/1000000)⟩, ⟨areaIndex (2,4,5),true,(309573/1000000)⟩, ⟨areaIndex (1,3,8),true,(82623/250000)⟩,
   ⟨areaIndex (1,3,4),true,(174121/500000)⟩, ⟨areaIndex (0,4,7),true,(30951/100000)⟩, ⟨areaIndex (0,2,9),true,(153347/500000)⟩,
   ⟨areaIndex (0,2,4),true,(20757/62500)⟩, ⟨areaIndex (0,1,9),true,(167789/500000)⟩, ⟨areaIndex (0,1,4),true,(20757/62500)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[89, 87, 33],⟨areaIndex (4,5,7),true,(281599/1000000)⟩⟩, .regular ⟨.polynomial 46,[143, 15, 141, 124, 49],⟨areaIndex (1,2,5),true,(26219/250000)⟩⟩,
   .regular ⟨.polynomial 47,[137, 106, 10, 15, 46],⟨areaIndex (0,2,3),true,(154989/500000)⟩⟩, .regular ⟨.polynomial 48,[1, 107, 121, 16, 47],⟨areaIndex (1,2,3),true,(51943/500000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 39, 119, 17, 82],⟨areaIndex (2,3,7),true,(25353/250000)⟩⟩, .regular ⟨.polynomial 1,[1, 5, 19, 109, 46],⟨areaIndex (1,3,9),true,(54697/500000)⟩⟩,
   .regular ⟨.polynomial 50,[146, 19, 137, 4, 84],⟨areaIndex (0,2,5),true,(19097/200000)⟩⟩, .regular ⟨.polynomial 51,[21, 40, 32, 100, 30],⟨areaIndex (1,5,8),true,(67449/500000)⟩⟩,
   .regular ⟨.polynomial 4,[21, 93, 10, 101, 50],⟨areaIndex (2,5,8),true,(31907/250000)⟩⟩, .regular ⟨.polynomial 52,[29, 111, 16, 129, 39],⟨areaIndex (0,2,7),true,(112749/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[23, 134, 10, 0, 114, 38, 54],⟨areaIndex (0,3,7),true,(154477/1000000)⟩⟩, .regular ⟨.polynomial 53,[20, 126, 113, 23, 18, 7, 57],⟨areaIndex (0,2,7),true,(16751/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(16751/125000)⟩, ⟨areaIndex (0,3,7),true,(154477/1000000)⟩, ⟨areaIndex (0,2,7),true,(112749/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(31907/250000)⟩, ⟨areaIndex (1,5,8),true,(67449/500000)⟩, ⟨areaIndex (0,2,5),true,(19097/200000)⟩,
   ⟨areaIndex (1,3,9),true,(54697/500000)⟩, ⟨areaIndex (2,3,7),true,(25353/250000)⟩, ⟨areaIndex (1,2,3),true,(51943/500000)⟩,
   ⟨areaIndex (0,2,3),true,(154989/500000)⟩, ⟨areaIndex (1,2,5),true,(26219/250000)⟩, ⟨areaIndex (4,5,7),true,(281599/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 7,[19, 6, 136, 18, 66, 127, 60],⟨areaIndex (4,7,9),true,(65633/500000)⟩⟩, .regular ⟨.polynomial 9,[17, 128, 12, 9, 115, 27, 59],⟨areaIndex (2,5,7),true,(34677/200000)⟩⟩,
   .regular ⟨.polynomial 54,[115, 14, 15, 111, 17, 107, 55],⟨areaIndex (4,8,9),true,(95673/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 14, 29, 117, 13, 51, 56],⟨areaIndex (1,4,7),true,(30927/250000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 140, 147, 125, 156, 107, 64],⟨areaIndex (5,7,9),true,(140863/1000000)⟩⟩, .regular ⟨.polynomial 15,[14, 102, 148, 18, 10, 35, 58],⟨areaIndex (0,8,9),true,(141771/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[38, 7, 133],⟨areaIndex (0,1,3),true,(79411/200000)⟩⟩, .regular ⟨.polynomial 55,[7, 143, 46],⟨areaIndex (0,2,9),true,(173851/500000)⟩⟩,
   .regular ⟨.polynomial 17,[148, 2, 5],⟨areaIndex (0,4,9),true,(82611/250000)⟩⟩, .regular ⟨.polynomial 56,[136, 5, 57],⟨areaIndex (1,3,4),true,(369107/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[135, 14, 111],⟨areaIndex (1,4,5),true,(160449/500000)⟩⟩, .regular ⟨.polynomial 57,[7, 132, 10],⟨areaIndex (1,4,9),true,(173987/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(173987/500000)⟩, ⟨areaIndex (1,4,5),true,(160449/500000)⟩, ⟨areaIndex (1,3,4),true,(369107/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(82611/250000)⟩, ⟨areaIndex (0,2,9),true,(173851/500000)⟩, ⟨areaIndex (0,1,3),true,(79411/200000)⟩,
   ⟨areaIndex (0,8,9),true,(141771/1000000)⟩, ⟨areaIndex (5,7,9),true,(140863/1000000)⟩, ⟨areaIndex (1,4,7),true,(30927/250000)⟩,
   ⟨areaIndex (4,8,9),true,(95673/1000000)⟩, ⟨areaIndex (2,5,7),true,(34677/200000)⟩, ⟨areaIndex (4,7,9),true,(65633/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 19,[19, 126, 60],⟨areaIndex (2,3,4),true,(346811/1000000)⟩⟩, .regular ⟨.polynomial 58,[20, 51, 59],⟨areaIndex (2,3,8),true,(319353/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[127, 17, 115],⟨areaIndex (2,4,5),true,(78407/250000)⟩⟩, .regular ⟨.polynomial 59,[129, 54, 14],⟨areaIndex (2,4,9),true,(1078/3125)⟩⟩,
   .regular ⟨.polynomial 21,[14, 55, 11],⟨areaIndex (2,5,9),true,(217471/500000)⟩⟩, .regular ⟨.polynomial 60,[118, 14, 114],⟨areaIndex (4,5,9),true,(281673/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11],⟨areaIndex (0,3,4),false,(120589/200000)⟩⟩, .regular ⟨.polynomial 24,[9],⟨areaIndex (0,1,4),false,(630893/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[43],⟨areaIndex (1,3,4),false,(41743/62500)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (2,4,9),false,(171593/250000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (2,5,9),false,(718327/1000000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (4,5,9),false,(282529/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(282529/500000)⟩, ⟨areaIndex (2,5,9),false,(718327/1000000)⟩, ⟨areaIndex (2,4,9),false,(171593/250000)⟩,
   ⟨areaIndex (1,3,4),false,(41743/62500)⟩, ⟨areaIndex (0,1,4),false,(630893/1000000)⟩, ⟨areaIndex (0,3,4),false,(120589/200000)⟩,
   ⟨areaIndex (4,5,9),true,(281673/1000000)⟩, ⟨areaIndex (2,5,9),true,(217471/500000)⟩, ⟨areaIndex (2,4,9),true,(1078/3125)⟩,
   ⟨areaIndex (2,4,5),true,(78407/250000)⟩, ⟨areaIndex (2,3,8),true,(319353/1000000)⟩, ⟨areaIndex (2,3,4),true,(346811/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 28,[49],⟨areaIndex (3,4,5),false,(299479/1000000)⟩⟩, .regular ⟨.polynomial 29,[12],⟨areaIndex (2,4,5),false,(653189/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[11],⟨areaIndex (2,3,4),false,(171593/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[87, 154, 28, 59, 19, 157, 143],⟨areaIndex (2,7,9),true,(125853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[8, 153, 168, 57, 172, 18],⟨areaIndex (3,4,8),true,(95537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 154, 169, 58, 20, 17],⟨areaIndex (4,8,9),true,(20001/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[124, 151, 166, 62, 167, 34, 127],⟨areaIndex (5,7,8),true,(49277/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[124, 3, 167, 31, 175, 18, 138],⟨areaIndex (3,4,7),true,(164081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[125, 4, 168, 32, 175, 57, 44],⟨areaIndex (3,5,7),true,(344647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[126, 5, 169, 33, 175, 19, 63],⟨areaIndex (3,7,8),true,(32801/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[15, 5, 174, 176, 94, 13],⟨areaIndex (1,3,8),false,(601599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[16, 6, 175, 177, 171, 138, 34],⟨areaIndex (7,8,9),true,(49451/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(49451/500000)⟩, ⟨areaIndex (1,3,8),false,(601599/1000000)⟩, ⟨areaIndex (3,7,8),true,(32801/250000)⟩,
   ⟨areaIndex (3,5,7),true,(344647/1000000)⟩, ⟨areaIndex (3,4,7),true,(164081/1000000)⟩, ⟨areaIndex (5,7,8),true,(49277/500000)⟩,
   ⟨areaIndex (4,8,9),true,(20001/200000)⟩, ⟨areaIndex (3,4,8),true,(95537/1000000)⟩, ⟨areaIndex (2,7,9),true,(125853/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(171593/250000)⟩, ⟨areaIndex (2,4,5),false,(653189/1000000)⟩, ⟨areaIndex (3,4,5),false,(299479/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[128, 141, 173, 178, 190, 44, 46],⟨areaIndex (1,2,8),true,(1197/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[16, 5, 33, 164, 167, 153, 21],⟨areaIndex (2,7,9),true,(32021/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[128, 5, 75, 165, 46, 63],⟨areaIndex (2,3,7),true,(12763/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 5, 75, 166, 191, 182, 176],⟨areaIndex (0,5,7),true,(64683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[129, 141, 44, 165, 172, 154, 38],⟨areaIndex (2,7,8),true,(5121/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 9, 155, 2, 51, 67, 30],⟨areaIndex (1,5,7),true,(220367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 10, 156, 3, 5, 59, 167],⟨areaIndex (1,7,8),true,(62919/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[16, 11, 157, 4, 17, 18],⟨areaIndex (4,5,7),false,(7939/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[97, 11, 42, 5, 97],⟨areaIndex (3,5,7),false,(631511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[23, 44, 7, 159, 199, 68, 67],⟨areaIndex (0,1,7),true,(21311/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 15, 12, 151, 54, 56, 178],⟨areaIndex (1,2,8),true,(48583/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 16, 13, 152, 72, 45],⟨areaIndex (2,5,8),true,(134857/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(134857/1000000)⟩, ⟨areaIndex (1,2,8),true,(48583/500000)⟩, ⟨areaIndex (0,1,7),true,(21311/125000)⟩,
   ⟨areaIndex (3,5,7),false,(631511/1000000)⟩, ⟨areaIndex (4,5,7),false,(7939/15625)⟩, ⟨areaIndex (1,7,8),true,(62919/500000)⟩,
   ⟨areaIndex (1,5,7),true,(220367/1000000)⟩, ⟨areaIndex (2,7,8),true,(5121/50000)⟩, ⟨areaIndex (0,5,7),true,(64683/500000)⟩,
   ⟨areaIndex (2,3,7),true,(12763/125000)⟩, ⟨areaIndex (2,7,9),true,(32021/250000)⟩, ⟨areaIndex (1,2,8),true,(1197/12500)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 17, 147, 149, 155, 60, 151],⟨areaIndex (3,8,9),true,(26561/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[25, 146, 19, 150, 72, 201, 71],⟨areaIndex (0,1,8),true,(86139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[26, 147, 20, 151, 71, 55, 42],⟨areaIndex (0,2,8),true,(175941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[27, 148, 21, 152, 70, 11, 187],⟨areaIndex (0,7,8),true,(13507/100000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 21],⟨areaIndex (1,3,5),true,(365621/500000)⟩⟩, .regular ⟨.polynomial 31,[12, 22],⟨areaIndex (2,3,5),true,(44239/62500)⟩⟩,
   .regular ⟨.polynomial 32,[8, 55, 181],⟨areaIndex (0,1,3),true,(83593/200000)⟩⟩, .regular ⟨.polynomial 33,[5, 195, 180],⟨areaIndex (0,1,4),true,(179139/500000)⟩⟩,
   .regular ⟨.polynomial 61,[56, 57, 17],⟨areaIndex (0,2,3),true,(390589/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 197, 170],⟨areaIndex (0,2,4),true,(361941/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[200, 198, 29],⟨areaIndex (0,3,4),true,(281537/1000000)⟩⟩, .regular ⟨.polynomial 37,[199, 7, 158],⟨areaIndex (0,4,7),true,(32107/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(32107/100000)⟩, ⟨areaIndex (0,3,4),true,(281537/1000000)⟩, ⟨areaIndex (0,2,4),true,(361941/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(390589/1000000)⟩, ⟨areaIndex (0,1,4),true,(179139/500000)⟩, ⟨areaIndex (0,1,3),true,(83593/200000)⟩,
   ⟨areaIndex (2,3,5),true,(44239/62500)⟩, ⟨areaIndex (1,3,5),true,(365621/500000)⟩, ⟨areaIndex (0,7,8),true,(13507/100000)⟩,
   ⟨areaIndex (0,2,8),true,(175941/1000000)⟩, ⟨areaIndex (0,1,8),true,(86139/500000)⟩, ⟨areaIndex (3,8,9),true,(26561/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 63,[200, 54, 30],⟨areaIndex (0,4,9),true,(41847/125000)⟩⟩, .regular ⟨.polynomial 38,[188, 57, 29],⟨areaIndex (1,3,4),true,(380789/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[189, 19, 28],⟨areaIndex (1,3,8),true,(175021/500000)⟩⟩, .regular ⟨.polynomial 64,[24, 177, 31],⟨areaIndex (2,3,4),true,(71837/200000)⟩⟩,
   .regular ⟨.polynomial 40,[177, 16, 165],⟨areaIndex (2,4,5),true,(320857/1000000)⟩⟩, .regular ⟨.polynomial 41,[179, 27, 64],⟨areaIndex (2,4,9),true,(7047/20000)⟩⟩,
   .regular ⟨.polynomial 42,[64, 28, 61],⟨areaIndex (2,5,9),true,(110583/250000)⟩⟩, .regular ⟨.polynomial 43,[26, 29, 31],⟨areaIndex (2,8,9),true,(164703/500000)⟩⟩,
   .regular ⟨.polynomial 44,[173, 19, 165],⟨areaIndex (3,5,9),true,(63761/200000)⟩⟩, .regular ⟨.polynomial 45,[170, 168, 38],⟨areaIndex (4,5,7),true,(142277/500000)⟩⟩,
   .regular ⟨.polynomial 46,[224, 17, 222, 78, 130],⟨areaIndex (1,2,5),true,(107721/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 187, 201, 17, 48],⟨areaIndex (1,2,3),true,(52793/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(52793/500000)⟩, ⟨areaIndex (1,2,5),true,(107721/1000000)⟩, ⟨areaIndex (4,5,7),true,(142277/500000)⟩,
   ⟨areaIndex (3,5,9),true,(63761/200000)⟩, ⟨areaIndex (2,8,9),true,(164703/500000)⟩, ⟨areaIndex (2,5,9),true,(110583/250000)⟩,
   ⟨areaIndex (2,4,9),true,(7047/20000)⟩, ⟨areaIndex (2,4,5),true,(320857/1000000)⟩, ⟨areaIndex (2,3,4),true,(71837/200000)⟩,
   ⟨areaIndex (1,3,8),true,(175021/500000)⟩, ⟨areaIndex (1,3,4),true,(380789/1000000)⟩, ⟨areaIndex (0,4,9),true,(41847/125000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 49,[0, 39, 199, 18, 162],⟨areaIndex (2,3,7),true,(103383/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 4, 20, 189, 126],⟨areaIndex (1,3,9),true,(112091/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[15, 199, 214, 12, 54],⟨areaIndex (3,4,8),true,(97633/1000000)⟩⟩, .regular ⟨.polynomial 50,[227, 21, 218, 4, 165],⟨areaIndex (0,2,5),true,(3879/40000)⟩⟩,
   .regular ⟨.polynomial 51,[23, 45, 34, 181, 31],⟨areaIndex (1,5,8),true,(14657/100000)⟩⟩, .regular ⟨.polynomial 4,[23, 174, 10, 182, 131],⟨areaIndex (2,5,8),true,(68159/500000)⟩⟩,
   .regular ⟨.polynomial 5,[24, 214, 9, 78, 194, 38, 55],⟨areaIndex (0,3,7),true,(167863/1000000)⟩⟩, .regular ⟨.polynomial 53,[21, 206, 193, 24, 19, 7, 58],⟨areaIndex (0,2,7),true,(31871/200000)⟩⟩,
   .regular ⟨.polynomial 7,[20, 6, 216, 18, 19, 207, 140],⟨areaIndex (4,7,9),true,(71107/500000)⟩⟩, .regular ⟨.polynomial 9,[16, 208, 11, 9, 195, 28, 60],⟨areaIndex (2,5,7),true,(47871/250000)⟩⟩,
   .regular ⟨.polynomial 66,[13, 214, 15, 209, 198, 40, 135],⟨areaIndex (1,7,9),true,(100639/1000000)⟩⟩, .regular ⟨.polynomial 67,[188, 17, 180, 19, 14, 196, 57],⟨areaIndex (3,8,9),true,(73349/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(73349/500000)⟩, ⟨areaIndex (1,7,9),true,(100639/1000000)⟩, ⟨areaIndex (2,5,7),true,(47871/250000)⟩,
   ⟨areaIndex (4,7,9),true,(71107/500000)⟩, ⟨areaIndex (0,2,7),true,(31871/200000)⟩, ⟨areaIndex (0,3,7),true,(167863/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(68159/500000)⟩, ⟨areaIndex (1,5,8),true,(14657/100000)⟩, ⟨areaIndex (0,2,5),true,(3879/40000)⟩,
   ⟨areaIndex (3,4,8),true,(97633/1000000)⟩, ⟨areaIndex (1,3,9),true,(112091/1000000)⟩, ⟨areaIndex (2,3,7),true,(103383/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 54,[197, 15, 16, 193, 18, 189, 137],⟨areaIndex (4,8,9),true,(102593/1000000)⟩⟩, .regular ⟨.polynomial 12,[13, 15, 32, 199, 14, 53, 138],⟨areaIndex (1,4,7),true,(127591/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[33, 222, 229, 3, 238, 189, 146],⟨areaIndex (5,7,9),true,(7263/50000)⟩⟩, .regular ⟨.polynomial 15,[30, 184, 230, 19, 11, 3, 140],⟨areaIndex (0,8,9),true,(157061/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[42, 9, 215],⟨areaIndex (0,1,3),true,(431351/1000000)⟩⟩, .regular ⟨.polynomial 68,[43, 225, 6],⟨areaIndex (0,1,9),true,(364127/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[10, 226, 52],⟨areaIndex (0,2,9),true,(380439/1000000)⟩⟩, .regular ⟨.polynomial 69,[233, 231, 16],⟨areaIndex (0,3,4),true,(283633/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[232, 4, 7],⟨areaIndex (0,4,9),true,(176327/500000)⟩⟩, .regular ⟨.polynomial 56,[220, 7, 61],⟨areaIndex (1,3,4),true,(12021/31250)⟩⟩,
   .regular ⟨.polynomial 18,[219, 17, 195],⟨areaIndex (1,4,5),true,(33257/100000)⟩⟩, .regular ⟨.polynomial 57,[9, 12, 14],⟨areaIndex (1,4,9),true,(92611/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(92611/250000)⟩, ⟨areaIndex (1,4,5),true,(33257/100000)⟩, ⟨areaIndex (1,3,4),true,(12021/31250)⟩,
   ⟨areaIndex (0,4,9),true,(176327/500000)⟩, ⟨areaIndex (0,3,4),true,(283633/1000000)⟩, ⟨areaIndex (0,2,9),true,(380439/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(364127/1000000)⟩, ⟨areaIndex (0,1,3),true,(431351/1000000)⟩, ⟨areaIndex (0,8,9),true,(157061/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(7263/50000)⟩, ⟨areaIndex (1,4,7),true,(127591/1000000)⟩, ⟨areaIndex (4,8,9),true,(102593/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 19,[23, 210, 64],⟨areaIndex (2,3,4),true,(22529/62500)⟩⟩, .regular ⟨.polynomial 58,[24, 56, 63],⟨areaIndex (2,3,8),true,(337007/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[211, 20, 199],⟨areaIndex (2,4,5),true,(161159/500000)⟩⟩, .regular ⟨.polynomial 59,[213, 61, 18],⟨areaIndex (2,4,9),true,(181649/500000)⟩⟩,
   .regular ⟨.polynomial 21,[18, 62, 13],⟨areaIndex (2,5,9),true,(116207/250000)⟩⟩, .regular ⟨.polynomial 22,[206, 17, 198],⟨areaIndex (3,5,9),true,(166349/500000)⟩⟩,
   .regular ⟨.polynomial 60,[203, 17, 199],⟨areaIndex (4,5,9),true,(288593/1000000)⟩⟩, .regular ⟨.polynomial 23,[11],⟨areaIndex (0,1,3),false,(716367/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[15],⟨areaIndex (0,3,4),false,(568649/1000000)⟩⟩, .regular ⟨.polynomial 24,[11],⟨areaIndex (0,1,4),false,(19229/31250)⟩⟩,
   .regular ⟨.polynomial 24,[50],⟨areaIndex (1,3,4),false,(320861/500000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,9),false,(338841/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(338841/500000)⟩, ⟨areaIndex (1,3,4),false,(320861/500000)⟩, ⟨areaIndex (0,1,4),false,(19229/31250)⟩,
   ⟨areaIndex (0,3,4),false,(568649/1000000)⟩, ⟨areaIndex (0,1,3),false,(716367/1000000)⟩, ⟨areaIndex (4,5,9),true,(288593/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(166349/500000)⟩, ⟨areaIndex (2,5,9),true,(116207/250000)⟩, ⟨areaIndex (2,4,9),true,(181649/500000)⟩,
   ⟨areaIndex (2,4,5),true,(161159/500000)⟩, ⟨areaIndex (2,3,8),true,(337007/1000000)⟩, ⟨areaIndex (2,3,4),true,(22529/62500)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(318351/500000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,5,9),false,(711407/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (4,5,9),false,(133793/250000)⟩⟩, .support 70 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [51, 5] ⟨areaIndex (1,4,7),true,(31987/250000)⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(338841/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[9, 240, 34, 67, 22, 243, 229],⟨areaIndex (2,7,9),true,(26063/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[8, 239, 254, 64, 22, 20],⟨areaIndex (3,4,8),true,(50503/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 240, 255, 65, 22, 19],⟨areaIndex (4,8,9),true,(13661/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[210, 33, 252, 70, 253, 39, 213],⟨areaIndex (5,7,8),true,(100101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[210, 3, 253, 37, 25, 20, 224],⟨areaIndex (3,4,7),true,(168169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[211, 4, 254, 38, 261, 64, 16],⟨areaIndex (3,5,7),true,(70447/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[212, 5, 255, 39, 261, 21, 35],⟨areaIndex (3,7,8),true,(17531/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(17531/125000)⟩, ⟨areaIndex (3,5,7),true,(70447/200000)⟩, ⟨areaIndex (3,4,7),true,(168169/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(100101/1000000)⟩, ⟨areaIndex (4,8,9),true,(13661/125000)⟩, ⟨areaIndex (3,4,8),true,(50503/500000)⟩,
   ⟨areaIndex (2,7,9),true,(26063/200000)⟩, ⟨areaIndex (2,3,4),false,(338841/500000)⟩, ⟨areaIndex (1,4,7),true,(31987/250000)⟩,
   ⟨areaIndex (4,5,9),false,(133793/250000)⟩, ⟨areaIndex (2,5,9),false,(711407/1000000)⟩, ⟨areaIndex (2,4,5),false,(318351/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[15, 5, 260, 262, 16, 13],⟨areaIndex (1,3,8),false,(587001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[16, 6, 261, 263, 257, 224, 40],⟨areaIndex (7,8,9),true,(12631/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[15, 4, 10, 249, 16, 17],⟨areaIndex (0,4,7),false,(516847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[16, 5, 11, 250, 253, 239, 23],⟨areaIndex (2,7,9),true,(33043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[214, 5, 82, 251, 52, 70],⟨areaIndex (2,3,7),true,(104193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 5, 82, 252, 277, 268, 262],⟨areaIndex (0,5,7),true,(132873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[215, 227, 49, 251, 258, 240, 44],⟨areaIndex (2,7,8),true,(104541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 9, 241, 2, 56, 74, 32],⟨areaIndex (1,5,7),true,(113929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 10, 242, 3, 81, 65, 253],⟨areaIndex (1,7,8),true,(32327/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[182, 10, 47, 4, 182],⟨areaIndex (3,5,7),false,(611323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[22, 49, 6, 244, 284, 74, 40],⟨areaIndex (0,1,7),true,(90973/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 14, 11, 236, 59, 60, 263],⟨areaIndex (1,2,8),true,(49219/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(49219/500000)⟩, ⟨areaIndex (0,1,7),true,(90973/500000)⟩, ⟨areaIndex (3,5,7),false,(611323/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(32327/250000)⟩, ⟨areaIndex (1,5,7),true,(113929/500000)⟩, ⟨areaIndex (2,7,8),true,(104541/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(132873/1000000)⟩, ⟨areaIndex (2,3,7),true,(104193/1000000)⟩, ⟨areaIndex (2,7,9),true,(33043/250000)⟩,
   ⟨areaIndex (0,4,7),false,(516847/1000000)⟩, ⟨areaIndex (7,8,9),true,(12631/125000)⟩, ⟨areaIndex (1,3,8),false,(587001/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 15, 12, 237, 78, 50],⟨areaIndex (2,5,8),true,(18129/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[22, 230, 17, 234, 77, 285, 43],⟨areaIndex (0,1,8),true,(93107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[23, 231, 18, 235, 76, 58, 43],⟨areaIndex (0,2,8),true,(96139/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[24, 232, 19, 236, 75, 9, 271],⟨areaIndex (0,7,8),true,(5631/40000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 19],⟨areaIndex (1,3,5),true,(736259/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 20],⟨areaIndex (2,3,5),true,(177873/250000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 59, 265],⟨areaIndex (0,1,3),true,(442809/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 279, 264],⟨areaIndex (0,1,4),true,(186107/500000)⟩⟩,
   .regular ⟨.polynomial 61,[60, 61, 15],⟨areaIndex (0,2,3),true,(431411/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 281, 254],⟨areaIndex (0,2,4),true,(189139/500000)⟩⟩,
   .regular ⟨.polynomial 62,[284, 282, 27],⟨areaIndex (0,3,4),true,(143503/500000)⟩⟩, .regular ⟨.polynomial 37,[283, 7, 242],⟨areaIndex (0,4,7),true,(13071/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(13071/40000)⟩, ⟨areaIndex (0,3,4),true,(143503/500000)⟩, ⟨areaIndex (0,2,4),true,(189139/500000)⟩,
   ⟨areaIndex (0,2,3),true,(431411/1000000)⟩, ⟨areaIndex (0,1,4),true,(186107/500000)⟩, ⟨areaIndex (0,1,3),true,(442809/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(177873/250000)⟩, ⟨areaIndex (1,3,5),true,(736259/1000000)⟩, ⟨areaIndex (0,7,8),true,(5631/40000)⟩,
   ⟨areaIndex (0,2,8),true,(96139/500000)⟩, ⟨areaIndex (0,1,8),true,(93107/500000)⟩, ⟨areaIndex (2,5,8),true,(18129/125000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 63,[284, 56, 28],⟨areaIndex (0,4,9),true,(359349/1000000)⟩⟩, .regular ⟨.polynomial 38,[272, 33, 27],⟨areaIndex (1,3,4),true,(389117/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[273, 17, 26],⟨areaIndex (1,3,8),true,(90639/250000)⟩⟩, .regular ⟨.polynomial 71,[35, 64, 66],⟨areaIndex (1,4,9),true,(370801/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[23, 262, 30],⟨areaIndex (2,3,4),true,(182681/500000)⟩⟩, .regular ⟨.polynomial 40,[262, 16, 250],⟨areaIndex (2,4,5),true,(41379/125000)⟩⟩,
   .regular ⟨.polynomial 41,[264, 26, 69],⟨areaIndex (2,4,9),true,(183693/500000)⟩⟩, .regular ⟨.polynomial 42,[69, 27, 64],⟨areaIndex (2,5,9),true,(117229/250000)⟩⟩,
   .regular ⟨.polynomial 43,[25, 28, 30],⟨areaIndex (2,8,9),true,(337761/1000000)⟩⟩, .regular ⟨.polynomial 45,[254, 252, 36],⟨areaIndex (4,5,7),true,(286101/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[308, 17, 306, 82, 50],⟨areaIndex (1,2,5),true,(109289/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 271, 285, 17, 45],⟨areaIndex (1,2,3),true,(53649/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(53649/500000)⟩, ⟨areaIndex (1,2,5),true,(109289/1000000)⟩, ⟨areaIndex (4,5,7),true,(286101/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(337761/1000000)⟩, ⟨areaIndex (2,5,9),true,(117229/250000)⟩, ⟨areaIndex (2,4,9),true,(183693/500000)⟩,
   ⟨areaIndex (2,4,5),true,(41379/125000)⟩, ⟨areaIndex (2,3,4),true,(182681/500000)⟩, ⟨areaIndex (1,4,9),true,(370801/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(90639/250000)⟩, ⟨areaIndex (1,3,4),true,(389117/1000000)⟩, ⟨areaIndex (0,4,9),true,(359349/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 49,[0, 37, 283, 18, 246],⟨areaIndex (2,3,7),true,(26287/250000)⟩⟩, .regular ⟨.polynomial 1,[1, 55, 20, 273, 210],⟨areaIndex (1,3,9),true,(114851/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[15, 283, 298, 12, 52],⟨areaIndex (3,4,8),true,(25547/250000)⟩⟩, .regular ⟨.polynomial 72,[299, 11, 14, 284, 53],⟨areaIndex (4,8,9),true,(55177/500000)⟩⟩,
   .regular ⟨.polynomial 50,[312, 22, 303, 5, 250],⟨areaIndex (0,2,5),true,(97763/1000000)⟩⟩, .regular ⟨.polynomial 51,[24, 44, 33, 266, 31],⟨areaIndex (1,5,8),true,(77611/500000)⟩⟩,
   .regular ⟨.polynomial 73,[24, 45, 80, 267, 32],⟨areaIndex (2,5,8),true,(145633/1000000)⟩⟩, .regular ⟨.polynomial 5,[25, 299, 61, 83, 279, 37, 53],⟨areaIndex (0,3,7),true,(36981/200000)⟩⟩,
   .regular ⟨.polynomial 53,[22, 291, 278, 25, 20, 8, 57],⟨areaIndex (0,2,7),true,(173631/1000000)⟩⟩, .regular ⟨.polynomial 7,[21, 7, 301, 19, 20, 292, 61],⟨areaIndex (4,7,9),true,(149557/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 293, 12, 10, 280, 29, 59],⟨areaIndex (2,5,7),true,(202511/1000000)⟩⟩, .regular ⟨.polynomial 66,[65, 299, 15, 294, 283, 39, 220],⟨areaIndex (1,7,9),true,(105557/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(105557/1000000)⟩, ⟨areaIndex (2,5,7),true,(202511/1000000)⟩, ⟨areaIndex (4,7,9),true,(149557/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(173631/1000000)⟩, ⟨areaIndex (0,3,7),true,(36981/200000)⟩, ⟨areaIndex (2,5,8),true,(145633/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(77611/500000)⟩, ⟨areaIndex (0,2,5),true,(97763/1000000)⟩, ⟨areaIndex (4,8,9),true,(55177/500000)⟩,
   ⟨areaIndex (3,4,8),true,(25547/250000)⟩, ⟨areaIndex (1,3,9),true,(114851/1000000)⟩, ⟨areaIndex (2,3,7),true,(26287/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 67,[273, 17, 265, 19, 66, 281, 59],⟨areaIndex (3,8,9),true,(19453/125000)⟩⟩, .regular ⟨.polynomial 12,[13, 15, 32, 283, 14, 51, 222],⟨areaIndex (1,4,7),true,(64801/500000)⟩⟩,
   .regular ⟨.polynomial 14,[33, 306, 313, 2, 322, 273, 66],⟨areaIndex (5,7,9),true,(74383/500000)⟩⟩, .regular ⟨.polynomial 15,[30, 268, 314, 18, 10, 2, 224],⟨areaIndex (0,8,9),true,(164907/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 8, 299],⟨areaIndex (0,1,3),true,(459851/1000000)⟩⟩, .regular ⟨.polynomial 68,[42, 309, 5],⟨areaIndex (0,1,9),true,(380503/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 310, 50],⟨areaIndex (0,2,9),true,(398803/1000000)⟩⟩, .regular ⟨.polynomial 69,[317, 315, 16],⟨areaIndex (0,3,4),true,(72047/250000)⟩⟩,
   .regular ⟨.polynomial 17,[316, 4, 16],⟨areaIndex (0,4,9),true,(368261/1000000)⟩⟩, .regular ⟨.polynomial 56,[304, 7, 59],⟨areaIndex (1,3,4),true,(390771/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[303, 16, 279],⟨areaIndex (1,4,5),true,(170611/500000)⟩⟩, .regular ⟨.polynomial 57,[9, 11, 13],⟨areaIndex (1,4,9),true,(96179/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(96179/250000)⟩, ⟨areaIndex (1,4,5),true,(170611/500000)⟩, ⟨areaIndex (1,3,4),true,(390771/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(368261/1000000)⟩, ⟨areaIndex (0,3,4),true,(72047/250000)⟩, ⟨areaIndex (0,2,9),true,(398803/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(380503/1000000)⟩, ⟨areaIndex (0,1,3),true,(459851/1000000)⟩, ⟨areaIndex (0,8,9),true,(164907/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(74383/500000)⟩, ⟨areaIndex (1,4,7),true,(64801/500000)⟩, ⟨areaIndex (3,8,9),true,(19453/125000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 19,[23, 294, 62],⟨areaIndex (2,3,4),true,(366317/1000000)⟩⟩, .regular ⟨.polynomial 58,[24, 54, 61],⟨areaIndex (2,3,8),true,(349937/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[295, 19, 283],⟨areaIndex (2,4,5),true,(331633/1000000)⟩⟩, .regular ⟨.polynomial 59,[297, 59, 17],⟨areaIndex (2,4,9),true,(374729/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 60, 13],⟨areaIndex (2,5,9),true,(483449/1000000)⟩⟩, .regular ⟨.polynomial 22,[290, 16, 282],⟨areaIndex (3,5,9),true,(42703/125000)⟩⟩,
   .regular ⟨.polynomial 60,[287, 26, 283],⟨areaIndex (4,5,9),true,(148177/500000)⟩⟩, .regular ⟨.polynomial 23,[11],⟨areaIndex (0,1,3),false,(177953/250000)⟩⟩,
   .regular ⟨.polynomial 23,[15],⟨areaIndex (0,3,4),false,(540149/1000000)⟩⟩, .regular ⟨.polynomial 24,[11],⟨areaIndex (0,1,4),false,(609229/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[50],⟨areaIndex (1,3,4),false,(313893/500000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,9),false,(668367/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(668367/1000000)⟩, ⟨areaIndex (1,3,4),false,(313893/500000)⟩, ⟨areaIndex (0,1,4),false,(609229/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(540149/1000000)⟩, ⟨areaIndex (0,1,3),false,(177953/250000)⟩, ⟨areaIndex (4,5,9),true,(148177/500000)⟩,
   ⟨areaIndex (3,5,9),true,(42703/125000)⟩, ⟨areaIndex (2,5,9),true,(483449/1000000)⟩, ⟨areaIndex (2,4,9),true,(374729/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(331633/1000000)⟩, ⟨areaIndex (2,3,8),true,(349937/1000000)⟩, ⟨areaIndex (2,3,4),true,(366317/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(625271/1000000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,5,9),false,(351823/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (4,5,9),false,(516551/1000000)⟩⟩, .support 74 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [55, 72] ⟨areaIndex (0,1,7),true,(184161/1000000)⟩,
   .support 70 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [52, 6] ⟨areaIndex (1,4,7),true,(13217/100000)⟩, .regular ⟨.polynomial 29,[14],⟨areaIndex (2,3,4),false,(668367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[10, 325, 34, 2, 23, 328, 314],⟨areaIndex (2,7,9),true,(132953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[9, 324, 339, 65, 23, 21],⟨areaIndex (3,4,8),true,(25911/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[10, 325, 340, 66, 23, 20],⟨areaIndex (4,8,9),true,(114943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[295, 33, 337, 5, 338, 39, 298],⟨areaIndex (5,7,8),true,(1582/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[295, 3, 338, 37, 26, 21, 309],⟨areaIndex (3,4,7),true,(42667/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[296, 4, 339, 38, 346, 65, 17],⟨areaIndex (3,5,7),true,(356253/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(356253/1000000)⟩, ⟨areaIndex (3,4,7),true,(42667/250000)⟩, ⟨areaIndex (5,7,8),true,(1582/15625)⟩,
   ⟨areaIndex (4,8,9),true,(114943/1000000)⟩, ⟨areaIndex (3,4,8),true,(25911/250000)⟩, ⟨areaIndex (2,7,9),true,(132953/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(668367/1000000)⟩, ⟨areaIndex (1,4,7),true,(13217/100000)⟩, ⟨areaIndex (0,1,7),true,(184161/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(516551/1000000)⟩, ⟨areaIndex (2,5,9),false,(351823/500000)⟩, ⟨areaIndex (2,4,5),false,(625271/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[297, 5, 340, 39, 346, 22, 35],⟨areaIndex (3,7,8),true,(4549/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[16, 5, 345, 347, 17, 14],⟨areaIndex (1,3,8),false,(574789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[17, 6, 346, 348, 342, 309, 40],⟨areaIndex (7,8,9),true,(102737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[16, 4, 10, 334, 17, 18],⟨areaIndex (0,4,7),false,(100887/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[17, 5, 11, 335, 338, 324, 24],⟨areaIndex (2,7,9),true,(26947/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,1, true⟩,[299, 5, 81, 336, 21, 304],⟨areaIndex (0,1,7),false,(17237/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[300, 6, 82, 337, 54, 72],⟨areaIndex (2,3,7),true,(6599/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[5, 6, 82, 338, 363, 354, 348],⟨areaIndex (0,5,7),true,(134843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[301, 313, 50, 337, 344, 326, 45],⟨areaIndex (2,7,8),true,(105833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[15, 10, 327, 2, 58, 76, 34],⟨areaIndex (1,5,7),true,(233167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[16, 11, 328, 3, 82, 67, 339],⟨areaIndex (1,7,8),true,(26379/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[268, 11, 48, 4, 268],⟨areaIndex (3,5,7),false,(119781/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(119781/200000)⟩, ⟨areaIndex (1,7,8),true,(26379/200000)⟩, ⟨areaIndex (1,5,7),true,(233167/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(105833/1000000)⟩, ⟨areaIndex (0,5,7),true,(134843/1000000)⟩, ⟨areaIndex (2,3,7),true,(6599/62500)⟩,
   ⟨areaIndex (0,1,7),false,(17237/40000)⟩, ⟨areaIndex (2,7,9),true,(26947/200000)⟩, ⟨areaIndex (0,4,7),false,(100887/200000)⟩,
   ⟨areaIndex (7,8,9),true,(102737/1000000)⟩, ⟨areaIndex (1,3,8),false,(574789/1000000)⟩, ⟨areaIndex (3,7,8),true,(4549/31250)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[24, 50, 7, 330, 370, 76, 42],⟨areaIndex (0,1,7),true,(18929/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 15, 12, 322, 61, 62, 349],⟨areaIndex (1,2,8),true,(6211/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 16, 13, 323, 80, 51],⟨areaIndex (2,5,8),true,(9483/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[24, 316, 18, 320, 79, 371, 45],⟨areaIndex (0,1,8),true,(195031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[25, 317, 19, 321, 78, 59, 45],⟨areaIndex (0,2,8),true,(101233/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[26, 318, 20, 322, 77, 9, 357],⟨areaIndex (0,7,8),true,(144399/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 20],⟨areaIndex (1,3,5),true,(739993/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 21],⟨areaIndex (2,3,5),true,(713931/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 60, 351],⟨areaIndex (0,1,3),true,(93439/200000)⟩⟩, .regular ⟨.polynomial 33,[5, 365, 350],⟨areaIndex (0,1,4),true,(381031/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[61, 62, 15],⟨areaIndex (0,2,3),true,(11603/25000)⟩⟩, .regular ⟨.polynomial 35,[6, 367, 340],⟨areaIndex (0,2,4),true,(194233/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(194233/500000)⟩, ⟨areaIndex (0,2,3),true,(11603/25000)⟩, ⟨areaIndex (0,1,4),true,(381031/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(93439/200000)⟩, ⟨areaIndex (2,3,5),true,(713931/1000000)⟩, ⟨areaIndex (1,3,5),true,(739993/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(144399/1000000)⟩, ⟨areaIndex (0,2,8),true,(101233/500000)⟩, ⟨areaIndex (0,1,8),true,(195031/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(9483/62500)⟩, ⟨areaIndex (1,2,8),true,(6211/62500)⟩, ⟨areaIndex (0,1,7),true,(18929/100000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 62,[370, 368, 28],⟨areaIndex (0,3,4),true,(72411/250000)⟩⟩, .regular ⟨.polynomial 37,[369, 7, 328],⟨areaIndex (0,4,7),true,(330399/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[370, 58, 29],⟨areaIndex (0,4,9),true,(7457/20000)⟩⟩, .regular ⟨.polynomial 38,[358, 34, 28],⟨areaIndex (1,3,4),true,(197919/500000)⟩⟩,
   .regular ⟨.polynomial 39,[359, 17, 27],⟨areaIndex (1,3,8),true,(370463/1000000)⟩⟩, .regular ⟨.polynomial 71,[36, 65, 67],⟨areaIndex (1,4,9),true,(96821/250000)⟩⟩,
   .regular ⟨.polynomial 64,[23, 348, 31],⟨areaIndex (2,3,4),true,(92313/250000)⟩⟩, .regular ⟨.polynomial 40,[348, 16, 336],⟨areaIndex (2,4,5),true,(5277/15625)⟩⟩,
   .regular ⟨.polynomial 41,[350, 27, 70],⟨areaIndex (2,4,9),true,(94323/250000)⟩⟩, .regular ⟨.polynomial 42,[70, 28, 66],⟨areaIndex (2,5,9),true,(121503/250000)⟩⟩,
   .regular ⟨.polynomial 43,[25, 29, 31],⟨areaIndex (2,8,9),true,(68661/200000)⟩⟩, .regular ⟨.polynomial 45,[340, 338, 37],⟨areaIndex (4,5,7),true,(17953/62500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(17953/62500)⟩, ⟨areaIndex (2,8,9),true,(68661/200000)⟩, ⟨areaIndex (2,5,9),true,(121503/250000)⟩,
   ⟨areaIndex (2,4,9),true,(94323/250000)⟩, ⟨areaIndex (2,4,5),true,(5277/15625)⟩, ⟨areaIndex (2,3,4),true,(92313/250000)⟩,
   ⟨areaIndex (1,4,9),true,(96821/250000)⟩, ⟨areaIndex (1,3,8),true,(370463/1000000)⟩, ⟨areaIndex (1,3,4),true,(197919/500000)⟩,
   ⟨areaIndex (0,4,9),true,(7457/20000)⟩, ⟨areaIndex (0,4,7),true,(330399/1000000)⟩, ⟨areaIndex (0,3,4),true,(72411/250000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 46,[394, 17, 392, 84, 52],⟨areaIndex (1,2,5),true,(1107/10000)⟩⟩, .regular ⟨.polynomial 75,[395, 44, 15, 373, 31],⟨areaIndex (1,2,4),true,(27689/250000)⟩⟩,
   .regular ⟨.polynomial 48,[1, 358, 372, 18, 48],⟨areaIndex (1,2,3),true,(10899/100000)⟩⟩, .regular ⟨.polynomial 49,[0, 39, 370, 19, 333],⟨areaIndex (2,3,7),true,(106423/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[1, 58, 21, 360, 297],⟨areaIndex (1,3,9),true,(116927/1000000)⟩⟩, .regular ⟨.polynomial 65,[16, 370, 385, 13, 55],⟨areaIndex (3,4,8),true,(327/3125)⟩⟩,
   .regular ⟨.polynomial 72,[386, 12, 15, 371, 56],⟨areaIndex (4,8,9),true,(23207/200000)⟩⟩, .regular ⟨.polynomial 50,[399, 23, 390, 6, 337],⟨areaIndex (0,2,5),true,(9839/100000)⟩⟩,
   .regular ⟨.polynomial 51,[25, 46, 34, 353, 32],⟨areaIndex (1,5,8),true,(80653/500000)⟩⟩, .regular ⟨.polynomial 73,[25, 47, 82, 354, 33],⟨areaIndex (2,5,8),true,(7607/50000)⟩⟩,
   .regular ⟨.polynomial 5,[26, 386, 64, 85, 366, 38, 56],⟨areaIndex (0,3,7),true,(614/3125)⟩⟩, .regular ⟨.polynomial 53,[23, 378, 365, 26, 21, 8, 60],⟨areaIndex (0,2,7),true,(184117/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(184117/1000000)⟩, ⟨areaIndex (0,3,7),true,(614/3125)⟩, ⟨areaIndex (2,5,8),true,(7607/50000)⟩,
   ⟨areaIndex (1,5,8),true,(80653/500000)⟩, ⟨areaIndex (0,2,5),true,(9839/100000)⟩, ⟨areaIndex (4,8,9),true,(23207/200000)⟩,
   ⟨areaIndex (3,4,8),true,(327/3125)⟩, ⟨areaIndex (1,3,9),true,(116927/1000000)⟩, ⟨areaIndex (2,3,7),true,(106423/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(10899/100000)⟩, ⟨areaIndex (1,2,4),true,(27689/250000)⟩, ⟨areaIndex (1,2,5),true,(1107/10000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 7,[22, 7, 388, 20, 21, 379, 64],⟨areaIndex (4,7,9),true,(9669/62500)⟩⟩, .regular ⟨.polynomial 9,[17, 380, 13, 10, 367, 30, 62],⟨areaIndex (2,5,7),true,(104761/500000)⟩⟩,
   .regular ⟨.polynomial 66,[68, 386, 16, 381, 370, 40, 307],⟨areaIndex (1,7,9),true,(10877/100000)⟩⟩, .regular ⟨.polynomial 67,[360, 18, 352, 20, 69, 368, 62],⟨areaIndex (3,8,9),true,(161849/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[33, 392, 399, 1, 408, 359, 68],⟨areaIndex (5,7,9),true,(30293/200000)⟩⟩, .regular ⟨.polynomial 15,[30, 354, 400, 18, 9, 1, 310],⟨areaIndex (0,8,9),true,(170749/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 7, 385],⟨areaIndex (0,1,3),true,(47877/100000)⟩⟩, .regular ⟨.polynomial 68,[42, 395, 4],⟨areaIndex (0,1,9),true,(19553/50000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 396, 51],⟨areaIndex (0,2,9),true,(102963/250000)⟩⟩, .regular ⟨.polynomial 69,[403, 401, 15],⟨areaIndex (0,3,4),true,(3633/12500)⟩⟩,
   .regular ⟨.polynomial 17,[402, 4, 15],⟨areaIndex (0,4,9),true,(47473/125000)⟩⟩, .regular ⟨.polynomial 18,[388, 14, 364],⟨areaIndex (1,4,5),true,(173653/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(173653/500000)⟩, ⟨areaIndex (0,4,9),true,(47473/125000)⟩, ⟨areaIndex (0,3,4),true,(3633/12500)⟩,
   ⟨areaIndex (0,2,9),true,(102963/250000)⟩, ⟨areaIndex (0,1,9),true,(19553/50000)⟩, ⟨areaIndex (0,1,3),true,(47877/100000)⟩,
   ⟨areaIndex (0,8,9),true,(170749/1000000)⟩, ⟨areaIndex (5,7,9),true,(30293/200000)⟩, ⟨areaIndex (3,8,9),true,(161849/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(10877/100000)⟩, ⟨areaIndex (2,5,7),true,(104761/500000)⟩, ⟨areaIndex (4,7,9),true,(9669/62500)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 57,[67, 9, 11],⟨areaIndex (1,4,9),true,(98911/250000)⟩⟩, .regular ⟨.polynomial 19,[21, 379, 62],⟨areaIndex (2,3,4),true,(370091/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[22, 53, 61],⟨areaIndex (2,3,8),true,(5591/15625)⟩⟩, .regular ⟨.polynomial 20,[380, 17, 368],⟨areaIndex (2,4,5),true,(16907/50000)⟩⟩,
   .regular ⟨.polynomial 59,[382, 59, 15],⟨areaIndex (2,4,9),true,(382439/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 60, 12],⟨areaIndex (2,5,9),true,(247861/500000)⟩⟩,
   .regular ⟨.polynomial 22,[375, 14, 367],⟨areaIndex (3,5,9),true,(347849/1000000)⟩⟩, .regular ⟨.polynomial 60,[372, 24, 368],⟨areaIndex (4,5,9),true,(60407/200000)⟩⟩,
   .regular ⟨.polynomial 23,[10],⟨areaIndex (0,1,3),false,(8867/12500)⟩⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (0,3,4),false,(52123/100000)⟩⟩,
   .regular ⟨.polynomial 24,[42],⟨areaIndex (0,1,4),false,(302081/500000)⟩⟩, .regular ⟨.polynomial 24,[49],⟨areaIndex (1,3,4),false,(618969/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(618969/1000000)⟩, ⟨areaIndex (0,1,4),false,(302081/500000)⟩, ⟨areaIndex (0,3,4),false,(52123/100000)⟩,
   ⟨areaIndex (0,1,3),false,(8867/12500)⟩, ⟨areaIndex (4,5,9),true,(60407/200000)⟩, ⟨areaIndex (3,5,9),true,(347849/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(247861/500000)⟩, ⟨areaIndex (2,4,9),true,(382439/1000000)⟩, ⟨areaIndex (2,4,5),true,(16907/50000)⟩,
   ⟨areaIndex (2,3,8),true,(5591/15625)⟩, ⟨areaIndex (2,3,4),true,(370091/1000000)⟩, ⟨areaIndex (1,4,9),true,(98911/250000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,9),false,(33093/50000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(617561/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (2,5,9),false,(139593/200000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (4,5,9),false,(252139/500000)⟩⟩,
   .support 74 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [54, 72] ⟨areaIndex (0,1,7),true,(96573/500000)⟩, .support 70 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [51, 6] ⟨areaIndex (1,4,7),true,(16909/125000)⟩,
   .regular ⟨.polynomial 29,[14],⟨areaIndex (2,3,4),false,(33093/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[10, 410, 32, 2, 10],⟨areaIndex (0,1,7),false,(10497/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[11, 411, 33, 3, 23, 414, 400],⟨areaIndex (2,7,9),true,(67401/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[10, 410, 425, 65, 37, 44, 7],⟨areaIndex (2,5,8),false,(395251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[11, 411, 426, 66, 34, 418, 400],⟨areaIndex (2,7,8),true,(4281/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[12, 412, 427, 67, 25, 55],⟨areaIndex (3,4,8),true,(105671/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(105671/1000000)⟩, ⟨areaIndex (2,7,8),true,(4281/40000)⟩, ⟨areaIndex (2,5,8),false,(395251/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(67401/500000)⟩, ⟨areaIndex (0,1,7),false,(10497/25000)⟩, ⟨areaIndex (2,3,4),false,(33093/50000)⟩,
   ⟨areaIndex (1,4,7),true,(16909/125000)⟩, ⟨areaIndex (0,1,7),true,(96573/500000)⟩, ⟨areaIndex (4,5,9),false,(252139/500000)⟩,
   ⟨areaIndex (2,5,9),false,(139593/200000)⟩, ⟨areaIndex (2,4,5),false,(617561/1000000)⟩, ⟨areaIndex (2,4,9),false,(33093/50000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[13, 413, 428, 68, 25, 23],⟨areaIndex (4,8,9),true,(119363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[383, 34, 425, 8, 426, 40, 386],⟨areaIndex (5,7,8),true,(51027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[383, 5, 426, 38, 28, 24, 397],⟨areaIndex (3,4,7),true,(43061/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[384, 6, 427, 39, 434, 67, 20],⟨areaIndex (3,5,7),true,(179661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[385, 7, 428, 40, 434, 25, 36],⟨areaIndex (3,7,8),true,(149403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[19, 5, 433, 435, 20, 17],⟨areaIndex (1,3,8),false,(283333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[20, 6, 434, 436, 430, 397, 41],⟨areaIndex (7,8,9),true,(104009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[19, 4, 13, 422, 20, 21],⟨areaIndex (0,4,7),false,(495263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[20, 5, 14, 423, 426, 412, 27],⟨areaIndex (2,7,9),true,(17061/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[387, 5, 83, 424, 54, 73],⟨areaIndex (2,3,7),true,(53381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 5, 83, 425, 450, 441, 435],⟨areaIndex (0,5,7),true,(34073/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[16, 8, 413, 1, 58, 76, 35],⟨areaIndex (1,5,7),true,(237289/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(237289/1000000)⟩, ⟨areaIndex (0,5,7),true,(34073/250000)⟩, ⟨areaIndex (2,3,7),true,(53381/500000)⟩,
   ⟨areaIndex (2,7,9),true,(17061/125000)⟩, ⟨areaIndex (0,4,7),false,(495263/1000000)⟩, ⟨areaIndex (7,8,9),true,(104009/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(283333/500000)⟩, ⟨areaIndex (3,7,8),true,(149403/1000000)⟩, ⟨areaIndex (3,5,7),true,(179661/500000)⟩,
   ⟨areaIndex (3,4,7),true,(43061/250000)⟩, ⟨areaIndex (5,7,8),true,(51027/500000)⟩, ⟨areaIndex (4,8,9),true,(119363/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[17, 9, 414, 2, 82, 67, 425],⟨areaIndex (1,7,8),true,(66823/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[354, 9, 47, 3, 354],⟨areaIndex (3,5,7),false,(147679/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[25, 49, 5, 416, 456, 76, 42],⟨areaIndex (0,1,7),true,(97139/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[24, 46, 6, 49, 25, 23],⟨areaIndex (4,5,7),false,(46279/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 14, 11, 409, 80, 50],⟨areaIndex (2,5,8),true,(156327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 15, 404, 406, 63, 64, 437],⟨areaIndex (1,2,8),true,(12559/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[26, 403, 17, 407, 80, 458, 46],⟨areaIndex (0,1,8),true,(3142/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[27, 404, 18, 408, 79, 59, 46],⟨areaIndex (0,2,8),true,(41939/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[28, 405, 19, 409, 78, 9, 444],⟨areaIndex (0,7,8),true,(36757/250000)⟩⟩, .regular ⟨.polynomial 30,[8, 19],⟨areaIndex (1,3,5),true,(14851/20000)⟩⟩,
   .regular ⟨.polynomial 31,[23, 20],⟨areaIndex (2,3,5),true,(715929/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 60, 438],⟨areaIndex (0,1,3),true,(241879/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(241879/500000)⟩, ⟨areaIndex (2,3,5),true,(715929/1000000)⟩, ⟨areaIndex (1,3,5),true,(14851/20000)⟩,
   ⟨areaIndex (0,7,8),true,(36757/250000)⟩, ⟨areaIndex (0,2,8),true,(41939/200000)⟩, ⟨areaIndex (0,1,8),true,(3142/15625)⟩,
   ⟨areaIndex (1,2,8),true,(12559/125000)⟩, ⟨areaIndex (2,5,8),true,(156327/1000000)⟩, ⟨areaIndex (4,5,7),false,(46279/100000)⟩,
   ⟨areaIndex (0,1,7),true,(97139/500000)⟩, ⟨areaIndex (3,5,7),false,(147679/250000)⟩, ⟨areaIndex (1,7,8),true,(66823/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 33,[5, 452, 437],⟨areaIndex (0,1,4),true,(24193/62500)⟩⟩, .regular ⟨.polynomial 61,[61, 62, 15],⟨areaIndex (0,2,3),true,(487359/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 454, 427],⟨areaIndex (0,2,4),true,(79139/200000)⟩⟩, .regular ⟨.polynomial 62,[457, 455, 27],⟨areaIndex (0,3,4),true,(291671/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[456, 7, 415],⟨areaIndex (0,4,7),true,(83257/250000)⟩⟩, .regular ⟨.polynomial 63,[457, 59, 28],⟨areaIndex (0,4,9),true,(47889/125000)⟩⟩,
   .regular ⟨.polynomial 38,[445, 36, 27],⟨areaIndex (1,3,4),true,(100129/250000)⟩⟩, .regular ⟨.polynomial 39,[446, 18, 26],⟨areaIndex (1,3,8),true,(376049/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[38, 65, 67],⟨areaIndex (1,4,9),true,(199373/500000)⟩⟩, .regular ⟨.polynomial 64,[23, 435, 30],⟨areaIndex (2,3,4),true,(186003/500000)⟩⟩,
   .regular ⟨.polynomial 76,[24, 35, 29],⟨areaIndex (2,3,8),true,(36319/100000)⟩⟩, .regular ⟨.polynomial 40,[436, 18, 424],⟨areaIndex (2,4,5),true,(342327/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(342327/1000000)⟩, ⟨areaIndex (2,3,8),true,(36319/100000)⟩, ⟨areaIndex (2,3,4),true,(186003/500000)⟩,
   ⟨areaIndex (1,4,9),true,(199373/500000)⟩, ⟨areaIndex (1,3,8),true,(376049/1000000)⟩, ⟨areaIndex (1,3,4),true,(100129/250000)⟩,
   ⟨areaIndex (0,4,9),true,(47889/125000)⟩, ⟨areaIndex (0,4,7),true,(83257/250000)⟩, ⟨areaIndex (0,3,4),true,(291671/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(79139/200000)⟩, ⟨areaIndex (0,2,3),true,(487359/1000000)⟩, ⟨areaIndex (0,1,4),true,(24193/62500)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 42,[70, 27, 67],⟨areaIndex (2,5,9),true,(19899/40000)⟩⟩, .regular ⟨.polynomial 43,[38, 28, 30],⟨areaIndex (2,8,9),true,(173761/500000)⟩⟩,
   .regular ⟨.polynomial 45,[427, 425, 36],⟨areaIndex (4,5,7),true,(144027/500000)⟩⟩, .regular ⟨.polynomial 77,[428, 38, 424],⟨areaIndex (4,5,9),true,(305363/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[482, 471, 480, 14, 55],⟨areaIndex (0,2,5),true,(12559/125000)⟩⟩, .regular ⟨.polynomial 46,[483, 19, 481, 86, 56],⟨areaIndex (1,2,5),true,(2791/25000)⟩⟩,
   .regular ⟨.polynomial 75,[484, 48, 17, 462, 46],⟨areaIndex (1,2,4),true,(57849/500000)⟩⟩, .regular ⟨.polynomial 48,[1, 447, 461, 20, 52],⟨areaIndex (1,2,3),true,(110269/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 40, 459, 21, 422],⟨areaIndex (2,3,7),true,(21483/200000)⟩⟩, .regular ⟨.polynomial 1,[1, 62, 23, 449, 386],⟨areaIndex (1,3,9),true,(118427/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[18, 459, 474, 15, 59],⟨areaIndex (3,4,8),true,(106549/1000000)⟩⟩, .regular ⟨.polynomial 72,[475, 14, 17, 460, 60],⟨areaIndex (4,8,9),true,(120353/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(120353/1000000)⟩, ⟨areaIndex (3,4,8),true,(106549/1000000)⟩, ⟨areaIndex (1,3,9),true,(118427/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(21483/200000)⟩, ⟨areaIndex (1,2,3),true,(110269/1000000)⟩, ⟨areaIndex (1,2,4),true,(57849/500000)⟩,
   ⟨areaIndex (1,2,5),true,(2791/25000)⟩, ⟨areaIndex (0,2,5),true,(12559/125000)⟩, ⟨areaIndex (4,5,9),true,(305363/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(144027/500000)⟩, ⟨areaIndex (2,8,9),true,(173761/500000)⟩, ⟨areaIndex (2,5,9),true,(19899/40000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 51,[26, 46, 36, 441, 34],⟨areaIndex (1,5,8),true,(165643/1000000)⟩⟩, .regular ⟨.polynomial 73,[26, 47, 83, 442, 35],⟨areaIndex (2,5,8),true,(2448/15625)⟩⟩,
   .regular ⟨.polynomial 79,[15, 435, 12, 443, 52],⟨areaIndex (3,8,9),true,(6689/40000)⟩⟩, .regular ⟨.polynomial 5,[28, 475, 68, 87, 455, 40, 60],⟨areaIndex (0,3,7),true,(205313/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 467, 454, 28, 23, 8, 64],⟨areaIndex (0,2,7),true,(95733/500000)⟩⟩, .regular ⟨.polynomial 7,[24, 7, 477, 22, 23, 468, 68],⟨areaIndex (4,7,9),true,(31667/200000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 469, 15, 10, 456, 32, 66],⟨areaIndex (2,5,7),true,(214319/1000000)⟩⟩, .regular ⟨.polynomial 66,[72, 475, 18, 470, 459, 43, 396],⟨areaIndex (1,7,9),true,(55503/500000)⟩⟩,
   .regular ⟨.polynomial 13,[22, 87, 458, 73, 11, 16, 65],⟨areaIndex (3,4,7),true,(21759/125000)⟩⟩, .regular ⟨.polynomial 14,[35, 481, 488, 1, 497, 448, 72],⟨areaIndex (5,7,9),true,(38301/250000)⟩⟩,
   .regular ⟨.polynomial 15,[32, 443, 489, 20, 17, 7, 399],⟨areaIndex (0,8,9),true,(43849/250000)⟩⟩, .regular ⟨.polynomial 16,[44, 7, 474],⟨areaIndex (0,1,3),true,(492591/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(492591/1000000)⟩, ⟨areaIndex (0,8,9),true,(43849/250000)⟩, ⟨areaIndex (5,7,9),true,(38301/250000)⟩,
   ⟨areaIndex (3,4,7),true,(21759/125000)⟩, ⟨areaIndex (1,7,9),true,(55503/500000)⟩, ⟨areaIndex (2,5,7),true,(214319/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(31667/200000)⟩, ⟨areaIndex (0,2,7),true,(95733/500000)⟩, ⟨areaIndex (0,3,7),true,(205313/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(6689/40000)⟩, ⟨areaIndex (2,5,8),true,(2448/15625)⟩, ⟨areaIndex (1,5,8),true,(165643/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 68,[45, 484, 4],⟨areaIndex (0,1,9),true,(99571/250000)⟩⟩, .regular ⟨.polynomial 55,[8, 485, 52],⟨areaIndex (0,2,9),true,(210477/500000)⟩⟩,
   .regular ⟨.polynomial 69,[492, 490, 15],⟨areaIndex (0,3,4),true,(292549/1000000)⟩⟩, .regular ⟨.polynomial 17,[491, 4, 15],⟨areaIndex (0,4,9),true,(388749/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[479, 70, 7],⟨areaIndex (1,3,4),true,(50293/125000)⟩⟩, .regular ⟨.polynomial 18,[478, 16, 454],⟨areaIndex (1,4,5),true,(351643/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[72, 10, 12],⟨areaIndex (1,4,9),true,(404613/1000000)⟩⟩, .regular ⟨.polynomial 58,[22, 68, 62],⟨areaIndex (2,3,8),true,(363843/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[469, 18, 457],⟨areaIndex (2,4,5),true,(21417/62500)⟩⟩, .regular ⟨.polynomial 59,[471, 60, 15],⟨areaIndex (2,4,9),true,(387823/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 61, 12],⟨areaIndex (2,5,9),true,(504011/1000000)⟩⟩, .regular ⟨.polynomial 22,[464, 20, 456],⟨areaIndex (3,5,9),true,(14129/40000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(14129/40000)⟩, ⟨areaIndex (2,5,9),true,(504011/1000000)⟩, ⟨areaIndex (2,4,9),true,(387823/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(21417/62500)⟩, ⟨areaIndex (2,3,8),true,(363843/1000000)⟩, ⟨areaIndex (1,4,9),true,(404613/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(351643/1000000)⟩, ⟨areaIndex (1,3,4),true,(50293/125000)⟩, ⟨areaIndex (0,4,9),true,(388749/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(292549/1000000)⟩, ⟨areaIndex (0,2,9),true,(210477/500000)⟩, ⟨areaIndex (0,1,9),true,(99571/250000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 60,[461, 24, 457],⟨areaIndex (4,5,9),true,(306353/1000000)⟩⟩, .regular ⟨.polynomial 23,[10],⟨areaIndex (0,1,3),false,(707451/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[14],⟨areaIndex (0,3,4),false,(507409/1000000)⟩⟩, .regular ⟨.polynomial 24,[10],⟨areaIndex (0,1,4),false,(74707/125000)⟩⟩,
   .regular ⟨.polynomial 24,[51],⟨areaIndex (1,3,4),false,(38307/62500)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(612177/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,5,9),false,(693647/1000000)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (4,5,9),false,(495989/1000000)⟩⟩,
   .support 74 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [55, 72] ⟨areaIndex (0,1,7),true,(199687/1000000)⟩, .support 70 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [52, 5] ⟨areaIndex (1,4,7),true,(69233/500000)⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(41083/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[9, 498, 31, 2, 9],⟨areaIndex (0,1,7),false,(204569/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(204569/500000)⟩, ⟨areaIndex (2,3,4),false,(41083/62500)⟩, ⟨areaIndex (1,4,7),true,(69233/500000)⟩,
   ⟨areaIndex (0,1,7),true,(199687/1000000)⟩, ⟨areaIndex (4,5,9),false,(495989/1000000)⟩, ⟨areaIndex (2,5,9),false,(693647/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(612177/1000000)⟩, ⟨areaIndex (1,3,4),false,(38307/62500)⟩, ⟨areaIndex (0,1,4),false,(74707/125000)⟩,
   ⟨areaIndex (0,3,4),false,(507409/1000000)⟩, ⟨areaIndex (0,1,3),false,(707451/1000000)⟩, ⟨areaIndex (4,5,9),true,(306353/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[8, 497, 512, 65, 43, 42, 6],⟨areaIndex (2,5,8),false,(97163/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[9, 498, 513, 66, 32, 505, 487],⟨areaIndex (2,7,8),true,(54161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[10, 499, 514, 67, 23, 21],⟨areaIndex (3,4,8),true,(10813/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[11, 500, 515, 68, 23, 20],⟨areaIndex (4,8,9),true,(123453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[470, 32, 512, 7, 513, 39, 473],⟨areaIndex (5,7,8),true,(102629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[470, 80, 513, 36, 520, 66, 17],⟨areaIndex (3,5,7),true,(90481/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[471, 81, 514, 37, 520, 22, 39],⟨areaIndex (3,7,8),true,(152571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[16, 4, 519, 521, 17, 14],⟨areaIndex (1,3,8),false,(560459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[17, 5, 520, 522, 516, 483, 38],⟨areaIndex (7,8,9),true,(52487/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[16, 36, 11, 508, 17, 18],⟨areaIndex (0,4,7),false,(486583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[17, 37, 12, 509, 512, 498, 24],⟨areaIndex (2,7,9),true,(68867/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[473, 5, 83, 510, 51, 72],⟨areaIndex (2,3,7),true,(21541/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(21541/200000)⟩, ⟨areaIndex (2,7,9),true,(68867/500000)⟩, ⟨areaIndex (0,4,7),false,(486583/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(52487/500000)⟩, ⟨areaIndex (1,3,8),false,(560459/1000000)⟩, ⟨areaIndex (3,7,8),true,(152571/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(90481/250000)⟩, ⟨areaIndex (5,7,8),true,(102629/1000000)⟩, ⟨areaIndex (4,8,9),true,(123453/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(10813/100000)⟩, ⟨areaIndex (2,7,8),true,(54161/500000)⟩, ⟨areaIndex (2,5,8),false,(97163/250000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 5, 83, 511, 536, 527, 521],⟨areaIndex (0,5,7),true,(137353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 40, 499, 1, 55, 75, 31],⟨areaIndex (1,5,7),true,(240227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 41, 500, 2, 80, 66, 511],⟨areaIndex (1,7,8),true,(5401/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[440, 9, 44, 3, 440],⟨areaIndex (3,5,7),false,(36561/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[21, 42, 5, 45, 22, 20],⟨areaIndex (4,5,7),false,(454721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 12, 10, 494, 78, 46],⟨areaIndex (2,5,8),true,(39919/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 13, 489, 491, 59, 60, 522],⟨areaIndex (1,2,8),true,(20387/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[23, 488, 15, 492, 78, 543, 42],⟨areaIndex (0,1,8),true,(25673/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[24, 489, 16, 493, 77, 63, 42],⟨areaIndex (0,2,8),true,(215919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 490, 17, 494, 76, 8, 529],⟨areaIndex (0,7,8),true,(29809/200000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 17],⟨areaIndex (1,3,5),true,(93063/125000)⟩⟩, .regular ⟨.polynomial 31,[21, 18],⟨areaIndex (2,3,5),true,(717801/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(717801/1000000)⟩, ⟨areaIndex (1,3,5),true,(93063/125000)⟩, ⟨areaIndex (0,7,8),true,(29809/200000)⟩,
   ⟨areaIndex (0,2,8),true,(215919/1000000)⟩, ⟨areaIndex (0,1,8),true,(25673/125000)⟩, ⟨areaIndex (1,2,8),true,(20387/200000)⟩,
   ⟨areaIndex (2,5,8),true,(39919/250000)⟩, ⟨areaIndex (4,5,7),false,(454721/1000000)⟩, ⟨areaIndex (3,5,7),false,(36561/62500)⟩,
   ⟨areaIndex (1,7,8),true,(5401/40000)⟩, ⟨areaIndex (1,5,7),true,(240227/1000000)⟩, ⟨areaIndex (0,5,7),true,(137353/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 32,[27, 56, 523],⟨areaIndex (0,1,3),true,(249/500)⟩⟩, .regular ⟨.polynomial 33,[5, 537, 522],⟨areaIndex (0,1,4),true,(48923/125000)⟩⟩,
   .regular ⟨.polynomial 61,[57, 58, 14],⟨areaIndex (0,2,3),true,(126121/250000)⟩⟩, .regular ⟨.polynomial 35,[6, 539, 512],⟨areaIndex (0,2,4),true,(401919/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[542, 540, 25],⟨areaIndex (0,3,4),true,(29413/100000)⟩⟩, .regular ⟨.polynomial 37,[541, 7, 500],⟨areaIndex (0,4,7),true,(67009/200000)⟩⟩,
   .regular ⟨.polynomial 63,[542, 55, 26],⟨areaIndex (0,4,9),true,(391849/1000000)⟩⟩, .regular ⟨.polynomial 38,[530, 33, 58],⟨areaIndex (1,3,4),true,(202769/500000)⟩⟩,
   .regular ⟨.polynomial 39,[531, 17, 25],⟨areaIndex (1,3,8),true,(95149/250000)⟩⟩, .regular ⟨.polynomial 71,[35, 61, 63],⟨areaIndex (1,4,9),true,(407807/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[22, 520, 61],⟨areaIndex (2,3,4),true,(374777/1000000)⟩⟩, .regular ⟨.polynomial 76,[23, 33, 28],⟨areaIndex (2,3,8),true,(184299/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(184299/500000)⟩, ⟨areaIndex (2,3,4),true,(374777/1000000)⟩, ⟨areaIndex (1,4,9),true,(407807/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(95149/250000)⟩, ⟨areaIndex (1,3,4),true,(202769/500000)⟩, ⟨areaIndex (0,4,9),true,(391849/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(67009/200000)⟩, ⟨areaIndex (0,3,4),true,(29413/100000)⟩, ⟨areaIndex (0,2,4),true,(401919/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(126121/250000)⟩, ⟨areaIndex (0,1,4),true,(48923/125000)⟩, ⟨areaIndex (0,1,3),true,(249/500)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 40,[521, 18, 509],⟨areaIndex (2,4,5),true,(86419/250000)⟩⟩, .regular ⟨.polynomial 42,[66, 26, 63],⟨areaIndex (2,5,9),true,(505257/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[36, 27, 29],⟨areaIndex (2,8,9),true,(35103/100000)⟩⟩, .regular ⟨.polynomial 45,[512, 510, 34],⟨areaIndex (4,5,7),true,(288629/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[513, 36, 509],⟨areaIndex (4,5,9),true,(309453/1000000)⟩⟩, .regular ⟨.polynomial 78,[567, 556, 565, 14, 51],⟨areaIndex (0,2,5),true,(20599/200000)⟩⟩,
   .regular ⟨.polynomial 46,[568, 19, 566, 82, 52],⟨areaIndex (1,2,5),true,(56183/500000)⟩⟩, .regular ⟨.polynomial 75,[569, 45, 17, 547, 43],⟨areaIndex (1,2,4),true,(60219/500000)⟩⟩,
   .regular ⟨.polynomial 48,[1, 532, 546, 20, 49],⟨areaIndex (1,2,3),true,(111303/1000000)⟩⟩, .regular ⟨.polynomial 49,[0, 39, 544, 21, 507],⟨areaIndex (2,3,7),true,(108259/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[1, 58, 23, 534, 471],⟨areaIndex (1,3,9),true,(29921/250000)⟩⟩, .regular ⟨.polynomial 65,[18, 544, 559, 15, 55],⟨areaIndex (3,4,8),true,(108873/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(108873/1000000)⟩, ⟨areaIndex (1,3,9),true,(29921/250000)⟩, ⟨areaIndex (2,3,7),true,(108259/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(111303/1000000)⟩, ⟨areaIndex (1,2,4),true,(60219/500000)⟩, ⟨areaIndex (1,2,5),true,(56183/500000)⟩,
   ⟨areaIndex (0,2,5),true,(20599/200000)⟩, ⟨areaIndex (4,5,9),true,(309453/1000000)⟩, ⟨areaIndex (4,5,7),true,(288629/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(35103/100000)⟩, ⟨areaIndex (2,5,9),true,(505257/1000000)⟩, ⟨areaIndex (2,4,5),true,(86419/250000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 72,[560, 14, 17, 545, 56],⟨areaIndex (4,8,9),true,(7777/62500)⟩⟩, .regular ⟨.polynomial 51,[26, 44, 35, 526, 33],⟨areaIndex (1,5,8),true,(21101/125000)⟩⟩,
   .regular ⟨.polynomial 73,[26, 45, 79, 527, 34],⟨areaIndex (2,5,8),true,(40001/250000)⟩⟩, .regular ⟨.polynomial 79,[15, 520, 12, 528, 50],⟨areaIndex (3,8,9),true,(86099/500000)⟩⟩,
   .regular ⟨.polynomial 5,[28, 560, 64, 83, 540, 39, 57],⟨areaIndex (0,3,7),true,(212153/1000000)⟩⟩, .regular ⟨.polynomial 53,[25, 552, 539, 28, 23, 8, 60],⟨areaIndex (0,2,7),true,(12337/62500)⟩⟩,
   .regular ⟨.polynomial 7,[24, 7, 562, 22, 23, 553, 64],⟨areaIndex (4,7,9),true,(5047/31250)⟩⟩, .regular ⟨.polynomial 9,[18, 554, 15, 10, 541, 32, 62],⟨areaIndex (2,5,7),true,(27229/125000)⟩⟩,
   .regular ⟨.polynomial 66,[68, 560, 18, 555, 544, 42, 481],⟨areaIndex (1,7,9),true,(112657/1000000)⟩⟩, .regular ⟨.polynomial 80,[583, 9, 12, 569, 30, 554, 67],⟨areaIndex (2,4,8),true,(47631/500000)⟩⟩,
   .regular ⟨.polynomial 13,[23, 84, 544, 70, 12, 17, 63],⟨areaIndex (3,4,7),true,(178431/1000000)⟩⟩, .regular ⟨.polynomial 14,[36, 567, 574, 2, 583, 534, 69],⟨areaIndex (5,7,9),true,(6181/40000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(6181/40000)⟩, ⟨areaIndex (3,4,7),true,(178431/1000000)⟩, ⟨areaIndex (2,4,8),true,(47631/500000)⟩,
   ⟨areaIndex (1,7,9),true,(112657/1000000)⟩, ⟨areaIndex (2,5,7),true,(27229/125000)⟩, ⟨areaIndex (4,7,9),true,(5047/31250)⟩,
   ⟨areaIndex (0,2,7),true,(12337/62500)⟩, ⟨areaIndex (0,3,7),true,(212153/1000000)⟩, ⟨areaIndex (3,8,9),true,(86099/500000)⟩,
   ⟨areaIndex (2,5,8),true,(40001/250000)⟩, ⟨areaIndex (1,5,8),true,(21101/125000)⟩, ⟨areaIndex (4,8,9),true,(7777/62500)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 15,[33, 529, 575, 21, 18, 8, 485],⟨areaIndex (0,8,9),true,(179261/1000000)⟩⟩, .regular ⟨.polynomial 16,[64, 8, 560],⟨areaIndex (0,1,3),true,(12621/25000)⟩⟩,
   .regular ⟨.polynomial 68,[65, 570, 5],⟨areaIndex (0,1,9),true,(12667/31250)⟩⟩, .regular ⟨.polynomial 81,[42, 575, 5],⟨areaIndex (0,2,4),true,(404181/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[10, 572, 53],⟨areaIndex (0,2,9),true,(214063/500000)⟩⟩, .regular ⟨.polynomial 69,[579, 577, 17],⟨areaIndex (0,3,4),true,(294873/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[578, 5, 17],⟨areaIndex (0,4,9),true,(396693/1000000)⟩⟩, .regular ⟨.polynomial 56,[566, 69, 8],⟨areaIndex (1,3,4),true,(409897/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[565, 18, 541],⟨areaIndex (1,4,5),true,(44351/125000)⟩⟩, .regular ⟨.polynomial 57,[71, 12, 14],⟨areaIndex (1,4,9),true,(412627/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[24, 68, 63],⟨areaIndex (2,3,8),true,(5768/15625)⟩⟩, .regular ⟨.polynomial 20,[13, 20, 544],⟨areaIndex (2,4,5),true,(174133/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(174133/500000)⟩, ⟨areaIndex (2,3,8),true,(5768/15625)⟩, ⟨areaIndex (1,4,9),true,(412627/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(44351/125000)⟩, ⟨areaIndex (1,3,4),true,(409897/1000000)⟩, ⟨areaIndex (0,4,9),true,(396693/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(294873/1000000)⟩, ⟨areaIndex (0,2,9),true,(214063/500000)⟩, ⟨areaIndex (0,2,4),true,(404181/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(12667/31250)⟩, ⟨areaIndex (0,1,3),true,(12621/25000)⟩, ⟨areaIndex (0,8,9),true,(179261/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 59,[558, 61, 17],⟨areaIndex (2,4,9),true,(196119/500000)⟩⟩, .regular ⟨.polynomial 21,[17, 62, 13],⟨areaIndex (2,5,9),true,(510091/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[551, 22, 543],⟨areaIndex (3,5,9),true,(179099/500000)⟩⟩, .regular ⟨.polynomial 60,[548, 26, 544],⟨areaIndex (4,5,9),true,(9701/31250)⟩⟩,
   .regular ⟨.polynomial 23,[10],⟨areaIndex (0,1,3),false,(705127/1000000)⟩⟩, .regular ⟨.polynomial 23,[15],⟨areaIndex (0,3,4),false,(12379/25000)⟩⟩,
   .regular ⟨.polynomial 24,[10],⟨areaIndex (0,1,4),false,(590103/1000000)⟩⟩, .regular ⟨.polynomial 24,[53],⟨areaIndex (1,3,4),false,(76077/125000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(303881/500000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (2,5,9),false,(21549/31250)⟩⟩,
   .regular ⟨.polynomial 26,[8],⟨areaIndex (4,5,9),false,(489909/1000000)⟩⟩, .support 74 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [57, 73] ⟨areaIndex (0,1,7),true,(25653/125000)⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(25653/125000)⟩, ⟨areaIndex (4,5,9),false,(489909/1000000)⟩, ⟨areaIndex (2,5,9),false,(21549/31250)⟩,
   ⟨areaIndex (2,4,5),false,(303881/500000)⟩, ⟨areaIndex (1,3,4),false,(76077/125000)⟩, ⟨areaIndex (0,1,4),false,(590103/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(12379/25000)⟩, ⟨areaIndex (0,1,3),false,(705127/1000000)⟩, ⟨areaIndex (4,5,9),true,(9701/31250)⟩,
   ⟨areaIndex (3,5,9),true,(179099/500000)⟩, ⟨areaIndex (2,5,9),true,(510091/1000000)⟩, ⟨areaIndex (2,4,9),true,(196119/500000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.support 70 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [54, 5] ⟨areaIndex (1,4,7),true,(141779/1000000)⟩, .regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(325867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[7, 583, 598, 66, 44, 43, 5],⟨areaIndex (2,5,8),false,(23891/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[8, 584, 599, 67, 33, 591, 573],⟨areaIndex (2,7,8),true,(27363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[9, 585, 600, 68, 22, 20],⟨areaIndex (3,4,8),true,(111071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[10, 586, 601, 69, 22, 19],⟨areaIndex (4,8,9),true,(31887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[556, 33, 598, 6, 599, 40, 559],⟨areaIndex (5,7,8),true,(103049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[556, 80, 599, 37, 606, 67, 16],⟨areaIndex (3,5,7),true,(364337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[557, 81, 600, 38, 606, 21, 40],⟨areaIndex (3,7,8),true,(77733/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[15, 4, 605, 607, 16, 13],⟨areaIndex (1,3,8),false,(110913/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[16, 5, 606, 608, 602, 569, 39],⟨areaIndex (7,8,9),true,(52933/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[15, 36, 10, 594, 16, 17],⟨areaIndex (0,4,7),false,(95563/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(95563/200000)⟩, ⟨areaIndex (7,8,9),true,(52933/500000)⟩, ⟨areaIndex (1,3,8),false,(110913/200000)⟩,
   ⟨areaIndex (3,7,8),true,(77733/500000)⟩, ⟨areaIndex (3,5,7),true,(364337/1000000)⟩, ⟨areaIndex (5,7,8),true,(103049/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(31887/250000)⟩, ⟨areaIndex (3,4,8),true,(111071/1000000)⟩, ⟨areaIndex (2,7,8),true,(27363/250000)⟩,
   ⟨areaIndex (2,5,8),false,(23891/62500)⟩, ⟨areaIndex (2,3,4),false,(325867/500000)⟩, ⟨areaIndex (1,4,7),true,(141779/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[16, 37, 11, 595, 598, 584, 23],⟨areaIndex (2,7,9),true,(5549/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[17, 38, 12, 596, 17],⟨areaIndex (3,4,7),false,(373837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[560, 6, 84, 597, 53, 74],⟨areaIndex (2,3,7),true,(108531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[5, 6, 84, 598, 623, 614, 608],⟨areaIndex (0,5,7),true,(138287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 41, 586, 1, 57, 77, 31],⟨areaIndex (1,5,7),true,(121471/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 42, 587, 2, 82, 68, 598],⟨areaIndex (1,7,8),true,(27297/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[20, 42, 5, 46, 21, 19],⟨areaIndex (4,5,7),false,(224133/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 12, 574, 576, 59, 60, 607],⟨areaIndex (1,2,8),true,(4133/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[21, 573, 14, 577, 78, 628, 41],⟨areaIndex (0,1,8),true,(41787/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[22, 574, 15, 578, 41, 63, 40],⟨areaIndex (0,2,8),true,(221889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 575, 16, 579, 76, 6, 614],⟨areaIndex (0,7,8),true,(75369/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[24, 576, 17, 580, 35, 33],⟨areaIndex (2,5,8),true,(81471/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(81471/500000)⟩, ⟨areaIndex (0,7,8),true,(75369/500000)⟩, ⟨areaIndex (0,2,8),true,(221889/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(41787/200000)⟩, ⟨areaIndex (1,2,8),true,(4133/40000)⟩, ⟨areaIndex (4,5,7),false,(224133/500000)⟩,
   ⟨areaIndex (1,7,8),true,(27297/200000)⟩, ⟨areaIndex (1,5,7),true,(121471/500000)⟩, ⟨areaIndex (0,5,7),true,(138287/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(108531/1000000)⟩, ⟨areaIndex (3,4,7),false,(373837/1000000)⟩, ⟨areaIndex (2,7,9),true,(5549/40000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 30,[6, 17],⟨areaIndex (1,3,5),true,(46649/62500)⟩⟩, .regular ⟨.polynomial 31,[21, 18],⟨areaIndex (2,3,5),true,(719351/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 57, 609],⟨areaIndex (0,1,3),true,(510377/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 623, 608],⟨areaIndex (0,1,4),true,(78987/200000)⟩⟩,
   .regular ⟨.polynomial 61,[58, 59, 13],⟨areaIndex (0,2,3),true,(129519/250000)⟩⟩, .regular ⟨.polynomial 35,[7, 625, 55],⟨areaIndex (0,2,4),true,(410151/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[628, 626, 25],⟨areaIndex (0,3,4),true,(297071/1000000)⟩⟩, .regular ⟨.polynomial 37,[627, 8, 586],⟨areaIndex (0,4,7),true,(168369/500000)⟩⟩,
   .regular ⟨.polynomial 63,[628, 55, 26],⟨areaIndex (0,4,9),true,(399809/1000000)⟩⟩, .regular ⟨.polynomial 38,[616, 32, 58],⟨areaIndex (1,3,4),true,(41321/100000)⟩⟩,
   .regular ⟨.polynomial 39,[617, 16, 25],⟨areaIndex (1,3,8),true,(384951/1000000)⟩⟩, .regular ⟨.polynomial 71,[34, 62, 64],⟨areaIndex (1,4,9),true,(20797/50000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(20797/50000)⟩, ⟨areaIndex (1,3,8),true,(384951/1000000)⟩, ⟨areaIndex (1,3,4),true,(41321/100000)⟩,
   ⟨areaIndex (0,4,9),true,(399809/1000000)⟩, ⟨areaIndex (0,4,7),true,(168369/500000)⟩, ⟨areaIndex (0,3,4),true,(297071/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(410151/1000000)⟩, ⟨areaIndex (0,2,3),true,(129519/250000)⟩, ⟨areaIndex (0,1,4),true,(78987/200000)⟩,
   ⟨areaIndex (0,1,3),true,(510377/1000000)⟩, ⟨areaIndex (2,3,5),true,(719351/1000000)⟩, ⟨areaIndex (1,3,5),true,(46649/62500)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 82,[19, 63, 60],⟨areaIndex (1,5,9),true,(127531/250000)⟩⟩, .regular ⟨.polynomial 64,[22, 607, 62],⟨areaIndex (2,3,4),true,(189981/500000)⟩⟩,
   .regular ⟨.polynomial 76,[23, 34, 29],⟨areaIndex (2,3,8),true,(373449/1000000)⟩⟩, .regular ⟨.polynomial 40,[65, 15, 596],⟨areaIndex (2,4,5),true,(87801/250000)⟩⟩,
   .regular ⟨.polynomial 42,[68, 27, 64],⟨areaIndex (2,5,9),true,(255541/500000)⟩⟩, .regular ⟨.polynomial 43,[37, 28, 30],⟨areaIndex (2,8,9),true,(354043/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[599, 597, 35],⟨areaIndex (4,5,7),true,(289049/1000000)⟩⟩, .regular ⟨.polynomial 77,[600, 37, 596],⟨areaIndex (4,5,9),true,(78387/250000)⟩⟩,
   .regular ⟨.polynomial 78,[654, 643, 652, 15, 51],⟨areaIndex (0,2,5),true,(105127/1000000)⟩⟩, .regular ⟨.polynomial 46,[655, 20, 653, 84, 52],⟨areaIndex (1,2,5),true,(113121/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 618, 632, 20, 48],⟨areaIndex (1,2,3),true,(112273/1000000)⟩⟩, .regular ⟨.polynomial 49,[0, 39, 630, 21, 593],⟨areaIndex (2,3,7),true,(54517/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(54517/500000)⟩, ⟨areaIndex (1,2,3),true,(112273/1000000)⟩, ⟨areaIndex (1,2,5),true,(113121/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(105127/1000000)⟩, ⟨areaIndex (4,5,9),true,(78387/250000)⟩, ⟨areaIndex (4,5,7),true,(289049/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(354043/1000000)⟩, ⟨areaIndex (2,5,9),true,(255541/500000)⟩, ⟨areaIndex (2,4,5),true,(87801/250000)⟩,
   ⟨areaIndex (2,3,8),true,(373449/1000000)⟩, ⟨areaIndex (2,3,4),true,(189981/500000)⟩, ⟨areaIndex (1,5,9),true,(127531/250000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 1,[1, 57, 23, 620, 557],⟨areaIndex (1,3,9),true,(12087/100000)⟩⟩, .regular ⟨.polynomial 65,[18, 630, 645, 15, 54],⟨areaIndex (3,4,8),true,(5597/50000)⟩⟩,
   .regular ⟨.polynomial 72,[646, 14, 17, 631, 55],⟨areaIndex (4,8,9),true,(128561/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 60, 650, 10, 560],⟨areaIndex (0,5,9),true,(19873/100000)⟩⟩,
   .regular ⟨.polynomial 83,[12, 605, 11, 609, 53],⟨areaIndex (2,5,8),true,(20461/125000)⟩⟩, .regular ⟨.polynomial 79,[14, 606, 11, 614, 50],⟨areaIndex (3,8,9),true,(176993/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[28, 646, 63, 84, 626, 38, 56],⟨areaIndex (0,3,7),true,(109101/500000)⟩⟩, .regular ⟨.polynomial 53,[25, 638, 625, 28, 23, 8, 59],⟨areaIndex (0,2,7),true,(10139/50000)⟩⟩,
   .regular ⟨.polynomial 7,[24, 7, 648, 22, 23, 639, 63],⟨areaIndex (4,7,9),true,(20619/125000)⟩⟩, .regular ⟨.polynomial 9,[17, 640, 14, 10, 627, 32, 61],⟨areaIndex (2,5,7),true,(221039/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[67, 646, 17, 641, 630, 41, 567],⟨areaIndex (1,7,9),true,(57021/500000)⟩⟩, .regular ⟨.polynomial 80,[669, 9, 12, 655, 30, 640, 66],⟨areaIndex (2,4,8),true,(97901/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(97901/1000000)⟩, ⟨areaIndex (1,7,9),true,(57021/500000)⟩, ⟨areaIndex (2,5,7),true,(221039/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(20619/125000)⟩, ⟨areaIndex (0,2,7),true,(10139/50000)⟩, ⟨areaIndex (0,3,7),true,(109101/500000)⟩,
   ⟨areaIndex (3,8,9),true,(176993/1000000)⟩, ⟨areaIndex (2,5,8),true,(20461/125000)⟩, ⟨areaIndex (0,5,9),true,(19873/100000)⟩,
   ⟨areaIndex (4,8,9),true,(128561/1000000)⟩, ⟨areaIndex (3,4,8),true,(5597/50000)⟩, ⟨areaIndex (1,3,9),true,(12087/100000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 84,[26, 53, 59, 621, 643, 617, 46],⟨areaIndex (1,5,8),true,(43077/250000)⟩⟩, .regular ⟨.polynomial 85,[33, 614, 642, 9, 657, 24, 62],⟨areaIndex (0,1,8),true,(209533/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 86, 632, 71, 14, 18, 64],⟨areaIndex (3,4,7),true,(22879/125000)⟩⟩, .regular ⟨.polynomial 14,[38, 655, 662, 4, 671, 622, 70],⟨areaIndex (5,7,9),true,(15583/100000)⟩⟩,
   .regular ⟨.polynomial 15,[35, 617, 663, 22, 19, 10, 573],⟨areaIndex (0,8,9),true,(91271/500000)⟩⟩, .regular ⟨.polynomial 16,[65, 10, 648],⟨areaIndex (0,1,3),true,(258213/500000)⟩⟩,
   .regular ⟨.polynomial 86,[4, 662, 647],⟨areaIndex (0,1,4),true,(395533/1000000)⟩⟩, .regular ⟨.polynomial 68,[67, 659, 8],⟨areaIndex (0,1,9),true,(206133/500000)⟩⟩,
   .regular ⟨.polynomial 81,[46, 664, 8],⟨areaIndex (0,2,4),true,(41279/100000)⟩⟩, .regular ⟨.polynomial 55,[13, 661, 56],⟨areaIndex (0,2,9),true,(86901/200000)⟩⟩,
   .regular ⟨.polynomial 69,[668, 666, 20],⟨areaIndex (0,3,4),true,(14897/50000)⟩⟩, .regular ⟨.polynomial 17,[667, 6, 20],⟨areaIndex (0,4,9),true,(404103/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(404103/1000000)⟩, ⟨areaIndex (0,3,4),true,(14897/50000)⟩, ⟨areaIndex (0,2,9),true,(86901/200000)⟩,
   ⟨areaIndex (0,2,4),true,(41279/100000)⟩, ⟨areaIndex (0,1,9),true,(206133/500000)⟩, ⟨areaIndex (0,1,4),true,(395533/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(258213/500000)⟩, ⟨areaIndex (0,8,9),true,(91271/500000)⟩, ⟨areaIndex (5,7,9),true,(15583/100000)⟩,
   ⟨areaIndex (3,4,7),true,(22879/125000)⟩, ⟨areaIndex (0,1,8),true,(209533/1000000)⟩, ⟨areaIndex (1,5,8),true,(43077/250000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 56,[655, 71, 9],⟨areaIndex (1,3,4),true,(417811/1000000)⟩⟩, .regular ⟨.polynomial 18,[654, 12, 630],⟨areaIndex (1,4,5),true,(89577/250000)⟩⟩,
   .regular ⟨.polynomial 57,[73, 15, 17],⟨areaIndex (1,4,9),true,(420773/1000000)⟩⟩, .regular ⟨.polynomial 58,[27, 71, 66],⟨areaIndex (2,3,8),true,(5843/15625)⟩⟩,
   .regular ⟨.polynomial 20,[16, 23, 633],⟨areaIndex (2,4,5),true,(354589/1000000)⟩⟩, .regular ⟨.polynomial 59,[647, 64, 20],⟨areaIndex (2,4,9),true,(396677/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[20, 65, 14],⟨areaIndex (2,5,9),true,(257797/500000)⟩⟩, .regular ⟨.polynomial 22,[640, 25, 632],⟨areaIndex (3,5,9),true,(362993/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[637, 29, 633],⟨areaIndex (4,5,9),true,(314561/1000000)⟩⟩, .regular ⟨.polynomial 23,[10],⟨areaIndex (0,1,3),false,(35103/50000)⟩⟩,
   .regular ⟨.polynomial 23,[16],⟨areaIndex (0,3,4),false,(241787/500000)⟩⟩, .regular ⟨.polynomial 24,[10],⟨areaIndex (0,1,4),false,(582189/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(582189/1000000)⟩, ⟨areaIndex (0,3,4),false,(241787/500000)⟩, ⟨areaIndex (0,1,3),false,(35103/50000)⟩,
   ⟨areaIndex (4,5,9),true,(314561/1000000)⟩, ⟨areaIndex (3,5,9),true,(362993/1000000)⟩, ⟨areaIndex (2,5,9),true,(257797/500000)⟩,
   ⟨areaIndex (2,4,9),true,(396677/1000000)⟩, ⟨areaIndex (2,4,5),true,(354589/1000000)⟩, ⟨areaIndex (2,3,8),true,(5843/15625)⟩,
   ⟨areaIndex (1,4,9),true,(420773/1000000)⟩, ⟨areaIndex (1,4,5),true,(89577/250000)⟩, ⟨areaIndex (1,3,4),true,(417811/1000000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 24,[17],⟨areaIndex (1,3,4),false,(604467/1000000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(603323/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,5,9),false,(685439/1000000)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (4,5,9),false,(242203/500000)⟩⟩,
   .support 74 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [21, 76] ⟨areaIndex (0,1,7),true,(21079/100000)⟩, .support 70 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [57, 5] ⟨areaIndex (1,4,7),true,(1451/10000)⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(645411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[9, 674, 36, 2, 9],⟨areaIndex (0,1,7),false,(195429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[8, 673, 688, 30, 47, 46, 6],⟨areaIndex (2,5,8),false,(93927/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[9, 674, 689, 31, 37, 681, 663],⟨areaIndex (2,7,8),true,(13817/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[10, 675, 690, 32, 23, 21],⟨areaIndex (3,4,8),true,(22867/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[11, 676, 691, 33, 23, 20],⟨areaIndex (4,8,9),true,(131767/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(131767/1000000)⟩, ⟨areaIndex (3,4,8),true,(22867/200000)⟩, ⟨areaIndex (2,7,8),true,(13817/125000)⟩,
   ⟨areaIndex (2,5,8),false,(93927/250000)⟩, ⟨areaIndex (0,1,7),false,(195429/500000)⟩, ⟨areaIndex (2,3,4),false,(645411/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(1451/10000)⟩, ⟨areaIndex (0,1,7),true,(21079/100000)⟩, ⟨areaIndex (4,5,9),false,(242203/500000)⟩,
   ⟨areaIndex (2,5,9),false,(685439/1000000)⟩, ⟨areaIndex (2,4,5),false,(603323/1000000)⟩, ⟨areaIndex (1,3,4),false,(604467/1000000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[646, 37, 688, 7, 689, 35, 649],⟨areaIndex (5,7,8),true,(103513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[646, 84, 689, 41, 696, 71, 17],⟨areaIndex (3,5,7),true,(36667/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[647, 85, 690, 42, 696, 22, 44],⟨areaIndex (3,7,8),true,(158257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[16, 4, 695, 697, 17, 14],⟨areaIndex (1,3,8),false,(548273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[17, 5, 696, 698, 692, 659, 43],⟨areaIndex (7,8,9),true,(106837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[16, 38, 11, 684, 17, 18],⟨areaIndex (0,4,7),false,(93789/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[17, 39, 12, 685, 688, 674, 24],⟨areaIndex (2,7,9),true,(69861/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[18, 40, 13, 686, 18],⟨areaIndex (3,4,7),false,(366367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[650, 6, 87, 687, 57, 78],⟨areaIndex (2,3,7),true,(109299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[5, 6, 87, 688, 713, 704, 698],⟨areaIndex (0,5,7),true,(69651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[15, 43, 676, 1, 60, 81, 32],⟨areaIndex (1,5,7),true,(61473/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[16, 44, 677, 2, 87, 72, 688],⟨areaIndex (1,7,8),true,(34499/250000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(34499/250000)⟩, ⟨areaIndex (1,5,7),true,(61473/250000)⟩, ⟨areaIndex (0,5,7),true,(69651/500000)⟩,
   ⟨areaIndex (2,3,7),true,(109299/1000000)⟩, ⟨areaIndex (3,4,7),false,(366367/1000000)⟩, ⟨areaIndex (2,7,9),true,(69861/500000)⟩,
   ⟨areaIndex (0,4,7),false,(93789/200000)⟩, ⟨areaIndex (7,8,9),true,(106837/1000000)⟩, ⟨areaIndex (1,3,8),false,(548273/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(158257/1000000)⟩, ⟨areaIndex (3,5,7),true,(36667/100000)⟩, ⟨areaIndex (5,7,8),true,(103513/1000000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,9, true⟩,[21, 44, 5, 50, 680, 28],⟨areaIndex (3,7,9),true,(2973/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[21, 662, 13, 666, 42, 717, 41],⟨areaIndex (0,1,8),true,(212377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[22, 663, 14, 667, 41, 65, 40],⟨areaIndex (0,2,8),true,(227431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 664, 15, 668, 79, 5, 703],⟨areaIndex (0,7,8),true,(152389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[24, 665, 16, 669, 35, 33],⟨areaIndex (2,5,8),true,(20883/125000)⟩⟩, .regular ⟨.polynomial 30,[5, 16],⟨areaIndex (1,3,5),true,(748359/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 17],⟨areaIndex (2,3,5),true,(720899/1000000)⟩⟩, .regular ⟨.polynomial 32,[26, 60, 698],⟨areaIndex (0,1,3),true,(65249/125000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 712, 697],⟨areaIndex (0,1,4),true,(398377/1000000)⟩⟩, .regular ⟨.polynomial 61,[61, 62, 12],⟨areaIndex (0,2,3),true,(530281/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 714, 58],⟨areaIndex (0,2,4),true,(104583/250000)⟩⟩, .regular ⟨.polynomial 62,[717, 715, 24],⟨areaIndex (0,3,4),true,(60067/200000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(60067/200000)⟩, ⟨areaIndex (0,2,4),true,(104583/250000)⟩, ⟨areaIndex (0,2,3),true,(530281/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(398377/1000000)⟩, ⟨areaIndex (0,1,3),true,(65249/125000)⟩, ⟨areaIndex (2,3,5),true,(720899/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(748359/1000000)⟩, ⟨areaIndex (2,5,8),true,(20883/125000)⟩, ⟨areaIndex (0,7,8),true,(152389/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(227431/1000000)⟩, ⟨areaIndex (0,1,8),true,(212377/1000000)⟩, ⟨areaIndex (3,7,9),true,(2973/31250)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 37,[716, 8, 675],⟨areaIndex (0,4,7),true,(338389/1000000)⟩⟩, .regular ⟨.polynomial 63,[717, 56, 25],⟨areaIndex (0,4,9),true,(407309/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[705, 32, 59],⟨areaIndex (1,3,4),true,(105283/250000)⟩⟩, .regular ⟨.polynomial 71,[33, 64, 66],⟨areaIndex (1,4,9),true,(212047/500000)⟩⟩,
   .regular ⟨.polynomial 82,[17, 65, 60],⟨areaIndex (1,5,9),true,(128941/250000)⟩⟩, .regular ⟨.polynomial 64,[20, 695, 62],⟨areaIndex (2,3,4),true,(385331/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[21, 32, 27],⟨areaIndex (2,3,8),true,(94523/250000)⟩⟩, .regular ⟨.polynomial 40,[67, 14, 684],⟨areaIndex (2,4,5),true,(71593/200000)⟩⟩,
   .regular ⟨.polynomial 42,[70, 25, 64],⟨areaIndex (2,5,9),true,(516591/1000000)⟩⟩, .regular ⟨.polynomial 43,[35, 26, 28],⟨areaIndex (2,8,9),true,(71419/200000)⟩⟩,
   .regular ⟨.polynomial 45,[687, 685, 33],⟨areaIndex (4,5,7),true,(289513/1000000)⟩⟩, .regular ⟨.polynomial 77,[688, 35, 684],⟨areaIndex (4,5,9),true,(317767/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(317767/1000000)⟩, ⟨areaIndex (4,5,7),true,(289513/1000000)⟩, ⟨areaIndex (2,8,9),true,(71419/200000)⟩,
   ⟨areaIndex (2,5,9),true,(516591/1000000)⟩, ⟨areaIndex (2,4,5),true,(71593/200000)⟩, ⟨areaIndex (2,3,8),true,(94523/250000)⟩,
   ⟨areaIndex (2,3,4),true,(385331/1000000)⟩, ⟨areaIndex (1,5,9),true,(128941/250000)⟩, ⟨areaIndex (1,4,9),true,(212047/500000)⟩,
   ⟨areaIndex (1,3,4),true,(105283/250000)⟩, ⟨areaIndex (0,4,9),true,(407309/1000000)⟩, ⟨areaIndex (0,4,7),true,(338389/1000000)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 78,[742, 731, 740, 14, 50],⟨areaIndex (0,2,5),true,(107203/1000000)⟩⟩, .regular ⟨.polynomial 46,[743, 19, 741, 86, 51],⟨areaIndex (1,2,5),true,(22801/200000)⟩⟩,
   .regular ⟨.polynomial 75,[744, 44, 17, 722, 42],⟨areaIndex (1,2,4),true,(129313/1000000)⟩⟩, .regular ⟨.polynomial 48,[1, 707, 721, 20, 48],⟨areaIndex (1,2,3),true,(113279/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 38, 719, 21, 682],⟨areaIndex (2,3,7),true,(54909/500000)⟩⟩, .regular ⟨.polynomial 1,[1, 57, 23, 709, 646],⟨areaIndex (1,3,9),true,(122069/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[18, 719, 734, 15, 54],⟨areaIndex (3,4,8),true,(7203/62500)⟩⟩, .regular ⟨.polynomial 72,[735, 15, 17, 720, 55],⟨areaIndex (4,8,9),true,(132809/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 60, 739, 11, 649],⟨areaIndex (0,5,9),true,(201811/1000000)⟩⟩, .regular ⟨.polynomial 83,[13, 694, 12, 698, 53],⟨areaIndex (2,5,8),true,(5247/31250)⟩⟩,
   .regular ⟨.polynomial 79,[15, 695, 12, 703, 49],⟨areaIndex (3,8,9),true,(90991/500000)⟩⟩, .regular ⟨.polynomial 5,[28, 735, 63, 87, 715, 37, 56],⟨areaIndex (0,3,7),true,(224099/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(224099/1000000)⟩, ⟨areaIndex (3,8,9),true,(90991/500000)⟩, ⟨areaIndex (2,5,8),true,(5247/31250)⟩,
   ⟨areaIndex (0,5,9),true,(201811/1000000)⟩, ⟨areaIndex (4,8,9),true,(132809/1000000)⟩, ⟨areaIndex (3,4,8),true,(7203/62500)⟩,
   ⟨areaIndex (1,3,9),true,(122069/1000000)⟩, ⟨areaIndex (2,3,7),true,(54909/500000)⟩, ⟨areaIndex (1,2,3),true,(113279/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(129313/1000000)⟩, ⟨areaIndex (1,2,5),true,(22801/200000)⟩, ⟨areaIndex (0,2,5),true,(107203/1000000)⟩] ++ state55

theorem steps56_checked : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 53,[25, 727, 714, 28, 23, 8, 59],⟨areaIndex (0,2,7),true,(26011/125000)⟩⟩, .regular ⟨.polynomial 7,[24, 7, 737, 22, 23, 728, 63],⟨areaIndex (4,7,9),true,(168577/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 729, 15, 10, 716, 32, 61],⟨areaIndex (2,5,7),true,(56117/250000)⟩⟩, .regular ⟨.polynomial 66,[67, 735, 18, 730, 719, 40, 656],⟨areaIndex (1,7,9),true,(115401/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[758, 9, 12, 744, 30, 729, 66],⟨areaIndex (2,4,8),true,(100517/1000000)⟩⟩, .regular ⟨.polynomial 84,[26, 52, 59, 710, 732, 706, 45],⟨areaIndex (1,5,8),true,(89713/500000)⟩⟩,
   .regular ⟨.polynomial 85,[33, 703, 731, 9, 746, 25, 62],⟨areaIndex (0,1,8),true,(214249/1000000)⟩⟩, .regular ⟨.polynomial 13,[25, 87, 721, 71, 14, 19, 64],⟨areaIndex (3,4,7),true,(46941/250000)⟩⟩,
   .regular ⟨.polynomial 87,[15, 705, 58, 72, 25, 88, 65],⟨areaIndex (3,7,8),true,(79697/500000)⟩⟩, .regular ⟨.polynomial 14,[39, 745, 752, 5, 761, 44, 71],⟨areaIndex (5,7,9),true,(39399/250000)⟩⟩,
   .regular ⟨.polynomial 15,[36, 707, 753, 24, 21, 11, 663],⟨areaIndex (0,8,9),true,(185727/1000000)⟩⟩, .regular ⟨.polynomial 16,[66, 11, 738],⟨areaIndex (0,1,3),true,(527889/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(527889/1000000)⟩, ⟨areaIndex (0,8,9),true,(185727/1000000)⟩, ⟨areaIndex (5,7,9),true,(39399/250000)⟩,
   ⟨areaIndex (3,7,8),true,(79697/500000)⟩, ⟨areaIndex (3,4,7),true,(46941/250000)⟩, ⟨areaIndex (0,1,8),true,(214249/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(89713/500000)⟩, ⟨areaIndex (2,4,8),true,(100517/1000000)⟩, ⟨areaIndex (1,7,9),true,(115401/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(56117/250000)⟩, ⟨areaIndex (4,7,9),true,(168577/1000000)⟩, ⟨areaIndex (0,2,7),true,(26011/125000)⟩] ++ state56

theorem steps57_checked : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 86,[5, 752, 737],⟨areaIndex (0,1,4),true,(400249/1000000)⟩⟩, .regular ⟨.polynomial 68,[68, 749, 9],⟨areaIndex (0,1,9),true,(419191/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[47, 754, 9],⟨areaIndex (0,2,4),true,(105237/250000)⟩⟩, .regular ⟨.polynomial 55,[14, 751, 56],⟨areaIndex (0,2,9),true,(44081/100000)⟩⟩,
   .regular ⟨.polynomial 69,[758, 756, 21],⟨areaIndex (0,3,4),true,(4707/15625)⟩⟩, .regular ⟨.polynomial 17,[757, 6, 21],⟨areaIndex (0,4,9),true,(25721/62500)⟩⟩,
   .regular ⟨.polynomial 56,[745, 72, 10],⟨areaIndex (1,3,4),true,(53233/125000)⟩⟩, .regular ⟨.polynomial 88,[746, 55, 10],⟨areaIndex (1,3,8),true,(39039/100000)⟩⟩,
   .regular ⟨.polynomial 18,[745, 14, 721],⟨areaIndex (1,4,5),true,(182713/500000)⟩⟩, .regular ⟨.polynomial 57,[75, 17, 19],⟨areaIndex (1,4,9),true,(214539/500000)⟩⟩,
   .regular ⟨.polynomial 58,[29, 72, 13],⟨areaIndex (2,3,8),true,(94937/250000)⟩⟩, .regular ⟨.polynomial 20,[18, 25, 724],⟨areaIndex (2,4,5),true,(361421/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(361421/1000000)⟩, ⟨areaIndex (2,3,8),true,(94937/250000)⟩, ⟨areaIndex (1,4,9),true,(214539/500000)⟩,
   ⟨areaIndex (1,4,5),true,(182713/500000)⟩, ⟨areaIndex (1,3,8),true,(39039/100000)⟩, ⟨areaIndex (1,3,4),true,(53233/125000)⟩,
   ⟨areaIndex (0,4,9),true,(25721/62500)⟩, ⟨areaIndex (0,3,4),true,(4707/15625)⟩, ⟨areaIndex (0,2,9),true,(44081/100000)⟩,
   ⟨areaIndex (0,2,4),true,(105237/250000)⟩, ⟨areaIndex (0,1,9),true,(419191/1000000)⟩, ⟨areaIndex (0,1,4),true,(400249/1000000)⟩] ++ state57

theorem steps58_checked : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 59,[738, 65, 22],⟨areaIndex (2,4,9),true,(401299/1000000)⟩⟩, .regular ⟨.polynomial 21,[22, 66, 15],⟨areaIndex (2,5,9),true,(260893/500000)⟩⟩,
   .regular ⟨.polynomial 22,[731, 27, 723],⟨areaIndex (3,5,9),true,(183991/500000)⟩⟩, .regular ⟨.polynomial 60,[728, 31, 724],⟨areaIndex (4,5,9),true,(318809/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11],⟨areaIndex (0,1,3),false,(10918/15625)⟩⟩, .regular ⟨.polynomial 23,[17],⟨areaIndex (0,3,4),false,(472111/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[11],⟨areaIndex (0,1,4),false,(71767/125000)⟩⟩, .regular ⟨.polynomial 24,[18],⟨areaIndex (1,3,4),false,(599751/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,9),false,(638579/1000000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(598701/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (2,5,9),false,(681191/1000000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (4,5,9),false,(239107/500000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(239107/500000)⟩, ⟨areaIndex (2,5,9),false,(681191/1000000)⟩, ⟨areaIndex (2,4,5),false,(598701/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(638579/1000000)⟩, ⟨areaIndex (1,3,4),false,(599751/1000000)⟩, ⟨areaIndex (0,1,4),false,(71767/125000)⟩,
   ⟨areaIndex (0,3,4),false,(472111/1000000)⟩, ⟨areaIndex (0,1,3),false,(10918/15625)⟩, ⟨areaIndex (4,5,9),true,(318809/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(183991/500000)⟩, ⟨areaIndex (2,5,9),true,(260893/500000)⟩, ⟨areaIndex (2,4,9),true,(401299/1000000)⟩] ++ state58

theorem steps59_checked : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.support 74 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [23, 78] ⟨areaIndex (0,1,7),true,(108387/500000)⟩, .support 70 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [60, 6] ⟨areaIndex (1,4,7),true,(5939/40000)⟩,
   .regular ⟨.polynomial 29,[14],⟨areaIndex (2,3,4),false,(638579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[10, 766, 39, 2, 10],⟨areaIndex (0,1,7),false,(381653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[11, 767, 40, 3, 9, 10],⟨areaIndex (0,4,7),false,(466071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[12, 768, 41, 4, 28, 9],⟨areaIndex (1,4,7),false,(274309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[11, 767, 782, 35, 53, 52, 8],⟨areaIndex (2,5,8),false,(368911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[12, 768, 783, 36, 42, 775, 757],⟨areaIndex (2,7,8),true,(55821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[13, 769, 784, 37, 27, 25],⟨areaIndex (3,4,8),true,(117779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[14, 770, 785, 38, 27, 23],⟨areaIndex (4,8,9),true,(34041/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[740, 42, 782, 9, 783, 40, 743],⟨areaIndex (5,7,8),true,(13057/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[740, 88, 783, 46, 790, 76, 20],⟨areaIndex (3,5,7),true,(369131/1000000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(369131/1000000)⟩, ⟨areaIndex (5,7,8),true,(13057/125000)⟩, ⟨areaIndex (4,8,9),true,(34041/250000)⟩,
   ⟨areaIndex (3,4,8),true,(117779/1000000)⟩, ⟨areaIndex (2,7,8),true,(55821/500000)⟩, ⟨areaIndex (2,5,8),false,(368911/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(274309/1000000)⟩, ⟨areaIndex (0,4,7),false,(466071/1000000)⟩, ⟨areaIndex (0,1,7),false,(381653/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(638579/1000000)⟩, ⟨areaIndex (1,4,7),true,(5939/40000)⟩, ⟨areaIndex (0,1,7),true,(108387/500000)⟩] ++ state59

theorem steps60_checked : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[741, 89, 784, 47, 790, 25, 49],⟨areaIndex (3,7,8),true,(32263/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[19, 4, 789, 791, 20, 17],⟨areaIndex (1,3,8),false,(108321/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[20, 5, 790, 792, 786, 85, 48],⟨areaIndex (7,8,9),true,(27077/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[10, 750, 83, 791, 805, 60, 783],⟨areaIndex (1,2,8),true,(104873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[20, 44, 14, 779, 23, 35],⟨areaIndex (0,3,7),false,(23169/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[21, 45, 15, 780, 22, 23],⟨areaIndex (0,4,7),false,(459851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[22, 46, 16, 781, 784, 770, 29],⟨areaIndex (2,7,9),true,(70403/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[23, 47, 17, 782, 23],⟨areaIndex (3,4,7),false,(89569/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[746, 8, 93, 783, 64, 85],⟨areaIndex (2,3,7),true,(1101/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[7, 8, 93, 784, 809, 800, 794],⟨areaIndex (0,5,7),true,(140391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[19, 50, 772, 1, 68, 88, 37],⟨areaIndex (1,5,7),true,(124869/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[20, 51, 773, 2, 7, 39, 784],⟨areaIndex (1,7,8),true,(139801/1000000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(139801/1000000)⟩, ⟨areaIndex (1,5,7),true,(124869/500000)⟩, ⟨areaIndex (0,5,7),true,(140391/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(1101/10000)⟩, ⟨areaIndex (3,4,7),false,(89569/250000)⟩, ⟨areaIndex (2,7,9),true,(70403/500000)⟩,
   ⟨areaIndex (0,4,7),false,(459851/1000000)⟩, ⟨areaIndex (0,3,7),false,(23169/62500)⟩, ⟨areaIndex (1,2,8),true,(104873/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(27077/250000)⟩, ⟨areaIndex (1,3,8),false,(108321/200000)⟩, ⟨areaIndex (3,7,8),true,(32263/200000)⟩] ++ state60

theorem steps61_checked : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[25, 50, 5, 57, 25],⟨areaIndex (2,5,7),false,(382789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,9, true⟩,[26, 51, 6, 58, 777, 34],⟨areaIndex (3,7,9),true,(97579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, false⟩,[27, 52, 7, 59, 29, 26],⟨areaIndex (4,7,9),false,(79001/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[27, 760, 17, 764, 50, 815, 49],⟨areaIndex (0,1,8),true,(216187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[28, 761, 18, 765, 49, 75, 48],⟨areaIndex (0,2,8),true,(46619/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[29, 762, 19, 766, 88, 7, 801],⟨areaIndex (0,7,8),true,(30843/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[30, 763, 20, 767, 42, 40],⟨areaIndex (2,5,8),true,(2147/12500)⟩⟩, .regular ⟨.polynomial 30,[7, 20],⟨areaIndex (1,3,5),true,(751107/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[24, 21],⟨areaIndex (2,3,5),true,(180737/250000)⟩⟩, .regular ⟨.polynomial 32,[32, 69, 796],⟨areaIndex (0,1,3),true,(533873/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 810, 795],⟨areaIndex (0,1,4),true,(402187/1000000)⟩⟩, .regular ⟨.polynomial 61,[70, 71, 14],⟨areaIndex (0,2,3),true,(542287/1000000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(542287/1000000)⟩, ⟨areaIndex (0,1,4),true,(402187/1000000)⟩, ⟨areaIndex (0,1,3),true,(533873/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(180737/250000)⟩, ⟨areaIndex (1,3,5),true,(751107/1000000)⟩, ⟨areaIndex (2,5,8),true,(2147/12500)⟩,
   ⟨areaIndex (0,7,8),true,(30843/200000)⟩, ⟨areaIndex (0,2,8),true,(46619/200000)⟩, ⟨areaIndex (0,1,8),true,(216187/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(79001/200000)⟩, ⟨areaIndex (3,7,9),true,(97579/1000000)⟩, ⟨areaIndex (2,5,7),false,(382789/1000000)⟩] ++ state61

theorem steps62_checked : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.polynomial 35,[7, 812, 67],⟨areaIndex (0,2,4),true,(106653/250000)⟩⟩, .regular ⟨.polynomial 36,[766, 809, 18],⟨areaIndex (0,2,7),false,(427589/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[816, 814, 29],⟨areaIndex (0,3,4),true,(303779/1000000)⟩⟩, .regular ⟨.polynomial 37,[815, 9, 774],⟨areaIndex (0,4,7),true,(68043/200000)⟩⟩,
   .regular ⟨.polynomial 37,[22, 816, 775],⟨areaIndex (0,7,8),false,(273851/1000000)⟩⟩, .regular ⟨.polynomial 63,[817, 66, 31],⟨areaIndex (0,4,9),true,(414891/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[805, 40, 70],⟨areaIndex (1,3,4),true,(429239/1000000)⟩⟩, .regular ⟨.polynomial 71,[41, 75, 77],⟨areaIndex (1,4,9),true,(432453/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[21, 76, 70],⟨areaIndex (1,5,9),true,(104547/200000)⟩⟩, .regular ⟨.polynomial 64,[24, 795, 73],⟨areaIndex (2,3,4),true,(24429/62500)⟩⟩,
   .regular ⟨.polynomial 76,[25, 38, 33],⟨areaIndex (2,3,8),true,(383057/1000000)⟩⟩, .regular ⟨.polynomial 40,[78, 16, 784],⟨areaIndex (2,4,5),true,(365277/1000000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(365277/1000000)⟩, ⟨areaIndex (2,3,8),true,(383057/1000000)⟩, ⟨areaIndex (2,3,4),true,(24429/62500)⟩,
   ⟨areaIndex (1,5,9),true,(104547/200000)⟩, ⟨areaIndex (1,4,9),true,(432453/1000000)⟩, ⟨areaIndex (1,3,4),true,(429239/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(414891/1000000)⟩, ⟨areaIndex (0,7,8),false,(273851/1000000)⟩, ⟨areaIndex (0,4,7),true,(68043/200000)⟩,
   ⟨areaIndex (0,3,4),true,(303779/1000000)⟩, ⟨areaIndex (0,2,7),false,(427589/1000000)⟩, ⟨areaIndex (0,2,4),true,(106653/250000)⟩] ++ state62

theorem steps63_checked : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 42,[81, 29, 74],⟨areaIndex (2,5,9),true,(52287/100000)⟩⟩, .regular ⟨.polynomial 43,[41, 30, 34],⟨areaIndex (2,8,9),true,(90189/250000)⟩⟩,
   .regular ⟨.polynomial 45,[787, 785, 39],⟨areaIndex (4,5,7),true,(36307/125000)⟩⟩, .regular ⟨.polynomial 77,[788, 41, 784],⟨areaIndex (4,5,9),true,(80541/250000)⟩⟩,
   .regular ⟨.polynomial 78,[842, 831, 840, 16, 59],⟨areaIndex (0,2,5),true,(27327/250000)⟩⟩, .regular ⟨.polynomial 46,[843, 21, 841, 97, 60],⟨areaIndex (1,2,5),true,(28761/250000)⟩⟩,
   .regular ⟨.polynomial 75,[844, 52, 19, 822, 50],⟨areaIndex (1,2,4),true,(134183/1000000)⟩⟩, .regular ⟨.polynomial 48,[1, 807, 821, 22, 56],⟨areaIndex (1,2,3),true,(114407/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 44, 819, 23, 782],⟨areaIndex (2,3,7),true,(55357/500000)⟩⟩, .regular ⟨.polynomial 1,[1, 66, 25, 809, 746],⟨areaIndex (1,3,9),true,(123431/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[19, 819, 834, 15, 63],⟨areaIndex (3,4,8),true,(7421/62500)⟩⟩, .regular ⟨.polynomial 72,[835, 15, 17, 820, 64],⟨areaIndex (4,8,9),true,(68627/500000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(68627/500000)⟩, ⟨areaIndex (3,4,8),true,(7421/62500)⟩, ⟨areaIndex (1,3,9),true,(123431/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(55357/500000)⟩, ⟨areaIndex (1,2,3),true,(114407/1000000)⟩, ⟨areaIndex (1,2,4),true,(134183/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(28761/250000)⟩, ⟨areaIndex (0,2,5),true,(27327/250000)⟩, ⟨areaIndex (4,5,9),true,(80541/250000)⟩,
   ⟨areaIndex (4,5,7),true,(36307/125000)⟩, ⟨areaIndex (2,8,9),true,(90189/250000)⟩, ⟨areaIndex (2,5,9),true,(52287/100000)⟩] ++ state63

theorem steps64_checked : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.polynomial 89,[54, 62, 75, 810, 9],⟨areaIndex (1,2,4),false,(224207/500000)⟩⟩, .regular ⟨.polynomial 2,[8, 70, 840, 12, 750],⟨areaIndex (0,5,9),true,(102593/500000)⟩⟩,
   .regular ⟨.polynomial 83,[14, 795, 13, 799, 62],⟨areaIndex (2,5,8),true,(172721/1000000)⟩⟩, .regular ⟨.polynomial 90,[46, 36, 835, 91, 23],⟨areaIndex (3,7,9),false,(189539/500000)⟩⟩,
   .regular ⟨.polynomial 79,[17, 797, 14, 805, 57],⟨areaIndex (3,8,9),true,(18751/100000)⟩⟩, .regular ⟨.polynomial 5,[32, 837, 74, 100, 817, 43, 66],⟨areaIndex (0,3,7),true,(230277/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[67, 25, 3, 838, 799, 101, 16],⟨areaIndex (0,5,7),false,(16757/40000)⟩⟩, .regular ⟨.polynomial 53,[30, 830, 817, 33, 27, 11, 71],⟨areaIndex (0,2,7),true,(42767/200000)⟩⟩,
   .regular ⟨.polynomial 7,[28, 10, 840, 25, 26, 831, 75],⟨areaIndex (4,7,9),true,(86223/500000)⟩⟩, .regular ⟨.polynomial 9,[44, 73, 21, 832, 819, 37, 18],⟨areaIndex (1,2,3),false,(86591/200000)⟩⟩,
   .regular ⟨.polynomial 9,[22, 833, 19, 14, 820, 38, 74],⟨areaIndex (2,5,7),true,(114259/500000)⟩⟩, .regular ⟨.polynomial 66,[80, 839, 22, 834, 823, 48, 760],⟨areaIndex (1,7,9),true,(116951/1000000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(116951/1000000)⟩, ⟨areaIndex (2,5,7),true,(114259/500000)⟩, ⟨areaIndex (1,2,3),false,(86591/200000)⟩,
   ⟨areaIndex (4,7,9),true,(86223/500000)⟩, ⟨areaIndex (0,2,7),true,(42767/200000)⟩, ⟨areaIndex (0,5,7),false,(16757/40000)⟩,
   ⟨areaIndex (0,3,7),true,(230277/1000000)⟩, ⟨areaIndex (3,8,9),true,(18751/100000)⟩, ⟨areaIndex (3,7,9),false,(189539/500000)⟩,
   ⟨areaIndex (2,5,8),true,(172721/1000000)⟩, ⟨areaIndex (0,5,9),true,(102593/500000)⟩, ⟨areaIndex (1,2,4),false,(224207/500000)⟩] ++ state64

theorem steps65_checked : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step :=
  [.regular ⟨.polynomial 80,[862, 13, 16, 848, 36, 833, 79],⟨areaIndex (2,4,8),true,(20641/200000)⟩⟩, .regular ⟨.polynomial 84,[30, 62, 71, 814, 836, 810, 53],⟨areaIndex (1,5,8),true,(93913/500000)⟩⟩,
   .regular ⟨.polynomial 85,[39, 807, 835, 12, 850, 29, 74],⟨areaIndex (0,1,8),true,(3434/15625)⟩⟩, .regular ⟨.polynomial 13,[29, 101, 825, 84, 18, 23, 76],⟨areaIndex (3,4,7),true,(48257/250000)⟩⟩,
   .regular ⟨.polynomial 87,[19, 809, 68, 85, 29, 102, 77],⟨areaIndex (3,7,8),true,(82023/500000)⟩⟩, .regular ⟨.polynomial 14,[45, 849, 856, 5, 865, 51, 84],⟨areaIndex (5,7,9),true,(159651/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[42, 811, 857, 28, 25, 13, 767],⟨areaIndex (0,8,9),true,(189173/1000000)⟩⟩, .regular ⟨.polynomial 16,[78, 13, 842],⟨areaIndex (0,1,3),true,(540051/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[5, 856, 841],⟨areaIndex (0,1,4),true,(25361/62500)⟩⟩, .regular ⟨.polynomial 68,[80, 853, 9],⟨areaIndex (0,1,9),true,(17069/40000)⟩⟩,
   .regular ⟨.polynomial 92,[14, 16, 25],⟨areaIndex (0,2,3),true,(277413/500000)⟩⟩, .regular ⟨.polynomial 93,[45, 65, 833],⟨areaIndex (0,2,4),false,(19861/25000)⟩⟩]

def state66 : List Endpoint :=
  [⟨areaIndex (0,2,4),false,(19861/25000)⟩, ⟨areaIndex (0,2,3),true,(277413/500000)⟩, ⟨areaIndex (0,1,9),true,(17069/40000)⟩,
   ⟨areaIndex (0,1,4),true,(25361/62500)⟩, ⟨areaIndex (0,1,3),true,(540051/1000000)⟩, ⟨areaIndex (0,8,9),true,(189173/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(159651/1000000)⟩, ⟨areaIndex (3,7,8),true,(82023/500000)⟩, ⟨areaIndex (3,4,7),true,(48257/250000)⟩,
   ⟨areaIndex (0,1,8),true,(3434/15625)⟩, ⟨areaIndex (1,5,8),true,(93913/500000)⟩, ⟨areaIndex (2,4,8),true,(20641/200000)⟩] ++ state65

theorem steps66_checked : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step :=
  [.regular ⟨.polynomial 81,[55, 860, 11],⟨areaIndex (0,2,4),true,(4293/10000)⟩⟩, .regular ⟨.polynomial 69,[863, 861, 26],⟨areaIndex (0,3,4),true,(9523/31250)⟩⟩,
   .regular ⟨.polynomial 94,[68, 858, 59],⟨areaIndex (0,4,9),false,(11904/15625)⟩⟩, .regular ⟨.polynomial 17,[863, 8, 27],⟨areaIndex (0,4,9),true,(419427/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[851, 86, 12],⟨areaIndex (1,3,4),true,(434503/1000000)⟩⟩, .regular ⟨.polynomial 88,[852, 65, 12],⟨areaIndex (1,3,8),true,(396847/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[851, 16, 827],⟨areaIndex (1,4,5),true,(186913/500000)⟩⟩, .regular ⟨.polynomial 57,[89, 19, 22],⟨areaIndex (1,4,9),true,(27367/62500)⟩⟩,
   .regular ⟨.polynomial 95,[69, 20, 14],⟨areaIndex (1,5,9),true,(26317/50000)⟩⟩, .regular ⟨.polynomial 19,[36, 843, 17],⟨areaIndex (2,3,4),true,(198371/500000)⟩⟩,
   .regular ⟨.polynomial 58,[37, 86, 17],⟨areaIndex (2,3,8),true,(193201/500000)⟩⟩, .regular ⟨.polynomial 20,[22, 32, 832],⟨areaIndex (2,4,5),true,(184463/500000)⟩⟩]

def state67 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(184463/500000)⟩, ⟨areaIndex (2,3,8),true,(193201/500000)⟩, ⟨areaIndex (2,3,4),true,(198371/500000)⟩,
   ⟨areaIndex (1,5,9),true,(26317/50000)⟩, ⟨areaIndex (1,4,9),true,(27367/62500)⟩, ⟨areaIndex (1,4,5),true,(186913/500000)⟩,
   ⟨areaIndex (1,3,8),true,(396847/1000000)⟩, ⟨areaIndex (1,3,4),true,(434503/1000000)⟩, ⟨areaIndex (0,4,9),true,(419427/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(11904/15625)⟩, ⟨areaIndex (0,3,4),true,(9523/31250)⟩, ⟨areaIndex (0,2,4),true,(4293/10000)⟩] ++ state66

theorem steps67_checked : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step :=
  [.regular ⟨.polynomial 59,[846, 77, 27],⟨areaIndex (2,4,9),true,(101563/250000)⟩⟩, .regular ⟨.polynomial 21,[26, 98, 19],⟨areaIndex (2,7,9),false,(146511/500000)⟩⟩,
   .regular ⟨.polynomial 21,[27, 79, 20],⟨areaIndex (2,5,9),true,(21159/40000)⟩⟩, .regular ⟨.polynomial 22,[840, 34, 832],⟨areaIndex (3,5,9),true,(37351/100000)⟩⟩,
   .regular ⟨.polynomial 60,[837, 40, 833],⟨areaIndex (4,5,9),true,(161627/500000)⟩⟩, .regular ⟨.polynomial 23,[15],⟨areaIndex (0,1,3),false,(21727/31250)⟩⟩,
   .regular ⟨.polynomial 23,[22],⟨areaIndex (0,3,4),false,(459949/1000000)⟩⟩, .regular ⟨.polynomial 24,[14],⟨areaIndex (0,1,4),false,(565497/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[23],⟨areaIndex (1,3,4),false,(37139/62500)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(148437/250000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,5,9),false,(338373/500000)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (4,5,9),false,(18841/40000)⟩⟩]

def state68 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(18841/40000)⟩, ⟨areaIndex (2,5,9),false,(338373/500000)⟩, ⟨areaIndex (2,4,5),false,(148437/250000)⟩,
   ⟨areaIndex (1,3,4),false,(37139/62500)⟩, ⟨areaIndex (0,1,4),false,(565497/1000000)⟩, ⟨areaIndex (0,3,4),false,(459949/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(21727/31250)⟩, ⟨areaIndex (4,5,9),true,(161627/500000)⟩, ⟨areaIndex (3,5,9),true,(37351/100000)⟩,
   ⟨areaIndex (2,5,9),true,(21159/40000)⟩, ⟨areaIndex (2,7,9),false,(146511/500000)⟩, ⟨areaIndex (2,4,9),true,(101563/250000)⟩] ++ state67

theorem steps68_checked : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step :=
  [.support 74 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [27, 90] ⟨areaIndex (0,1,7),true,(111687/500000)⟩, .support 70 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [69, 5] ⟨areaIndex (1,4,7),true,(152149/1000000)⟩,
   .support 96 ⟨areaIndex (2,3,9), areaIndex (3,7,9), areaIndex (2,7,9), (1023/1000)⟩ [12, 46] ⟨areaIndex (2,3,9),false,(18621/40000)⟩, .regular ⟨.polynomial 28,[78],⟨areaIndex (3,4,5),false,(69263/250000)⟩⟩,
   .regular ⟨.polynomial 29,[16],⟨areaIndex (2,3,4),false,(315537/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[11, 876, 47, 4, 11],⟨areaIndex (0,1,7),false,(371987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[12, 877, 48, 5, 33, 9],⟨areaIndex (1,4,7),false,(263651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[13, 878, 49, 6, 903, 841],⟨areaIndex (1,5,7),false,(129139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[14, 879, 50, 7, 33, 60],⟨areaIndex (2,3,7),true,(112107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[13, 878, 893, 42, 13],⟨areaIndex (0,1,8),false,(379497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[14, 879, 894, 43, 32, 29],⟨areaIndex (3,4,8),true,(121573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[15, 880, 895, 44, 31, 27],⟨areaIndex (4,8,9),true,(35247/250000)⟩⟩]

def state69 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(35247/250000)⟩, ⟨areaIndex (3,4,8),true,(121573/1000000)⟩, ⟨areaIndex (0,1,8),false,(379497/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(112107/1000000)⟩, ⟨areaIndex (1,5,7),false,(129139/250000)⟩, ⟨areaIndex (1,4,7),false,(263651/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(371987/1000000)⟩, ⟨areaIndex (2,3,4),false,(315537/500000)⟩, ⟨areaIndex (3,4,5),false,(69263/250000)⟩,
   ⟨areaIndex (2,3,9),false,(18621/40000)⟩, ⟨areaIndex (1,4,7),true,(152149/1000000)⟩, ⟨areaIndex (0,1,7),true,(111687/500000)⟩] ++ state68

theorem steps69_checked : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[850, 48, 892, 11, 893, 46, 853],⟨areaIndex (5,7,8),true,(10557/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,9, true⟩,[850, 102, 893, 53, 851, 887],⟨areaIndex (1,7,9),false,(363019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[851, 103, 894, 54, 901, 89, 22],⟨areaIndex (3,5,7),true,(18599/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[852, 104, 895, 55, 901, 28, 58],⟨areaIndex (3,7,8),true,(164811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[21, 5, 900, 902, 22, 19],⟨areaIndex (1,3,8),false,(106851/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[20, 49, 15, 888, 23, 39],⟨areaIndex (0,3,7),false,(180369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[21, 50, 16, 889, 892, 878, 29],⟨areaIndex (2,7,9),true,(71013/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[22, 51, 17, 890, 22],⟨areaIndex (3,4,7),false,(13963/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[23, 52, 18, 891, 854, 873],⟨areaIndex (3,5,7),false,(283133/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[855, 870, 55, 39, 855],⟨areaIndex (1,5,8),false,(249437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[5, 6, 106, 893, 918, 909, 903],⟨areaIndex (0,5,7),true,(141671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[18, 55, 881, 14, 77, 99, 40],⟨areaIndex (1,5,7),true,(1019/4000)⟩⟩]

def state70 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(1019/4000)⟩, ⟨areaIndex (0,5,7),true,(141671/1000000)⟩, ⟨areaIndex (1,5,8),false,(249437/500000)⟩,
   ⟨areaIndex (3,5,7),false,(283133/500000)⟩, ⟨areaIndex (3,4,7),false,(13963/40000)⟩, ⟨areaIndex (2,7,9),true,(71013/500000)⟩,
   ⟨areaIndex (0,3,7),false,(180369/500000)⟩, ⟨areaIndex (1,3,8),false,(106851/200000)⟩, ⟨areaIndex (3,7,8),true,(164811/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(18599/50000)⟩, ⟨areaIndex (1,7,9),false,(363019/1000000)⟩, ⟨areaIndex (5,7,8),true,(10557/100000)⟩] ++ state69

theorem steps70_checked : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[25, 54, 5, 61, 26, 24],⟨areaIndex (4,5,7),false,(427701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[26, 55, 6, 62, 26],⟨areaIndex (5,7,9),false,(153101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[1, 13, 869, 871, 22, 6],⟨areaIndex (3,4,8),false,(61813/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[2, 14, 870, 872, 2],⟨areaIndex (4,5,8),false,(229131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[28, 869, 16, 873, 55, 924, 54],⟨areaIndex (0,1,8),true,(110323/500000)⟩⟩]

def state71 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(110323/500000)⟩, ⟨areaIndex (4,5,8),false,(229131/1000000)⟩, ⟨areaIndex (3,4,8),false,(61813/250000)⟩,
   ⟨areaIndex (5,7,9),false,(153101/500000)⟩, ⟨areaIndex (4,5,7),false,(427701/1000000)⟩] ++ state70

theorem steps71_checked : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(540051/1000000)⟩, ⟨areaIndex (0,1,3),false,(21727/31250)⟩, ⟨areaIndex (0,1,4),true,(25361/62500)⟩,
   ⟨areaIndex (0,1,4),false,(565497/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),false,(371987/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(110323/500000)⟩, ⟨areaIndex (0,1,8),false,(379497/1000000)⟩, ⟨areaIndex (0,2,4),true,(4293/10000)⟩,
   ⟨areaIndex (0,2,4),false,(19861/25000)⟩, ⟨areaIndex (0,2,7),true,(42767/200000)⟩, ⟨areaIndex (0,2,7),false,(427589/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(9523/31250)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(230277/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(180369/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(68043/200000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(419427/1000000)⟩, ⟨areaIndex (0,4,9),false,(11904/15625)⟩,
   ⟨areaIndex (0,5,7),true,(141671/1000000)⟩, ⟨areaIndex (0,5,7),false,(16757/40000)⟩, ⟨areaIndex (0,5,9),true,(102593/500000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(114407/1000000)⟩, ⟨areaIndex (1,2,3),false,(86591/200000)⟩,
   ⟨areaIndex (1,2,4),true,(134183/1000000)⟩, ⟨areaIndex (1,2,4),false,(224207/500000)⟩, ⟨areaIndex (1,2,5),true,(28761/250000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(434503/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(37139/62500)⟩, ⟨areaIndex (1,3,5),true,(751107/1000000)⟩, ⟨areaIndex (1,3,5),false,(988720681/1000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(396847/1000000)⟩, ⟨areaIndex (1,3,9),true,(123431/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(263651/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(1019/4000)⟩,
   ⟨areaIndex (1,5,7),false,(129139/250000)⟩, ⟨areaIndex (1,5,8),true,(93913/500000)⟩, ⟨areaIndex (1,5,8),false,(249437/500000)⟩,
   ⟨areaIndex (1,5,9),true,(26317/50000)⟩, ⟨areaIndex (1,5,9),false,(94672886791/100000000000)⟩, ⟨areaIndex (1,7,9),true,(116951/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(363019/1000000)⟩, ⟨areaIndex (2,3,4),true,(198371/500000)⟩, ⟨areaIndex (2,3,4),false,(315537/500000)⟩,
   ⟨areaIndex (2,3,5),true,(180737/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(112107/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(18621/40000)⟩, ⟨areaIndex (2,4,5),true,(184463/500000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(114259/500000)⟩, ⟨areaIndex (2,5,9),true,(21159/40000)⟩,
   ⟨areaIndex (2,5,9),false,(338373/500000)⟩, ⟨areaIndex (2,7,9),true,(71013/500000)⟩, ⟨areaIndex (3,4,7),true,(48257/250000)⟩,
   ⟨areaIndex (3,4,7),false,(13963/40000)⟩, ⟨areaIndex (3,4,8),true,(121573/1000000)⟩, ⟨areaIndex (3,4,8),false,(61813/250000)⟩,
   ⟨areaIndex (3,5,7),true,(18599/50000)⟩, ⟨areaIndex (3,5,7),false,(283133/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(37351/100000)⟩, ⟨areaIndex (3,5,9),false,(196167/250000)⟩, ⟨areaIndex (4,5,7),true,(36307/125000)⟩,
   ⟨areaIndex (4,5,7),false,(427701/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(229131/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(161627/500000)⟩, ⟨areaIndex (4,7,9),true,(86223/500000)⟩, ⟨areaIndex (5,7,9),true,(159651/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(153101/500000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hb55 := replayFast_sound hs hx hr hb54 steps54_checked
  have hb56 := replayFast_sound hs hx hr hb55 steps55_checked
  have hb57 := replayFast_sound hs hx hr hb56 steps56_checked
  have hb58 := replayFast_sound hs hx hr hb57 steps57_checked
  have hb59 := replayFast_sound hs hx hr hb58 steps58_checked
  have hb60 := replayFast_sound hs hx hr hb59 steps59_checked
  have hb61 := replayFast_sound hs hx hr hb60 steps60_checked
  have hb62 := replayFast_sound hs hx hr hb61 steps61_checked
  have hb63 := replayFast_sound hs hx hr hb62 steps62_checked
  have hb64 := replayFast_sound hs hx hr hb63 steps63_checked
  have hb65 := replayFast_sound hs hx hr hb64 steps64_checked
  have hb66 := replayFast_sound hs hx hr hb65 steps65_checked
  have hb67 := replayFast_sound hs hx hr hb66 steps66_checked
  have hb68 := replayFast_sound hs hx hr hb67 steps67_checked
  have hb69 := replayFast_sound hs hx hr hb68 steps68_checked
  have hb70 := replayFast_sound hs hx hr hb69 steps69_checked
  have hb71 := replayFast_sound hs hx hr hb70 steps70_checked
  have hb72 := replayFast_sound hs hx hr hb71 steps71_checked
  have hsub : exported.all (state71.contains) = true := by decide +kernel
  intro e he
  exact hb72 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppppmStage2
