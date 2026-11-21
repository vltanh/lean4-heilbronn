module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((24489/200000),(99067/500000)), ((26493/250000),(198051/500000)), ((790833/1000000),(865481/1000000)), ((131523/200000),(113039/125000)), ((790833/1000000),(865481/1000000)), ((924311/1000000),(1)), ((118951/1000000),(234561/500000)), ((35051/100000),(755107/1000000)), ((273979/500000),(772489/1000000)), ((279471/1000000),(570161/1000000)), ((679461/2000000),(271277/500000)), ((625387/1000000),(218623/250000)), ((235733/250000),(1)), ((42599/200000),(114923/250000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) false, Bracket.fact (6,7,9) true,
   Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (0,6,7) false,
   Bracket.fact (1,6,7) false, Bracket.fact (1,7,9) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (5,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) false,
   Bracket.fact (2,6,7) false, Bracket.fact (5,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(195141539297/500000000000)⟩, ⟨areaIndex (2,6,9),false,(466802246213/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(143176650859/250000000000)⟩,
   ⟨areaIndex (2,4,9),false,(209167/1000000)⟩, ⟨areaIndex (2,4,8),false,(1051501/2000000)⟩, ⟨areaIndex (2,4,6),false,(74653/100000)⟩,
   ⟨areaIndex (2,4,5),false,(865481/1000000)⟩, ⟨areaIndex (2,3,9),false,(144600702939/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(209167/1000000)⟩,
   ⟨areaIndex (1,2,5),false,(759509/1000000)⟩, ⟨areaIndex (1,2,4),false,(759509/1000000)⟩, ⟨areaIndex (0,6,9),false,(12437819739/20000000000)⟩,
   ⟨areaIndex (0,5,9),false,(175511/200000)⟩, ⟨areaIndex (0,4,9),false,(16118901437/20000000000)⟩, ⟨areaIndex (0,4,5),false,(151901435791/200000000000)⟩,
   ⟨areaIndex (0,3,5),false,(175511/200000)⟩, ⟨areaIndex (0,2,5),false,(151901435791/200000000000)⟩, ⟨areaIndex (0,2,3),false,(404658820809/500000000000)⟩,
   ⟨areaIndex (0,1,5),false,(34760129061/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(106823349141/250000000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,6),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(790833/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(134519/1000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(738996555771/1000000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(364854205341/1000000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,9),true,(279/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(493408950597/2000000000000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(264865815857/500000000000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(18706723689/100000000000)⟩, ⟨areaIndex (0,2,8),true,(101299483659/250000000000)⟩, ⟨areaIndex (0,2,5),true,(574284735441/1000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(790833/1000000)⟩, ⟨areaIndex (0,1,9),true,(6252653667/50000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (195141539297/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,6,9) false false
      [((-1),[6, 13]), ((1),[2, 13]), ((1),[7, 12]), ((-1),[2, 7])] (466802246213/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (143176650859/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (209167/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (1051501/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,6) true false
      [((1),[4, 7]), ((-1),[2, 7]), ((-1),[6]), ((1),[2])] (74653/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (865481/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (144600702939/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (209167/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (759509/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (759509/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,6,9) false false
      [((-1),[6, 13]), ((1),[0, 6]), ((1),[7, 12]), ((-1),[0, 12])] (12437819739/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (175511/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (16118901437/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (151901435791/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (175511/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (151901435791/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (404658820809/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (34760129061/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (106823349141/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (790833/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (134519/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (738996555771/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (364854205341/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (493408950597/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (264865815857/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (18706723689/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (101299483659/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (574284735441/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (790833/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (6252653667/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,2,5,6,9⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,4,5,6,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,2,3,6,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,0,2,6,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,2,4,6⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,2,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,4,6,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 5 6 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 6 0 5 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 8 0 6 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 5 8 0 2 4 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 5 9 2 4 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 9 2 4 5 6

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,6,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,5,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,5,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((1),[(0,6,9),(2,6,9)]), ((1023/1000),[(0,6,9)]), ((1023/1000),[(0,2,6)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 6) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def terms24 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(5,6,7)]), ((-1),[(6,7,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 5 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (2,5,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨5,0,6,7,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 2 5 0 6 7 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 8 0 2 4 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 7 9 0 2 5 6

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,1,2,5)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,2,5,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,7,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (0,5,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (0,8,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,2,5) 6

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,5) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨9,0,6,7,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 0 9 2 5 6 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,6,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,7,8,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def terms45 : SignedPoly := [((1),[(2,6,9),(2,8,9)]), ((1023/1000),[(2,6,9)]), ((-1023/1000),[(2,6,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 6) (c := 5) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation46 : Relation := .affine (2,3,5,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,4,5,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,8,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,0,2,4,6⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (2,4,5,6)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (4,5,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[53, 45, 51, 48, 12],⟨areaIndex (0,2,6),true,(101203/500000)⟩⟩, .regular ⟨.polynomial 1,[55, 39, 52, 40, 18],⟨areaIndex (2,4,9),true,(7623/62500)⟩⟩,
   .regular ⟨.polynomial 2,[39, 34, 0, 36, 4],⟨areaIndex (2,4,6),true,(101267/250000)⟩⟩, .regular ⟨.polynomial 2,[40, 35, 1, 37, 8],⟨areaIndex (2,5,9),true,(310751/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[41, 35, 40, 37, 8],⟨areaIndex (2,5,7),true,(156341/1000000)⟩⟩, .regular ⟨.polynomial 4,[2, 31, 3, 32, 13],⟨areaIndex (4,6,9),true,(234331/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[54, 2, 52, 40, 22],⟨areaIndex (5,6,9),true,(123029/1000000)⟩⟩, .regular ⟨.polynomial 6,[57, 32, 54, 35, 22],⟨areaIndex (4,5,8),true,(24923/250000)⟩⟩,
   .regular ⟨.polynomial 7,[49, 42, 48, 45, 17],⟨areaIndex (4,5,6),true,(187323/1000000)⟩⟩, .regular ⟨.polynomial 8,[60, 30, 55, 38, 11],⟨areaIndex (0,8,9),true,(184233/500000)⟩⟩,
   .regular ⟨.polynomial 9,[59, 30, 54, 4, 21],⟨areaIndex (4,7,9),true,(5713/50000)⟩⟩, .regular ⟨.polynomial 10,[34, 9, 31, 48, 4, 47, 16],⟨areaIndex (5,7,9),true,(129039/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(129039/1000000)⟩, ⟨areaIndex (4,7,9),true,(5713/50000)⟩, ⟨areaIndex (0,8,9),true,(184233/500000)⟩,
   ⟨areaIndex (4,5,6),true,(187323/1000000)⟩, ⟨areaIndex (4,5,8),true,(24923/250000)⟩, ⟨areaIndex (5,6,9),true,(123029/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(234331/1000000)⟩, ⟨areaIndex (2,5,7),true,(156341/1000000)⟩, ⟨areaIndex (2,5,9),true,(310751/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(101267/250000)⟩, ⟨areaIndex (2,4,9),true,(7623/62500)⟩, ⟨areaIndex (0,2,6),true,(101203/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[59, 44, 33, 11, 2, 46, 24],⟨areaIndex (2,6,8),true,(138933/1000000)⟩⟩, .regular ⟨.polynomial 12,[33, 65, 57, 0, 58, 44, 13],⟨areaIndex (0,6,7),true,(98071/500000)⟩⟩,
   .regular ⟨.polynomial 13,[68, 35, 12, 61, 65, 6, 27],⟨areaIndex (2,5,8),true,(15173/100000)⟩⟩, .regular ⟨.polynomial 14,[51, 36, 46, 39, 50, 3, 17],⟨areaIndex (4,7,8),true,(147351/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[53, 36, 7, 46, 50, 5, 21],⟨areaIndex (5,7,9),true,(136089/1000000)⟩⟩, .regular ⟨.polynomial 16,[29, 61, 0],⟨areaIndex (0,5,7),false,(324233/500000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 62, 38],⟨areaIndex (0,6,9),true,(191071/500000)⟩⟩, .regular ⟨.polynomial 18,[25, 55, 14],⟨areaIndex (4,5,7),false,(30807/50000)⟩⟩,
   .regular ⟨.polynomial 19,[56, 51, 4],⟨areaIndex (2,4,8),true,(333351/1000000)⟩⟩, .regular ⟨.polynomial 20,[16, 51, 4],⟨areaIndex (2,5,9),true,(38543/100000)⟩⟩,
   .support 21 ⟨areaIndex (0,6,9), areaIndex (2,6,9), areaIndex (0,2,6), (1023/1000)⟩ [3, 23] ⟨areaIndex (0,2,6),true,(207767/1000000)⟩, .regular ⟨.polynomial 22,[73],⟨areaIndex (0,2,5),true,(347/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(347/500)⟩, ⟨areaIndex (0,2,6),true,(207767/1000000)⟩, ⟨areaIndex (2,5,9),true,(38543/100000)⟩,
   ⟨areaIndex (2,4,8),true,(333351/1000000)⟩, ⟨areaIndex (4,5,7),false,(30807/50000)⟩, ⟨areaIndex (0,6,9),true,(191071/500000)⟩,
   ⟨areaIndex (0,5,7),false,(324233/500000)⟩, ⟨areaIndex (5,7,9),true,(136089/1000000)⟩, ⟨areaIndex (4,7,8),true,(147351/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(15173/100000)⟩, ⟨areaIndex (0,6,7),true,(98071/500000)⟩, ⟨areaIndex (2,6,8),true,(138933/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,5,9, true⟩,[41, 59, 73, 2, 71, 3],⟨areaIndex (5,6,9),true,(132173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[38, 0, 7, 74, 83, 69, 68],⟨areaIndex (1,2,6),true,(105691/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[38, 47, 71, 13, 74, 49, 48],⟨areaIndex (5,7,8),true,(23197/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,0,2, true⟩,[37, 62, 68, 1, 85, 44],⟨areaIndex (0,2,6),false,(562121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,0,5, true⟩,[38, 63, 69, 2, 85, 5],⟨areaIndex (0,5,6),true,(48183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,2,4, true⟩,[39, 64, 70, 3, 40, 36],⟨areaIndex (2,4,6),false,(746529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[35, 15, 62, 67, 68, 16],⟨areaIndex (2,5,7),true,(166729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[36, 16, 63, 68, 66, 23, 54],⟨areaIndex (5,6,7),true,(27421/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[13, 5, 17, 25, 70, 1],⟨areaIndex (2,5,8),true,(87923/500000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 54],⟨areaIndex (0,5,9),true,(354767/500000)⟩⟩, .regular ⟨.polynomial 25,[3, 65, 18],⟨areaIndex (2,5,9),true,(197909/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(197909/500000)⟩, ⟨areaIndex (0,5,9),true,(354767/500000)⟩, ⟨areaIndex (2,5,8),true,(87923/500000)⟩,
   ⟨areaIndex (5,6,7),true,(27421/250000)⟩, ⟨areaIndex (2,5,7),true,(166729/1000000)⟩, ⟨areaIndex (2,4,6),false,(746529/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(48183/500000)⟩, ⟨areaIndex (0,2,6),false,(562121/1000000)⟩, ⟨areaIndex (5,7,8),true,(23197/200000)⟩,
   ⟨areaIndex (1,2,6),true,(105691/500000)⟩, ⟨areaIndex (5,6,9),true,(132173/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 0,[12, 17, 87, 6, 48],⟨areaIndex (0,2,6),true,(5043/15625)⟩⟩, .regular ⟨.polynomial 26,[76, 1, 75, 74, 12],⟨areaIndex (2,4,9),true,(139793/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[75, 69, 74, 4, 42],⟨areaIndex (2,5,7),true,(34199/200000)⟩⟩, .regular ⟨.polynomial 27,[15, 11, 86, 0, 21],⟨areaIndex (2,5,8),true,(189183/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 23, 5, 7, 22],⟨areaIndex (5,6,9),true,(35059/250000)⟩⟩, .regular ⟨.polynomial 10,[8, 3, 61, 78, 0, 77, 10],⟨areaIndex (5,7,9),true,(8533/62500)⟩⟩,
   .regular ⟨.polynomial 29,[62, 18, 86, 76, 23, 3, 44],⟨areaIndex (0,6,7),true,(48379/200000)⟩⟩, .regular ⟨.polynomial 14,[79, 64, 74, 67, 22, 1, 45],⟨areaIndex (4,7,8),true,(40989/250000)⟩⟩,
   .regular ⟨.polynomial 30,[98, 16, 94, 75, 20, 0, 50],⟨areaIndex (0,7,8),true,(12481/40000)⟩⟩, .regular ⟨.polynomial 31,[21, 65, 79, 89, 15, 75, 16],⟨areaIndex (5,7,9),true,(36537/250000)⟩⟩,
   .regular ⟨.polynomial 32,[103, 64, 22],⟨areaIndex (1,2,5),true,(219699/500000)⟩⟩, .regular ⟨.polynomial 33,[23, 59, 11],⟨areaIndex (0,2,9),true,(212263/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(212263/1000000)⟩, ⟨areaIndex (1,2,5),true,(219699/500000)⟩, ⟨areaIndex (5,7,9),true,(36537/250000)⟩,
   ⟨areaIndex (0,7,8),true,(12481/40000)⟩, ⟨areaIndex (4,7,8),true,(40989/250000)⟩, ⟨areaIndex (0,6,7),true,(48379/200000)⟩,
   ⟨areaIndex (5,7,9),true,(8533/62500)⟩, ⟨areaIndex (5,6,9),true,(35059/250000)⟩, ⟨areaIndex (2,5,8),true,(189183/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(34199/200000)⟩, ⟨areaIndex (2,4,9),true,(139793/1000000)⟩, ⟨areaIndex (0,2,6),true,(5043/15625)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 16,[60, 92, 2],⟨areaIndex (0,5,7),false,(638407/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 93, 69],⟨areaIndex (0,6,9),true,(85579/200000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 94, 69],⟨areaIndex (0,8,9),true,(19921/40000)⟩⟩, .regular ⟨.polynomial 19,[87, 82, 7],⟨areaIndex (2,4,8),true,(87489/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[68, 86, 22, 15, 1, 81, 73],⟨areaIndex (6,8,9),true,(83097/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,5,9, true⟩,[4, 20, 10, 23, 18, 7],⟨areaIndex (5,6,9),true,(35991/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, false⟩,[66, 0, 4, 24, 30, 6],⟨areaIndex (0,2,6),true,(180851/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[67, 1, 5, 25, 112, 8, 97],⟨areaIndex (1,2,6),true,(261903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[67, 76, 100, 13, 5, 3],⟨areaIndex (7,8,9),true,(99329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,0,9, true⟩,[66, 91, 97, 1, 112, 9, 69],⟨areaIndex (0,6,9),false,(621343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[62, 14, 89, 94, 95, 18],⟨areaIndex (2,5,7),true,(34671/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[59, 2, 89, 90, 35, 106, 24],⟨areaIndex (0,5,7),true,(47083/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(47083/100000)⟩, ⟨areaIndex (2,5,7),true,(34671/200000)⟩, ⟨areaIndex (0,6,9),false,(621343/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(99329/1000000)⟩, ⟨areaIndex (1,2,6),true,(261903/1000000)⟩, ⟨areaIndex (0,2,6),true,(180851/500000)⟩,
   ⟨areaIndex (5,6,9),true,(35991/250000)⟩, ⟨areaIndex (6,8,9),true,(83097/500000)⟩, ⟨areaIndex (2,4,8),true,(87489/250000)⟩,
   ⟨areaIndex (0,8,9),true,(19921/40000)⟩, ⟨areaIndex (0,6,9),true,(85579/200000)⟩, ⟨areaIndex (0,5,7),false,(638407/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[0, 104, 14],⟨areaIndex (0,5,9),true,(354989/500000)⟩⟩, .regular ⟨.polynomial 36,[16, 105, 4],⟨areaIndex (0,8,9),true,(252177/500000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 102, 96],⟨areaIndex (1,2,5),true,(447903/1000000)⟩⟩, .regular ⟨.polynomial 38,[69, 99, 4],⟨areaIndex (4,5,7),false,(299563/500000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 94, 18],⟨areaIndex (2,5,9),true,(412503/1000000)⟩⟩, .regular ⟨.polynomial 39,[119, 6, 41, 101, 71],⟨areaIndex (0,2,7),true,(14561/62500)⟩⟩,
   .regular ⟨.polynomial 27,[42, 38, 113, 7, 17],⟨areaIndex (2,5,8),true,(7723/40000)⟩⟩, .regular ⟨.polynomial 28,[37, 21, 6, 34, 18],⟨areaIndex (5,6,9),true,(144041/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[105, 93, 1, 96, 43],⟨areaIndex (4,5,8),true,(20177/200000)⟩⟩, .regular ⟨.polynomial 41,[113, 16, 7, 89, 11],⟨areaIndex (7,8,9),true,(25091/250000)⟩⟩,
   .regular ⟨.polynomial 42,[104, 114, 37, 22, 11, 20, 82],⟨areaIndex (2,6,7),true,(120913/1000000)⟩⟩, .regular ⟨.polynomial 29,[91, 47, 115, 105, 21, 12, 73],⟨areaIndex (0,6,7),true,(257319/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(257319/1000000)⟩, ⟨areaIndex (2,6,7),true,(120913/1000000)⟩, ⟨areaIndex (7,8,9),true,(25091/250000)⟩,
   ⟨areaIndex (4,5,8),true,(20177/200000)⟩, ⟨areaIndex (5,6,9),true,(144041/1000000)⟩, ⟨areaIndex (2,5,8),true,(7723/40000)⟩,
   ⟨areaIndex (0,2,7),true,(14561/62500)⟩, ⟨areaIndex (2,5,9),true,(412503/1000000)⟩, ⟨areaIndex (4,5,7),false,(299563/500000)⟩,
   ⟨areaIndex (1,2,5),true,(447903/1000000)⟩, ⟨areaIndex (0,8,9),true,(252177/500000)⟩, ⟨areaIndex (0,5,9),true,(354989/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[108, 93, 103, 96, 20, 26, 74],⟨areaIndex (4,7,8),true,(173793/1000000)⟩⟩, .regular ⟨.polynomial 30,[127, 45, 123, 104, 49, 0, 79],⟨areaIndex (0,7,8),true,(319913/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[50, 86, 9],⟨areaIndex (0,2,9),true,(57237/250000)⟩⟩, .regular ⟨.polynomial 17,[3, 119, 95],⟨areaIndex (0,6,9),true,(443319/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 120, 6],⟨areaIndex (0,8,9),true,(513277/1000000)⟩⟩, .regular ⟨.polynomial 19,[113, 108, 4],⟨areaIndex (2,4,8),true,(359793/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 108, 98],⟨areaIndex (2,6,9),true,(306913/1000000)⟩⟩, .regular ⟨.polynomial 44,[110, 109, 9],⟨areaIndex (2,8,9),true,(71591/250000)⟩⟩,
   .support 45 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [1, 80] ⟨areaIndex (2,6,8),true,(189823/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[97, 115, 51, 26, 4, 1, 102],⟨areaIndex (6,8,9),true,(33799/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, false⟩,[94, 14, 6, 52, 58, 7],⟨areaIndex (0,2,6),true,(93933/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[95, 15, 7, 53, 140, 20, 125],⟨areaIndex (1,2,6),true,(8509/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(8509/31250)⟩, ⟨areaIndex (0,2,6),true,(93933/250000)⟩, ⟨areaIndex (6,8,9),true,(33799/200000)⟩,
   ⟨areaIndex (2,6,8),true,(189823/1000000)⟩, ⟨areaIndex (2,8,9),true,(71591/250000)⟩, ⟨areaIndex (2,6,9),true,(306913/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(359793/1000000)⟩, ⟨areaIndex (0,8,9),true,(513277/1000000)⟩, ⟨areaIndex (0,6,9),true,(443319/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(57237/250000)⟩, ⟨areaIndex (0,7,8),true,(319913/1000000)⟩, ⟨areaIndex (4,7,8),true,(173793/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[26, 104, 128, 12, 131, 106, 105],⟨areaIndex (5,7,8),true,(23201/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[27, 105, 129, 13, 8, 3],⟨areaIndex (7,8,9),true,(102119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,0,9, true⟩,[95, 120, 126, 2, 141, 11, 98],⟨areaIndex (0,6,9),false,(6193/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[91, 14, 118, 123, 124, 20],⟨areaIndex (2,5,7),true,(174043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[88, 2, 118, 119, 64, 135, 27],⟨areaIndex (0,5,7),true,(474133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[25, 4, 16, 20, 143, 65, 23],⟨areaIndex (0,2,8),true,(474723/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[1, 134, 44],⟨areaIndex (0,5,9),true,(713281/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 135, 5],⟨areaIndex (0,8,9),true,(64379/125000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 132, 126],⟨areaIndex (1,2,5),true,(28643/62500)⟩⟩, .regular ⟨.polynomial 38,[99, 129, 5],⟨areaIndex (4,5,7),false,(299219/500000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 124, 48],⟨areaIndex (2,5,9),true,(413191/1000000)⟩⟩, .regular ⟨.polynomial 39,[149, 7, 71, 131, 101],⟨areaIndex (0,2,7),true,(46721/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(46721/200000)⟩, ⟨areaIndex (2,5,9),true,(413191/1000000)⟩, ⟨areaIndex (4,5,7),false,(299219/500000)⟩,
   ⟨areaIndex (1,2,5),true,(28643/62500)⟩, ⟨areaIndex (0,8,9),true,(64379/125000)⟩, ⟨areaIndex (0,5,9),true,(713281/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(474723/1000000)⟩, ⟨areaIndex (0,5,7),true,(474133/1000000)⟩, ⟨areaIndex (2,5,7),true,(174043/1000000)⟩,
   ⟨areaIndex (0,6,9),false,(6193/10000)⟩, ⟨areaIndex (7,8,9),true,(102119/1000000)⟩, ⟨areaIndex (5,7,8),true,(23201/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[72, 11, 143, 8, 47],⟨areaIndex (2,5,8),true,(193363/1000000)⟩⟩, .regular ⟨.polynomial 28,[67, 51, 6, 64, 48],⟨areaIndex (5,6,9),true,(4519/31250)⟩⟩,
   .regular ⟨.polynomial 40,[135, 123, 1, 126, 73],⟨areaIndex (4,5,8),true,(20183/200000)⟩⟩, .regular ⟨.polynomial 41,[143, 17, 7, 119, 12],⟨areaIndex (7,8,9),true,(321/3125)⟩⟩,
   .regular ⟨.polynomial 42,[134, 144, 67, 25, 12, 24, 112],⟨areaIndex (2,6,7),true,(126393/1000000)⟩⟩, .regular ⟨.polynomial 12,[121, 11, 145, 20, 25, 132, 101],⟨areaIndex (0,6,7),true,(263991/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[138, 123, 133, 126, 24, 56, 104],⟨areaIndex (4,7,8),true,(176303/1000000)⟩⟩, .regular ⟨.polynomial 30,[157, 18, 153, 134, 79, 0, 109],⟨areaIndex (0,7,8),true,(40243/125000)⟩⟩,
   .regular ⟨.polynomial 33,[80, 116, 9],⟨areaIndex (0,2,9),true,(57409/250000)⟩⟩, .regular ⟨.polynomial 17,[3, 149, 125],⟨areaIndex (0,6,9),true,(449991/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 150, 6],⟨areaIndex (0,8,9),true,(16177/31250)⟩⟩, .regular ⟨.polynomial 19,[143, 138, 4],⟨areaIndex (2,4,8),true,(362303/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(362303/1000000)⟩, ⟨areaIndex (0,8,9),true,(16177/31250)⟩, ⟨areaIndex (0,6,9),true,(449991/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(57409/250000)⟩, ⟨areaIndex (0,7,8),true,(40243/125000)⟩, ⟨areaIndex (4,7,8),true,(176303/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(263991/1000000)⟩, ⟨areaIndex (2,6,7),true,(126393/1000000)⟩, ⟨areaIndex (7,8,9),true,(321/3125)⟩,
   ⟨areaIndex (4,5,8),true,(20183/200000)⟩, ⟨areaIndex (5,6,9),true,(4519/31250)⟩, ⟨areaIndex (2,5,8),true,(193363/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 43,[7, 138, 128],⟨areaIndex (2,6,9),true,(312393/1000000)⟩⟩, .regular ⟨.polynomial 44,[140, 139, 9],⟨areaIndex (2,8,9),true,(3609/12500)⟩⟩,
   .support 45 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [1, 110] ⟨areaIndex (2,6,8),true,(48303/250000)⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[127, 145, 81, 28, 4, 1, 132],⟨areaIndex (6,8,9),true,(21229/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, false⟩,[124, 14, 6, 82, 88, 7],⟨areaIndex (0,2,6),true,(95271/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[125, 15, 7, 83, 170, 20, 155],⟨areaIndex (1,2,6),true,(280311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[27, 134, 158, 12, 161, 136, 135],⟨areaIndex (5,7,8),true,(116081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[28, 135, 159, 13, 8, 3],⟨areaIndex (7,8,9),true,(2581/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,0,9, true⟩,[125, 150, 156, 2, 171, 11, 128],⟨areaIndex (0,6,9),false,(38701/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[121, 14, 148, 153, 154, 20],⟨areaIndex (2,5,7),true,(87047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[118, 2, 148, 149, 94, 165, 27],⟨areaIndex (0,5,7),true,(95241/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[25, 4, 16, 20, 173, 95, 23],⟨areaIndex (0,2,8),true,(477327/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(477327/1000000)⟩, ⟨areaIndex (0,5,7),true,(95241/200000)⟩, ⟨areaIndex (2,5,7),true,(87047/500000)⟩,
   ⟨areaIndex (0,6,9),false,(38701/62500)⟩, ⟨areaIndex (7,8,9),true,(2581/25000)⟩, ⟨areaIndex (5,7,8),true,(116081/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(280311/1000000)⟩, ⟨areaIndex (0,2,6),true,(95271/250000)⟩, ⟨areaIndex (6,8,9),true,(21229/125000)⟩,
   ⟨areaIndex (2,6,8),true,(48303/250000)⟩, ⟨areaIndex (2,8,9),true,(3609/12500)⟩, ⟨areaIndex (2,6,9),true,(312393/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 35,[1, 164, 74],⟨areaIndex (0,5,9),true,(715353/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 165, 5],⟨areaIndex (0,8,9),true,(64773/125000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 162, 156],⟨areaIndex (1,2,5),true,(466311/1000000)⟩⟩, .regular ⟨.polynomial 38,[129, 159, 5],⟨areaIndex (4,5,7),false,(598387/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 154, 78],⟨areaIndex (2,5,9),true,(206621/500000)⟩⟩, .regular ⟨.polynomial 39,[179, 7, 101, 161, 131],⟨areaIndex (0,2,7),true,(233651/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[102, 11, 173, 8, 77],⟨areaIndex (2,5,8),true,(38693/200000)⟩⟩, .regular ⟨.polynomial 28,[97, 81, 6, 94, 78],⟨areaIndex (5,6,9),true,(36241/250000)⟩⟩,
   .regular ⟨.polynomial 40,[165, 153, 1, 156, 103],⟨areaIndex (4,5,8),true,(4037/40000)⟩⟩, .regular ⟨.polynomial 41,[173, 17, 7, 149, 12],⟨areaIndex (7,8,9),true,(103333/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[164, 174, 97, 25, 12, 24, 142],⟨areaIndex (2,6,7),true,(127829/1000000)⟩⟩, .regular ⟨.polynomial 12,[151, 11, 175, 20, 25, 162, 131],⟨areaIndex (0,6,7),true,(267009/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(267009/1000000)⟩, ⟨areaIndex (2,6,7),true,(127829/1000000)⟩, ⟨areaIndex (7,8,9),true,(103333/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(4037/40000)⟩, ⟨areaIndex (5,6,9),true,(36241/250000)⟩, ⟨areaIndex (2,5,8),true,(38693/200000)⟩,
   ⟨areaIndex (0,2,7),true,(233651/1000000)⟩, ⟨areaIndex (2,5,9),true,(206621/500000)⟩, ⟨areaIndex (4,5,7),false,(598387/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(466311/1000000)⟩, ⟨areaIndex (0,8,9),true,(64773/125000)⟩, ⟨areaIndex (0,5,9),true,(715353/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 14,[168, 153, 163, 156, 24, 86, 134],⟨areaIndex (4,7,8),true,(11059/62500)⟩⟩, .regular ⟨.polynomial 30,[187, 18, 183, 164, 109, 0, 139],⟨areaIndex (0,7,8),true,(322527/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[110, 146, 9],⟨areaIndex (0,2,9),true,(229687/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 179, 155],⟨areaIndex (0,6,9),true,(453009/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 180, 6],⟨areaIndex (0,8,9),true,(25943/50000)⟩⟩, .regular ⟨.polynomial 19,[173, 168, 4],⟨areaIndex (2,4,8),true,(5671/15625)⟩⟩,
   .regular ⟨.polynomial 43,[7, 168, 158],⟨areaIndex (2,6,9),true,(313829/1000000)⟩⟩, .regular ⟨.polynomial 44,[170, 169, 9],⟨areaIndex (2,8,9),true,(289333/1000000)⟩⟩,
   .support 45 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [1, 140] ⟨areaIndex (2,6,8),true,(1941/10000)⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[157, 175, 111, 28, 4, 1, 162],⟨areaIndex (6,8,9),true,(21257/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, false⟩,[154, 14, 6, 112, 118, 7],⟨areaIndex (0,2,6),true,(383477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[155, 15, 7, 113, 200, 20, 185],⟨areaIndex (1,2,6),true,(285709/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(285709/1000000)⟩, ⟨areaIndex (0,2,6),true,(383477/1000000)⟩, ⟨areaIndex (6,8,9),true,(21257/125000)⟩,
   ⟨areaIndex (2,6,8),true,(1941/10000)⟩, ⟨areaIndex (2,8,9),true,(289333/1000000)⟩, ⟨areaIndex (2,6,9),true,(313829/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(5671/15625)⟩, ⟨areaIndex (0,8,9),true,(25943/50000)⟩, ⟨areaIndex (0,6,9),true,(453009/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(229687/1000000)⟩, ⟨areaIndex (0,7,8),true,(322527/1000000)⟩, ⟨areaIndex (4,7,8),true,(11059/62500)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[27, 164, 188, 12, 191, 166, 165],⟨areaIndex (5,7,8),true,(29021/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[28, 165, 189, 13, 8, 3],⟨areaIndex (7,8,9),true,(25867/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,0,9, true⟩,[155, 180, 186, 2, 201, 11, 158],⟨areaIndex (0,6,9),false,(61921/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[151, 14, 178, 183, 184, 20],⟨areaIndex (2,5,7),true,(5441/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[148, 2, 178, 179, 124, 195, 27],⟨areaIndex (0,5,7),true,(2981/6250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[25, 4, 16, 20, 203, 125, 23],⟨areaIndex (0,2,8),true,(477867/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[1, 194, 104],⟨areaIndex (0,5,9),true,(179027/250000)⟩⟩, .regular ⟨.polynomial 36,[17, 195, 5],⟨areaIndex (0,8,9),true,(103799/200000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 192, 186],⟨areaIndex (1,2,5),true,(471709/1000000)⟩⟩, .regular ⟨.polynomial 38,[159, 189, 5],⟨areaIndex (4,5,7),false,(598369/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 184, 108],⟨areaIndex (2,5,9),true,(20663/50000)⟩⟩, .regular ⟨.polynomial 39,[209, 7, 131, 191, 161],⟨areaIndex (0,2,7),true,(58417/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(58417/250000)⟩, ⟨areaIndex (2,5,9),true,(20663/50000)⟩, ⟨areaIndex (4,5,7),false,(598369/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(471709/1000000)⟩, ⟨areaIndex (0,8,9),true,(103799/200000)⟩, ⟨areaIndex (0,5,9),true,(179027/250000)⟩,
   ⟨areaIndex (0,2,8),true,(477867/1000000)⟩, ⟨areaIndex (0,5,7),true,(2981/6250)⟩, ⟨areaIndex (2,5,7),true,(5441/31250)⟩,
   ⟨areaIndex (0,6,9),false,(61921/100000)⟩, ⟨areaIndex (7,8,9),true,(25867/250000)⟩, ⟨areaIndex (5,7,8),true,(29021/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[195, 1, 194, 193, 131],⟨areaIndex (2,4,9),true,(7119/50000)⟩⟩, .regular ⟨.polynomial 27,[133, 12, 204, 9, 108],⟨areaIndex (2,5,8),true,(48369/250000)⟩⟩,
   .regular ⟨.polynomial 28,[128, 112, 7, 125, 109],⟨areaIndex (5,6,9),true,(72547/500000)⟩⟩, .regular ⟨.polynomial 40,[196, 184, 1, 187, 134],⟨areaIndex (4,5,8),true,(50463/500000)⟩⟩,
   .regular ⟨.polynomial 41,[204, 18, 8, 180, 13],⟨areaIndex (7,8,9),true,(103489/1000000)⟩⟩, .regular ⟨.polynomial 42,[195, 205, 128, 26, 13, 25, 173],⟨areaIndex (2,6,7),true,(128443/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[182, 12, 206, 21, 26, 193, 162],⟨areaIndex (0,6,7),true,(67017/250000)⟩⟩, .regular ⟨.polynomial 14,[199, 184, 194, 187, 25, 117, 165],⟨areaIndex (4,7,8),true,(177107/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[218, 19, 214, 195, 140, 0, 170],⟨areaIndex (0,7,8),true,(322661/1000000)⟩⟩, .regular ⟨.polynomial 33,[141, 177, 10],⟨areaIndex (0,2,9),true,(45941/200000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 210, 186],⟨areaIndex (0,6,9),true,(113517/250000)⟩⟩, .regular ⟨.polynomial 34,[2, 211, 6],⟨areaIndex (0,8,9),true,(10383/20000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(10383/20000)⟩, ⟨areaIndex (0,6,9),true,(113517/250000)⟩, ⟨areaIndex (0,2,9),true,(45941/200000)⟩,
   ⟨areaIndex (0,7,8),true,(322661/1000000)⟩, ⟨areaIndex (4,7,8),true,(177107/1000000)⟩, ⟨areaIndex (0,6,7),true,(67017/250000)⟩,
   ⟨areaIndex (2,6,7),true,(128443/1000000)⟩, ⟨areaIndex (7,8,9),true,(103489/1000000)⟩, ⟨areaIndex (4,5,8),true,(50463/500000)⟩,
   ⟨areaIndex (5,6,9),true,(72547/500000)⟩, ⟨areaIndex (2,5,8),true,(48369/250000)⟩, ⟨areaIndex (2,4,9),true,(7119/50000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 19,[204, 199, 4],⟨areaIndex (2,4,8),true,(363107/1000000)⟩⟩, .regular ⟨.polynomial 43,[7, 199, 189],⟨areaIndex (2,6,9),true,(314443/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[201, 200, 9],⟨areaIndex (2,8,9),true,(289489/1000000)⟩⟩, .support 45 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [1, 171] ⟨areaIndex (2,6,8),true,(2431/12500)⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[188, 206, 142, 29, 4, 1, 193],⟨areaIndex (6,8,9),true,(170111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, false⟩,[185, 14, 6, 143, 149, 7],⟨areaIndex (0,2,6),true,(96079/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[186, 15, 7, 144, 231, 21, 216],⟨areaIndex (1,2,6),true,(288953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[28, 195, 219, 12, 222, 197, 196],⟨areaIndex (5,7,8),true,(23217/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[29, 196, 220, 13, 8, 3],⟨areaIndex (7,8,9),true,(103521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,0,9, true⟩,[186, 211, 217, 2, 232, 11, 189],⟨areaIndex (0,6,9),false,(619207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[182, 14, 209, 214, 215, 20],⟨areaIndex (2,5,7),true,(87057/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[179, 2, 209, 210, 155, 226, 28],⟨areaIndex (0,5,7),true,(477201/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(477201/1000000)⟩, ⟨areaIndex (2,5,7),true,(87057/500000)⟩, ⟨areaIndex (0,6,9),false,(619207/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(103521/1000000)⟩, ⟨areaIndex (5,7,8),true,(23217/200000)⟩, ⟨areaIndex (1,2,6),true,(288953/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(96079/250000)⟩, ⟨areaIndex (6,8,9),true,(170111/1000000)⟩, ⟨areaIndex (2,6,8),true,(2431/12500)⟩,
   ⟨areaIndex (2,8,9),true,(289489/1000000)⟩, ⟨areaIndex (2,6,9),true,(314443/1000000)⟩, ⟨areaIndex (2,4,8),true,(363107/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[26, 4, 16, 20, 234, 156, 24],⟨areaIndex (0,2,8),true,(478009/1000000)⟩⟩, .regular ⟨.polynomial 35,[1, 225, 135],⟨areaIndex (0,5,9),true,(716349/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 226, 5],⟨areaIndex (0,8,9),true,(259591/500000)⟩⟩, .regular ⟨.polynomial 37,[8, 223, 217],⟨areaIndex (1,2,5),true,(474953/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[190, 220, 5],⟨areaIndex (4,5,7),false,(598367/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 215, 139],⟨areaIndex (2,5,9),true,(206631/500000)⟩⟩,
   .regular ⟨.polynomial 39,[240, 7, 162, 222, 192],⟨areaIndex (0,2,7),true,(23367/100000)⟩⟩, .regular ⟨.polynomial 27,[163, 11, 234, 8, 138],⟨areaIndex (2,5,8),true,(193477/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[158, 142, 6, 155, 139],⟨areaIndex (5,6,9),true,(29027/200000)⟩⟩, .regular ⟨.polynomial 40,[226, 214, 1, 217, 164],⟨areaIndex (4,5,8),true,(100927/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[234, 17, 7, 210, 12],⟨areaIndex (7,8,9),true,(51763/500000)⟩⟩, .regular ⟨.polynomial 42,[225, 235, 158, 25, 12, 24, 203],⟨areaIndex (2,6,7),true,(8041/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(8041/62500)⟩, ⟨areaIndex (7,8,9),true,(51763/500000)⟩, ⟨areaIndex (4,5,8),true,(100927/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(29027/200000)⟩, ⟨areaIndex (2,5,8),true,(193477/1000000)⟩, ⟨areaIndex (0,2,7),true,(23367/100000)⟩,
   ⟨areaIndex (2,5,9),true,(206631/500000)⟩, ⟨areaIndex (4,5,7),false,(598367/1000000)⟩, ⟨areaIndex (1,2,5),true,(474953/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(259591/500000)⟩, ⟨areaIndex (0,5,9),true,(716349/1000000)⟩, ⟨areaIndex (0,2,8),true,(478009/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 12,[212, 11, 236, 20, 25, 223, 192],⟨areaIndex (0,6,7),true,(53689/200000)⟩⟩, .regular ⟨.polynomial 14,[229, 214, 224, 217, 24, 147, 195],⟨areaIndex (4,7,8),true,(177149/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[248, 18, 244, 225, 170, 0, 200],⟨areaIndex (0,7,8),true,(64539/200000)⟩⟩, .regular ⟨.polynomial 33,[171, 207, 9],⟨areaIndex (0,2,9),true,(229707/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 240, 216],⟨areaIndex (0,6,9),true,(90889/200000)⟩⟩, .regular ⟨.polynomial 34,[2, 241, 6],⟨areaIndex (0,8,9),true,(519221/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[173, 205, 12],⟨areaIndex (3,5,9),false,(638339/1000000)⟩⟩, .regular ⟨.polynomial 47,[205, 202, 13],⟨areaIndex (4,5,9),false,(330693/500000)⟩⟩,
   .regular ⟨.polynomial 19,[236, 231, 6],⟨areaIndex (2,4,8),true,(363149/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 231, 221],⟨areaIndex (2,6,9),true,(9833/31250)⟩⟩,
   .regular ⟨.polynomial 44,[233, 232, 11],⟨areaIndex (2,8,9),true,(144763/500000)⟩⟩, .support 45 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [1, 203] ⟨areaIndex (2,6,8),true,(48653/250000)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(48653/250000)⟩, ⟨areaIndex (2,8,9),true,(144763/500000)⟩, ⟨areaIndex (2,6,9),true,(9833/31250)⟩,
   ⟨areaIndex (2,4,8),true,(363149/1000000)⟩, ⟨areaIndex (4,5,9),false,(330693/500000)⟩, ⟨areaIndex (3,5,9),false,(638339/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(519221/1000000)⟩, ⟨areaIndex (0,6,9),true,(90889/200000)⟩, ⟨areaIndex (0,2,9),true,(229707/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(64539/200000)⟩, ⟨areaIndex (4,7,8),true,(177149/1000000)⟩, ⟨areaIndex (0,6,7),true,(53689/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[220, 238, 174, 30, 6, 1, 225],⟨areaIndex (6,8,9),true,(42531/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, false⟩,[217, 16, 8, 175, 181, 9],⟨areaIndex (0,2,6),true,(192307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[218, 17, 9, 176, 263, 22, 248],⟨areaIndex (1,2,6),true,(58159/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[29, 227, 251, 14, 9, 2],⟨areaIndex (7,8,9),true,(51767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[208, 0, 238, 239, 184, 255, 26],⟨areaIndex (0,5,7),true,(477273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[24, 33, 15, 19, 263, 185, 22],⟨areaIndex (0,2,8),true,(478043/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[1, 254, 164],⟨areaIndex (0,5,9),true,(716421/1000000)⟩⟩, .regular ⟨.polynomial 36,[16, 255, 3],⟨areaIndex (0,8,9),true,(519229/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 252, 246],⟨areaIndex (1,2,5),true,(95359/200000)⟩⟩, .regular ⟨.polynomial 28,[183, 167, 2, 180, 164],⟨areaIndex (5,6,9),true,(36287/250000)⟩⟩,
   .regular ⟨.polynomial 41,[258, 9, 2, 234, 36],⟨areaIndex (7,8,9),true,(20707/200000)⟩⟩, .regular ⟨.polynomial 42,[249, 259, 182, 19, 36, 18, 227],⟨areaIndex (2,6,7),true,(32183/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(32183/250000)⟩, ⟨areaIndex (7,8,9),true,(20707/200000)⟩, ⟨areaIndex (5,6,9),true,(36287/250000)⟩,
   ⟨areaIndex (1,2,5),true,(95359/200000)⟩, ⟨areaIndex (0,8,9),true,(519229/1000000)⟩, ⟨areaIndex (0,5,9),true,(716421/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(478043/1000000)⟩, ⟨areaIndex (0,5,7),true,(477273/1000000)⟩, ⟨areaIndex (7,8,9),true,(51767/500000)⟩,
   ⟨areaIndex (1,2,6),true,(58159/200000)⟩, ⟨areaIndex (0,2,6),true,(192307/500000)⟩, ⟨areaIndex (6,8,9),true,(42531/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 12,[236, 6, 260, 12, 19, 247, 216],⟨areaIndex (0,6,7),true,(10743/40000)⟩⟩, .regular ⟨.polynomial 14,[253, 238, 248, 241, 16, 171, 219],⟨areaIndex (4,7,8),true,(4429/25000)⟩⟩,
   .regular ⟨.polynomial 30,[272, 42, 268, 249, 194, 0, 224],⟨areaIndex (0,7,8),true,(20169/62500)⟩⟩, .regular ⟨.polynomial 17,[2, 263, 239],⟨areaIndex (0,6,9),true,(18183/40000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 264, 5],⟨areaIndex (0,8,9),true,(519239/1000000)⟩⟩, .regular ⟨.polynomial 19,[257, 252, 3],⟨areaIndex (2,4,8),true,(9079/25000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 252, 242],⟨areaIndex (2,6,9),true,(78683/250000)⟩⟩, .regular ⟨.polynomial 44,[254, 253, 8],⟨areaIndex (2,8,9),true,(57907/200000)⟩⟩,
   .support 45 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [1, 224] ⟨areaIndex (2,6,8),true,(194659/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[241, 259, 195, 19, 4, 1, 246],⟨areaIndex (6,8,9),true,(10633/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, false⟩,[238, 12, 6, 196, 202, 30],⟨areaIndex (0,2,6),true,(384717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[239, 13, 7, 197, 284, 14, 269],⟨areaIndex (1,2,6),true,(145903/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(145903/500000)⟩, ⟨areaIndex (0,2,6),true,(384717/1000000)⟩, ⟨areaIndex (6,8,9),true,(10633/62500)⟩,
   ⟨areaIndex (2,6,8),true,(194659/1000000)⟩, ⟨areaIndex (2,8,9),true,(57907/200000)⟩, ⟨areaIndex (2,6,9),true,(78683/250000)⟩,
   ⟨areaIndex (2,4,8),true,(9079/25000)⟩, ⟨areaIndex (0,8,9),true,(519239/1000000)⟩, ⟨areaIndex (0,6,9),true,(18183/40000)⟩,
   ⟨areaIndex (0,7,8),true,(20169/62500)⟩, ⟨areaIndex (4,7,8),true,(4429/25000)⟩, ⟨areaIndex (0,6,7),true,(10743/40000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[50, 248, 272, 11, 7, 2],⟨areaIndex (7,8,9),true,(103537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[229, 0, 259, 260, 205, 276, 18],⟨areaIndex (0,5,7),true,(238647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[45, 54, 12, 40, 284, 206, 43],⟨areaIndex (0,2,8),true,(119513/250000)⟩⟩, .regular ⟨.polynomial 35,[1, 275, 185],⟨areaIndex (0,5,9),true,(358221/500000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 272, 266],⟨areaIndex (1,2,5),true,(238903/500000)⟩⟩, .regular ⟨.polynomial 48,[264, 263, 4],⟨areaIndex (2,8,9),true,(289537/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[204, 188, 2, 201, 185],⟨areaIndex (5,6,9),true,(145151/1000000)⟩⟩, .regular ⟨.polynomial 42,[269, 279, 202, 39, 56, 15, 247],⟨areaIndex (2,6,7),true,(128757/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[256, 5, 280, 11, 16, 267, 236],⟨areaIndex (0,6,7),true,(268619/1000000)⟩⟩, .regular ⟨.polynomial 14,[273, 258, 268, 261, 15, 191, 239],⟨areaIndex (4,7,8),true,(88581/500000)⟩⟩,
   .regular ⟨.polynomial 30,[292, 62, 288, 269, 214, 0, 244],⟨areaIndex (0,7,8),true,(161353/500000)⟩⟩, .regular ⟨.polynomial 17,[2, 283, 259],⟨areaIndex (0,6,9),true,(454619/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(454619/1000000)⟩, ⟨areaIndex (0,7,8),true,(161353/500000)⟩, ⟨areaIndex (4,7,8),true,(88581/500000)⟩,
   ⟨areaIndex (0,6,7),true,(268619/1000000)⟩, ⟨areaIndex (2,6,7),true,(128757/1000000)⟩, ⟨areaIndex (5,6,9),true,(145151/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(289537/1000000)⟩, ⟨areaIndex (1,2,5),true,(238903/500000)⟩, ⟨areaIndex (0,5,9),true,(358221/500000)⟩,
   ⟨areaIndex (0,2,8),true,(119513/250000)⟩, ⟨areaIndex (0,5,7),true,(238647/500000)⟩, ⟨areaIndex (7,8,9),true,(103537/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 34,[1, 284, 11],⟨areaIndex (0,8,9),true,(519243/1000000)⟩⟩, .regular ⟨.polynomial 19,[277, 272, 3],⟨areaIndex (2,4,8),true,(181581/500000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 272, 262],⟨areaIndex (2,6,9),true,(314757/1000000)⟩⟩, .support 45 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [0, 243] ⟨areaIndex (2,6,8),true,(97337/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[260, 278, 214, 17, 3, 10, 265],⟨areaIndex (6,8,9),true,(170129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[257, 10, 5, 215, 302, 12, 287],⟨areaIndex (1,2,6),true,(292349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, true⟩,[258, 11, 6, 216, 260, 46],⟨areaIndex (4,5,6),false,(355269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[69, 267, 291, 10, 6, 2],⟨areaIndex (7,8,9),true,(51769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[248, 0, 278, 279, 224, 295, 16],⟨areaIndex (0,5,7),true,(4773/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[249, 1, 279, 280, 253, 92],⟨areaIndex (2,4,7),false,(227067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[65, 74, 12, 60, 304, 226, 63],⟨areaIndex (0,2,8),true,(478053/1000000)⟩⟩, .regular ⟨.polynomial 35,[2, 295, 205],⟨areaIndex (0,5,9),true,(22389/31250)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(22389/31250)⟩, ⟨areaIndex (0,2,8),true,(478053/1000000)⟩, ⟨areaIndex (2,4,7),false,(227067/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(4773/10000)⟩, ⟨areaIndex (7,8,9),true,(51769/500000)⟩, ⟨areaIndex (4,5,6),false,(355269/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(292349/1000000)⟩, ⟨areaIndex (6,8,9),true,(170129/1000000)⟩, ⟨areaIndex (2,6,8),true,(97337/500000)⟩,
   ⟨areaIndex (2,6,9),true,(314757/1000000)⟩, ⟨areaIndex (2,4,8),true,(181581/500000)⟩, ⟨areaIndex (0,8,9),true,(519243/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 37,[6, 292, 286],⟨areaIndex (1,2,5),true,(478349/1000000)⟩⟩, .regular ⟨.polynomial 49,[269, 6, 303, 287, 290],⟨areaIndex (0,5,6),false,(4056/15625)⟩⟩,
   .regular ⟨.polynomial 28,[224, 208, 2, 221, 205],⟨areaIndex (5,6,9),true,(2268/15625)⟩⟩, .regular ⟨.polynomial 42,[289, 299, 222, 59, 76, 15, 267],⟨areaIndex (2,6,7),true,(64383/500000)⟩⟩,
   .regular ⟨.polynomial 12,[276, 5, 300, 12, 16, 287, 256],⟨areaIndex (0,6,7),true,(268633/1000000)⟩⟩, .regular ⟨.polynomial 14,[293, 278, 288, 281, 15, 211, 259],⟨areaIndex (4,7,8),true,(177163/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[312, 82, 308, 289, 234, 0, 264],⟨areaIndex (0,7,8),true,(322707/1000000)⟩⟩, .regular ⟨.polynomial 17,[2, 303, 279],⟨areaIndex (0,6,9),true,(454633/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 304, 12],⟨areaIndex (0,8,9),true,(103849/200000)⟩⟩, .regular ⟨.polynomial 50,[298, 295, 14],⟨areaIndex (2,4,6),true,(132141/250000)⟩⟩,
   .regular ⟨.polynomial 19,[298, 293, 4],⟨areaIndex (2,4,8),true,(363163/1000000)⟩⟩, .regular ⟨.polynomial 43,[7, 293, 283],⟨areaIndex (2,6,9),true,(157383/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(157383/500000)⟩, ⟨areaIndex (2,4,8),true,(363163/1000000)⟩, ⟨areaIndex (2,4,6),true,(132141/250000)⟩,
   ⟨areaIndex (0,8,9),true,(103849/200000)⟩, ⟨areaIndex (0,6,9),true,(454633/1000000)⟩, ⟨areaIndex (0,7,8),true,(322707/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(177163/1000000)⟩, ⟨areaIndex (0,6,7),true,(268633/1000000)⟩, ⟨areaIndex (2,6,7),true,(64383/500000)⟩,
   ⟨areaIndex (5,6,9),true,(2268/15625)⟩, ⟨areaIndex (0,5,6),false,(4056/15625)⟩, ⟨areaIndex (1,2,5),true,(478349/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 51,[74, 6, 88],⟨areaIndex (4,5,7),true,(15767/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, false⟩,[277, 10, 5, 235, 241, 69],⟨areaIndex (0,2,6),true,(384763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[278, 11, 6, 236, 323, 13, 308],⟨areaIndex (1,2,6),true,(73159/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,3,5, true⟩,[279, 12, 7, 237, 282, 68],⟨areaIndex (3,5,6),false,(198327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, true⟩,[280, 13, 8, 238, 282, 68],⟨areaIndex (4,5,6),false,(355257/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,6),false,(355257/1000000)⟩, ⟨areaIndex (3,5,6),false,(198327/500000)⟩, ⟨areaIndex (1,2,6),true,(73159/250000)⟩,
   ⟨areaIndex (0,2,6),true,(384763/1000000)⟩, ⟨areaIndex (4,5,7),true,(15767/40000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,6),true,(384763/1000000)⟩, ⟨areaIndex (0,2,7),true,(23367/100000)⟩, ⟨areaIndex (0,2,9),true,(229707/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,5,6),false,(4056/15625)⟩, ⟨areaIndex (0,6,9),true,(454633/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(103849/200000)⟩, ⟨areaIndex (1,2,5),true,(478349/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(73159/250000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(132141/250000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(227067/1000000)⟩, ⟨areaIndex (2,4,8),true,(363163/1000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(206631/500000)⟩, ⟨areaIndex (2,6,9),true,(157383/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,6),false,(198327/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),false,(355257/1000000)⟩, ⟨areaIndex (4,5,7),true,(15767/40000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhpmpStage0
