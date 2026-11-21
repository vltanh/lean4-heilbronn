module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhpmmStage0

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
   Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) false, Bracket.fact (6,7,9) false,
   Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (0,6,7) false,
   Bracket.fact (1,6,7) false, Bracket.fact (1,7,9) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (5,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) false,
   Bracket.fact (2,6,7) false, Bracket.fact (5,6,7) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(146304955773/250000000000)⟩, ⟨areaIndex (4,5,9),false,(172829870749/250000000000)⟩, ⟨areaIndex (4,5,6),false,(56212125469/100000000000)⟩,
   ⟨areaIndex (2,8,9),false,(195141539297/500000000000)⟩, ⟨areaIndex (2,5,9),false,(143176650859/250000000000)⟩, ⟨areaIndex (2,4,9),false,(209167/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(1051501/2000000)⟩, ⟨areaIndex (2,4,6),false,(74653/100000)⟩, ⟨areaIndex (2,4,5),false,(865481/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(115540846487/125000000000)⟩, ⟨areaIndex (2,3,4),false,(209167/1000000)⟩, ⟨areaIndex (1,5,9),false,(58921405039/62500000000)⟩,
   ⟨areaIndex (1,4,9),false,(149631206261/200000000000)⟩, ⟨areaIndex (1,4,5),false,(865481/1000000)⟩, ⟨areaIndex (1,3,9),false,(154514188719/250000000000)⟩,
   ⟨areaIndex (1,3,5),false,(30933117227/31250000000)⟩, ⟨areaIndex (1,2,9),false,(87285052807/250000000000)⟩, ⟨areaIndex (1,2,5),false,(759509/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(759509/1000000)⟩, ⟨areaIndex (1,2,3),false,(85854137851/125000000000)⟩, ⟨areaIndex (0,8,9),false,(28851376129/40000000000)⟩,
   ⟨areaIndex (0,5,9),false,(175511/200000)⟩, ⟨areaIndex (0,4,9),false,(16118901437/20000000000)⟩, ⟨areaIndex (0,4,5),false,(151901435791/200000000000)⟩,
   ⟨areaIndex (0,3,5),false,(175511/200000)⟩, ⟨areaIndex (0,2,9),false,(212253739699/500000000000)⟩, ⟨areaIndex (0,2,5),false,(151901435791/200000000000)⟩,
   ⟨areaIndex (0,2,4),false,(865481/1000000)⟩, ⟨areaIndex (0,2,3),false,(404658820809/500000000000)⟩, ⟨areaIndex (0,1,9),false,(75434411729/250000000000)⟩,
   ⟨areaIndex (0,1,5),false,(34760129061/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,9),true,(279/1000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(106823349141/250000000000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩,
   ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(790833/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(134519/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(738996555771/1000000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(51167011313/62500000000)⟩, ⟨areaIndex (1,3,4),true,(22429117219/125000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(364854205341/1000000000000)⟩, ⟨areaIndex (1,2,4),true,(394731/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(493408950597/2000000000000)⟩,
   ⟨areaIndex (0,5,7),true,(198957248283/500000000000)⟩, ⟨areaIndex (0,4,9),true,(264865815857/500000000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),true,(726177/1000000)⟩, ⟨areaIndex (0,2,9),true,(18706723689/100000000000)⟩,
   ⟨areaIndex (0,2,8),true,(101299483659/250000000000)⟩, ⟨areaIndex (0,2,5),true,(574284735441/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(790833/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(54567509661/100000000000)⟩, ⟨areaIndex (0,1,9),true,(6252653667/50000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(37965961029/200000000000)⟩,
   ⟨areaIndex (0,1,3),true,(4478950881/25000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,6,9) true false
      [((1),[6, 13]), ((-1),[5, 6]), ((-1),[7, 12]), ((1),[5, 12])] (146304955773/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (172829870749/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,6) true false
      [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6])] (56212125469/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (195141539297/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (115540846487/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (58921405039/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (149631206261/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (865481/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (154514188719/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (30933117227/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (87285052807/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (85854137851/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (28851376129/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (212253739699/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (865481/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (75434411729/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (106823349141/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (134519/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (738996555771/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (51167011313/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (22429117219/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (394731/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (493408950597/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (198957248283/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (264865815857/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (726177/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (54567509661/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (37965961029/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (4478950881/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,4,6⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,3,5,6,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,4,5,6,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 2 1 3 4 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 4 1 3 5 6

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 6 1 2 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 3 5 6 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 5 0 4 6 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 0 1 3 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 5 0 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 8 0 2 4 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 9 0 1 4 6

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 9 0 4 6 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 9 2 4 7 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 6 7 0 1 5 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 6 7 0 2 4 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 0 2 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 8 2 3 4 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 9 0 2 4 6

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 9 0 3 4 5

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 7 9 0 4 5 6

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 9 1 4 5 6

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,4,5,6)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,5,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,3,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,4,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,5,6,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,4,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (3,5,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,5,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (4,5,6,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (5,6,7,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def terms41 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (0,3,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (0,4,5) 6

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,4,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,4,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (1,5,7) 6

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (2,4,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (2,5,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (6,8,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨0,1,2,4,6⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨0,2,4,5,6⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,0,4,6,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 0 4 1 5 6 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 0 4 1 5 6 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 0 6 1 4 5 9

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 1 3 6 7 8 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 2 7 0 3 4 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 3 7 0 1 2 5

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 6 7 0 2 5 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,1,2,5)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,2,4,6)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,4,7,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,2,4,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (4,6,7,9)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (6,7,8,9)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .fan (1,5,9) 6

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .fan (3,6,9) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (4,6,9) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨4,0,2,6,8⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨5,0,2,6,9⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨6,0,1,5,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 0 4 1 2 5 6

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 0 4 5 6 7 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 0 4 6 7 8 9

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 1 7 2 3 4 5

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 3 7 0 1 2 4

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (1,4,5,6)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (0,5,9) 6

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .fan (1,2,5) 6

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (2,8,9) 7

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨9,2,5,6,7⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 0 6 1 3 4 5

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 5 9 0 1 3 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (1,2,5,6)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (2,5,7,9)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (2,7,8,9)

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .affine (3,6,7,9)

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨0,1,2,3,6⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .affine (0,5,6,7)

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (0,5,6,9)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .fan (1,4,5) 6

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨0,1,3,6,9⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .affine (0,4,5,7)

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .affine (0,4,5,9)

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .affine (1,5,6,9)

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨7,3,5,6,9⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨7,4,5,6,9⟩

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .plucker ⟨4,1,3,5,7⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .affine (0,2,5,9)

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .fan (0,8,9) 7

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .plucker ⟨0,2,5,8,9⟩

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .six 0 6 1 4 5 7

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .affine (0,1,4,6)

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .affine (0,3,7,9)

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .affine (0,7,8,9)

def clause111 : Clause := [(relation111.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[80, 57, 77, 59, 28],⟨areaIndex (2,4,9),true,(7623/62500)⟩⟩, .regular ⟨.polynomial 1,[81, 52, 79, 56, 7],⟨areaIndex (0,2,7),true,(42313/200000)⟩⟩,
   .regular ⟨.polynomial 2,[61, 52, 59, 57, 7],⟨areaIndex (2,3,7),true,(101159/1000000)⟩⟩, .regular ⟨.polynomial 3,[59, 54, 58, 55, 9],⟨areaIndex (2,5,7),true,(156341/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 49, 61, 52, 14],⟨areaIndex (3,5,9),true,(87479/250000)⟩⟩, .regular ⟨.polynomial 5,[85, 53, 80, 64, 13],⟨areaIndex (0,3,4),true,(48211/250000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 51, 5, 52, 16],⟨areaIndex (4,8,9),true,(89139/500000)⟩⟩, .regular ⟨.polynomial 7,[92, 48, 82, 68, 20],⟨areaIndex (0,5,6),true,(104553/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[83, 51, 79, 56, 32],⟨areaIndex (4,5,8),true,(24923/250000)⟩⟩, .regular ⟨.polynomial 9,[66, 2, 58, 54, 14],⟨areaIndex (3,8,9),true,(40663/200000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 42, 52, 44, 10],⟨areaIndex (3,7,9),true,(99943/1000000)⟩⟩, .regular ⟨.polynomial 11,[51, 43, 49, 45, 11],⟨areaIndex (4,7,9),true,(1403/12500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(1403/12500)⟩, ⟨areaIndex (3,7,9),true,(99943/1000000)⟩, ⟨areaIndex (3,8,9),true,(40663/200000)⟩,
   ⟨areaIndex (4,5,8),true,(24923/250000)⟩, ⟨areaIndex (0,5,6),true,(104553/1000000)⟩, ⟨areaIndex (4,8,9),true,(89139/500000)⟩,
   ⟨areaIndex (0,3,4),true,(48211/250000)⟩, ⟨areaIndex (3,5,9),true,(87479/250000)⟩, ⟨areaIndex (2,5,7),true,(156341/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(101159/1000000)⟩, ⟨areaIndex (0,2,7),true,(42313/200000)⟩, ⟨areaIndex (2,4,9),true,(7623/62500)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[77, 10, 59, 100, 75, 92, 40],⟨areaIndex (1,4,7),true,(37117/250000)⟩⟩, .regular ⟨.polynomial 13,[77, 87, 57, 99, 74, 7, 36],⟨areaIndex (1,3,6),true,(19359/100000)⟩⟩,
   .regular ⟨.polynomial 14,[82, 6, 70, 98, 81, 88, 27],⟨areaIndex (0,2,6),true,(42967/250000)⟩⟩, .regular ⟨.polynomial 15,[47, 79, 49, 1, 51, 78, 29],⟨areaIndex (5,6,7),true,(97149/500000)⟩⟩,
   .regular ⟨.polynomial 16,[90, 76, 54, 101, 89, 77, 29],⟨areaIndex (0,6,9),true,(6459/40000)⟩⟩, .regular ⟨.polynomial 17,[104, 72, 80, 97, 100, 76, 35],⟨areaIndex (0,3,7),true,(33811/250000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 14, 65, 97, 0, 74, 27],⟨areaIndex (0,4,7),true,(20611/100000)⟩⟩, .regular ⟨.polynomial 19,[99, 52, 18, 90, 96, 10, 41],⟨areaIndex (2,5,8),true,(15173/100000)⟩⟩,
   .regular ⟨.polynomial 20,[106, 56, 94, 80, 104, 60, 41],⟨areaIndex (1,4,6),true,(89591/500000)⟩⟩, .regular ⟨.polynomial 21,[95, 55, 90, 61, 2, 57, 42],⟨areaIndex (4,6,7),true,(120667/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[77, 55, 73, 62, 76, 56, 26],⟨areaIndex (4,7,8),true,(64897/500000)⟩⟩, .regular ⟨.polynomial 23,[108, 55, 83, 92, 105, 7, 44],⟨areaIndex (1,6,7),true,(111091/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(111091/1000000)⟩, ⟨areaIndex (4,7,8),true,(64897/500000)⟩, ⟨areaIndex (4,6,7),true,(120667/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(89591/500000)⟩, ⟨areaIndex (2,5,8),true,(15173/100000)⟩, ⟨areaIndex (0,4,7),true,(20611/100000)⟩,
   ⟨areaIndex (0,3,7),true,(33811/250000)⟩, ⟨areaIndex (0,6,9),true,(6459/40000)⟩, ⟨areaIndex (5,6,7),true,(97149/500000)⟩,
   ⟨areaIndex (0,2,6),true,(42967/250000)⟩, ⟨areaIndex (1,3,6),true,(19359/100000)⟩, ⟨areaIndex (1,4,7),true,(37117/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[104, 56, 23, 93, 101, 2, 46],⟨areaIndex (2,6,7),true,(66669/500000)⟩⟩, .regular ⟨.polynomial 25,[105, 60, 100, 76, 104, 2, 33],⟨areaIndex (0,7,8),true,(61419/250000)⟩⟩,
   .regular ⟨.polynomial 26,[85, 57, 71, 77, 83, 3, 31],⟨areaIndex (3,7,8),true,(39717/250000)⟩⟩, .regular ⟨.polynomial 27,[107, 59, 101, 77, 12, 15, 34],⟨areaIndex (0,7,9),true,(16993/125000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 62, 76, 0, 103, 17, 52],⟨areaIndex (4,7,9),true,(56941/500000)⟩⟩, .regular ⟨.polynomial 29,[104, 61, 21, 0, 103, 63, 31],⟨areaIndex (0,7,9),true,(75693/500000)⟩⟩,
   .regular ⟨.polynomial 30,[92, 62, 91, 1, 9, 64, 32],⟨areaIndex (1,7,9),true,(42687/250000)⟩⟩, .regular ⟨.polynomial 31,[54, 105, 23],⟨areaIndex (4,5,6),false,(112391/200000)⟩⟩,
   .regular ⟨.polynomial 32,[53, 2, 66],⟨areaIndex (0,5,7),false,(633169/1000000)⟩⟩, .regular ⟨.polynomial 33,[96, 2, 22],⟨areaIndex (1,3,9),true,(363691/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 3, 5],⟨areaIndex (1,4,9),true,(216549/500000)⟩⟩, .regular ⟨.polynomial 35,[96, 11, 19],⟨areaIndex (1,5,7),true,(398389/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(398389/1000000)⟩, ⟨areaIndex (1,4,9),true,(216549/500000)⟩, ⟨areaIndex (1,3,9),true,(363691/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(633169/1000000)⟩, ⟨areaIndex (4,5,6),false,(112391/200000)⟩, ⟨areaIndex (1,7,9),true,(42687/250000)⟩,
   ⟨areaIndex (0,7,9),true,(75693/500000)⟩, ⟨areaIndex (4,7,9),true,(56941/500000)⟩, ⟨areaIndex (0,7,9),true,(16993/125000)⟩,
   ⟨areaIndex (3,7,8),true,(39717/250000)⟩, ⟨areaIndex (0,7,8),true,(61419/250000)⟩, ⟨areaIndex (2,6,7),true,(66669/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[91, 87, 13],⟨areaIndex (2,4,8),true,(157897/500000)⟩⟩, .regular ⟨.polynomial 37,[80, 10, 72],⟨areaIndex (3,5,7),true,(86217/250000)⟩⟩,
   .regular ⟨.polynomial 38,[81, 28, 71],⟨areaIndex (3,5,9),true,(77863/200000)⟩⟩, .regular ⟨.polynomial 39,[30, 78, 76],⟨areaIndex (4,5,6),true,(71423/250000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 74, 72],⟨areaIndex (5,6,9),true,(190149/500000)⟩⟩, .support 41 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [90, 47] ⟨areaIndex (2,4,9),true,(135613/1000000)⟩,
   .regular ⟨.polynomial 42,[117],⟨areaIndex (0,2,5),true,(347/500)⟩⟩, .regular ⟨.polynomial 43,[91],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[70, 97, 36, 29, 18, 95, 79],⟨areaIndex (6,7,8),true,(55847/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[68, 5, 37, 119, 125, 2],⟨areaIndex (0,2,6),true,(48461/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[69, 6, 38, 120, 134, 114, 113],⟨areaIndex (1,2,6),true,(167823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,3, false⟩,[70, 7, 39, 121, 134, 112, 111],⟨areaIndex (1,3,6),true,(128751/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(128751/500000)⟩, ⟨areaIndex (1,2,6),true,(167823/1000000)⟩, ⟨areaIndex (0,2,6),true,(48461/250000)⟩,
   ⟨areaIndex (6,7,8),true,(55847/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩,
   ⟨areaIndex (2,4,9),true,(135613/1000000)⟩, ⟨areaIndex (5,6,9),true,(190149/500000)⟩, ⟨areaIndex (4,5,6),true,(71423/250000)⟩,
   ⟨areaIndex (3,5,9),true,(77863/200000)⟩, ⟨areaIndex (3,5,7),true,(86217/250000)⟩, ⟨areaIndex (2,4,8),true,(157897/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[71, 8, 40, 122, 131, 35, 12],⟨areaIndex (1,6,7),true,(138029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,9, false⟩,[72, 9, 41, 123, 131, 14, 109],⟨areaIndex (1,6,9),true,(59281/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[72, 21, 20, 31, 138, 118, 116],⟨areaIndex (1,2,7),true,(37419/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,2,4, false⟩,[18, 35, 120, 43, 131, 107, 106],⟨areaIndex (2,4,6),true,(409639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[73, 11, 35, 44, 46, 100, 97],⟨areaIndex (3,4,6),true,(34067/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,3,5, false⟩,[74, 12, 36, 45, 129, 14],⟨areaIndex (3,5,6),true,(9027/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[75, 13, 37, 46, 129, 94],⟨areaIndex (4,5,6),true,(17583/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,5,8, true⟩,[76, 14, 38, 47, 126, 88],⟨areaIndex (5,6,8),true,(14749/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[77, 90, 26, 128, 129, 96],⟨areaIndex (4,7,9),true,(2597/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[77, 88, 27, 31, 51, 103, 102],⟨areaIndex (3,4,7),true,(105873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[77, 55, 121, 7, 144, 138, 52],⟨areaIndex (0,4,7),true,(33983/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[78, 56, 122, 8, 38, 7, 6],⟨areaIndex (4,6,7),true,(44901/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(44901/250000)⟩, ⟨areaIndex (0,4,7),true,(33983/125000)⟩, ⟨areaIndex (3,4,7),true,(105873/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(2597/20000)⟩, ⟨areaIndex (5,6,8),true,(14749/125000)⟩, ⟨areaIndex (4,5,6),true,(17583/50000)⟩,
   ⟨areaIndex (3,5,6),true,(9027/25000)⟩, ⟨areaIndex (3,4,6),true,(34067/250000)⟩, ⟨areaIndex (2,4,6),true,(409639/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(37419/250000)⟩, ⟨areaIndex (1,6,9),true,(59281/250000)⟩, ⟨areaIndex (1,6,7),true,(138029/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,6, true⟩,[78, 115, 47, 9, 144, 14, 134],⟨areaIndex (0,6,7),true,(14089/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[79, 116, 48, 10, 27, 118, 106],⟨areaIndex (3,7,9),true,(25229/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 6,4,9, false⟩,[77, 8, 123, 14, 74, 107, 63],⟨areaIndex (4,6,9),false,(327171/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,0,5, true⟩,[76, 8, 124, 42, 148, 138],⟨areaIndex (0,5,6),true,(112361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[77, 9, 125, 43, 127, 6, 26],⟨areaIndex (3,6,7),true,(146527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,0,2, true⟩,[76, 24, 15, 126, 153, 91, 90],⟨areaIndex (0,2,6),false,(382563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,2,3, true⟩,[77, 25, 16, 127, 85, 22, 123],⟨areaIndex (2,3,6),false,(359769/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[0, 2, 42, 64, 30, 113, 106],⟨areaIndex (4,7,8),true,(138369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[74, 0, 119, 123, 124, 48],⟨areaIndex (2,5,7),true,(166729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[72, 100, 119, 120, 26, 140, 139],⟨areaIndex (0,5,7),true,(3679/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,1,3, false⟩,[38, 14, 109, 61, 135, 134, 22],⟨areaIndex (1,3,8),true,(4673/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,0,1, false⟩,[8, 103, 14, 11, 157, 155, 153],⟨areaIndex (0,1,7),true,(2889/25000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(2889/25000)⟩, ⟨areaIndex (1,3,8),true,(4673/15625)⟩, ⟨areaIndex (0,5,7),true,(3679/8000)⟩,
   ⟨areaIndex (2,5,7),true,(166729/1000000)⟩, ⟨areaIndex (4,7,8),true,(138369/1000000)⟩, ⟨areaIndex (2,3,6),false,(359769/500000)⟩,
   ⟨areaIndex (0,2,6),false,(382563/1000000)⟩, ⟨areaIndex (3,6,7),true,(146527/1000000)⟩, ⟨areaIndex (0,5,6),true,(112361/1000000)⟩,
   ⟨areaIndex (4,6,9),false,(327171/500000)⟩, ⟨areaIndex (3,7,9),true,(25229/200000)⟩, ⟨areaIndex (0,6,7),true,(14089/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[9, 104, 15, 12, 152, 26, 149],⟨areaIndex (0,2,7),true,(274223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[10, 105, 16, 13, 141, 26, 139],⟨areaIndex (1,2,7),true,(37683/250000)⟩⟩,
   .regular ⟨.polynomial 44,[25, 106],⟨areaIndex (1,5,9),true,(737879/1000000)⟩⟩, .regular ⟨.polynomial 45,[57, 45, 13],⟨areaIndex (0,3,9),true,(16511/40000)⟩⟩,
   .regular ⟨.polynomial 46,[99, 150, 12],⟨areaIndex (4,5,6),false,(554147/1000000)⟩⟩, .regular ⟨.polynomial 47,[18, 47, 20],⟨areaIndex (0,4,9),true,(5531/10000)⟩⟩,
   .regular ⟨.polynomial 48,[65, 47, 21],⟨areaIndex (1,4,9),true,(224533/500000)⟩⟩, .regular ⟨.polynomial 49,[140, 30, 63],⟨areaIndex (1,5,7),true,(425327/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[135, 131, 12],⟨areaIndex (2,4,8),true,(324369/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 131, 115],⟨areaIndex (2,5,9),true,(352729/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[37, 114, 113],⟨areaIndex (6,8,9),true,(148847/500000)⟩⟩, .regular ⟨.polynomial 53,[171, 157, 167, 163, 17],⟨areaIndex (0,1,4),true,(214857/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(214857/1000000)⟩, ⟨areaIndex (6,8,9),true,(148847/500000)⟩, ⟨areaIndex (2,5,9),true,(352729/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(324369/1000000)⟩, ⟨areaIndex (1,5,7),true,(425327/1000000)⟩, ⟨areaIndex (1,4,9),true,(224533/500000)⟩,
   ⟨areaIndex (0,4,9),true,(5531/10000)⟩, ⟨areaIndex (4,5,6),false,(554147/1000000)⟩, ⟨areaIndex (0,3,9),true,(16511/40000)⟩,
   ⟨areaIndex (1,5,9),true,(737879/1000000)⟩, ⟨areaIndex (1,2,7),true,(37683/250000)⟩, ⟨areaIndex (0,2,7),true,(274223/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[164, 20, 41, 158, 107],⟨areaIndex (0,2,6),true,(100987/500000)⟩⟩, .regular ⟨.polynomial 55,[42, 118, 156, 3, 106],⟨areaIndex (2,5,8),true,(172709/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[161, 45, 22, 126, 107],⟨areaIndex (4,5,6),true,(177731/500000)⟩⟩, .regular ⟨.polynomial 12,[152, 14, 29, 175, 150, 167, 115],⟨areaIndex (1,4,7),true,(163839/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[149, 29, 72, 4, 8, 162, 111],⟨areaIndex (1,6,7),true,(70167/500000)⟩⟩, .regular ⟨.polynomial 58,[150, 11, 48, 5, 14, 163, 112],⟨areaIndex (1,6,9),true,(13283/50000)⟩⟩,
   .regular ⟨.polynomial 59,[130, 174, 15, 164, 11, 26, 103],⟨areaIndex (0,6,9),true,(183503/1000000)⟩⟩, .regular ⟨.polynomial 15,[123, 155, 125, 43, 50, 154, 105],⟨areaIndex (5,6,7),true,(219157/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[123, 44, 9, 155, 124, 21, 106],⟨areaIndex (6,7,8),true,(128543/1000000)⟩⟩, .regular ⟨.polynomial 61,[87, 143, 138, 20, 17, 148, 115],⟨areaIndex (2,3,7),true,(101527/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[182, 56, 51, 157, 179, 0, 111],⟨areaIndex (0,3,7),true,(69819/500000)⟩⟩, .regular ⟨.polynomial 20,[11, 54, 169, 20, 179, 135, 116],⟨areaIndex (1,4,6),true,(216591/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(216591/1000000)⟩, ⟨areaIndex (0,3,7),true,(69819/500000)⟩, ⟨areaIndex (2,3,7),true,(101527/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(128543/1000000)⟩, ⟨areaIndex (5,6,7),true,(219157/1000000)⟩, ⟨areaIndex (0,6,9),true,(183503/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(13283/50000)⟩, ⟨areaIndex (1,6,7),true,(70167/500000)⟩, ⟨areaIndex (1,4,7),true,(163839/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(177731/500000)⟩, ⟨areaIndex (2,5,8),true,(172709/1000000)⟩, ⟨areaIndex (0,2,6),true,(100987/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[170, 130, 35, 136, 37, 55, 117],⟨areaIndex (4,6,7),true,(22819/125000)⟩⟩, .regular ⟨.polynomial 63,[54, 129, 15, 36, 174, 5, 118],⟨areaIndex (2,6,7),true,(2587/15625)⟩⟩,
   .regular ⟨.polynomial 26,[157, 129, 143, 149, 155, 30, 103],⟨areaIndex (3,7,8),true,(162681/1000000)⟩⟩, .regular ⟨.polynomial 28,[93, 133, 147, 69, 174, 37, 123],⟨areaIndex (4,7,9),true,(136239/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[175, 132, 36, 0, 174, 134, 23],⟨areaIndex (0,7,9),true,(159703/1000000)⟩⟩, .regular ⟨.polynomial 30,[163, 133, 162, 1, 5, 135, 24],⟨areaIndex (1,7,9),true,(45809/250000)⟩⟩,
   .regular ⟨.polynomial 64,[190, 132, 59],⟨areaIndex (1,2,5),true,(219699/500000)⟩⟩, .regular ⟨.polynomial 65,[183, 37, 177],⟨areaIndex (2,4,6),true,(50127/100000)⟩⟩,
   .regular ⟨.polynomial 66,[45, 3, 4],⟨areaIndex (0,4,9),true,(283903/500000)⟩⟩, .regular ⟨.polynomial 67,[31, 17, 160],⟨areaIndex (1,2,4),true,(407571/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[169, 4, 44],⟨areaIndex (1,3,9),true,(402381/1000000)⟩⟩, .regular ⟨.polynomial 35,[168, 18, 15],⟨areaIndex (1,5,7),true,(452491/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(452491/1000000)⟩, ⟨areaIndex (1,3,9),true,(402381/1000000)⟩, ⟨areaIndex (1,2,4),true,(407571/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(283903/500000)⟩, ⟨areaIndex (2,4,6),true,(50127/100000)⟩, ⟨areaIndex (1,2,5),true,(219699/500000)⟩,
   ⟨areaIndex (1,7,9),true,(45809/250000)⟩, ⟨areaIndex (0,7,9),true,(159703/1000000)⟩, ⟨areaIndex (4,7,9),true,(136239/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(162681/1000000)⟩, ⟨areaIndex (2,6,7),true,(2587/15625)⟩, ⟨areaIndex (4,6,7),true,(22819/125000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[151, 9, 143],⟨areaIndex (3,5,7),true,(348681/1000000)⟩⟩, .regular ⟨.polynomial 68,[12, 9, 141],⟨areaIndex (4,6,9),true,(411791/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 144, 142],⟨areaIndex (5,6,9),true,(405157/1000000)⟩⟩, .regular ⟨.polynomial 69,[18, 143, 142],⟨areaIndex (6,8,9),true,(314543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[135, 25, 48, 186, 200, 6, 9],⟨areaIndex (1,2,6),true,(181953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[136, 26, 49, 187, 41, 25, 5],⟨areaIndex (1,6,7),true,(81979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[135, 3, 23, 50, 108, 162, 159],⟨areaIndex (3,4,6),true,(17387/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[136, 4, 24, 51, 190, 155],⟨areaIndex (4,5,6),true,(375121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[137, 150, 15, 46, 204, 13, 182],⟨areaIndex (1,2,7),true,(156039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[138, 151, 16, 47, 12, 157],⟨areaIndex (4,7,9),true,(27587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[137, 24, 181, 1, 34, 198, 112],⟨areaIndex (0,4,7),true,(69267/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[138, 25, 182, 2, 23, 15, 4],⟨areaIndex (4,6,7),true,(199591/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(199591/1000000)⟩, ⟨areaIndex (0,4,7),true,(69267/250000)⟩, ⟨areaIndex (4,7,9),true,(27587/200000)⟩,
   ⟨areaIndex (1,2,7),true,(156039/1000000)⟩, ⟨areaIndex (4,5,6),true,(375121/1000000)⟩, ⟨areaIndex (3,4,6),true,(17387/125000)⟩,
   ⟨areaIndex (1,6,7),true,(81979/500000)⟩, ⟨areaIndex (1,2,6),true,(181953/1000000)⟩, ⟨areaIndex (6,8,9),true,(314543/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(405157/1000000)⟩, ⟨areaIndex (4,6,9),true,(411791/1000000)⟩, ⟨areaIndex (3,5,7),true,(348681/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,6, true⟩,[138, 175, 32, 3, 204, 35, 194],⟨areaIndex (0,6,7),true,(116507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[139, 176, 33, 4, 14, 178, 166],⟨areaIndex (3,7,9),true,(65441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,0,5, true⟩,[135, 6, 183, 26, 207, 197],⟨areaIndex (0,5,6),true,(57441/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[136, 7, 184, 27, 186, 65, 14],⟨areaIndex (3,6,7),true,(4949/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,4,9, false⟩,[137, 8, 185, 28, 136, 125],⟨areaIndex (4,6,9),false,(32677/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,5,9, false⟩,[138, 9, 186, 29, 136, 165],⟨areaIndex (5,6,9),false,(1399/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,0,2, true⟩,[137, 15, 36, 187, 214, 152, 151],⟨areaIndex (0,2,6),false,(360083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,1,9, true⟩,[138, 16, 37, 188, 138],⟨areaIndex (1,6,9),false,(222293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,2,3, true⟩,[139, 17, 38, 189, 147, 84, 185],⟨areaIndex (2,3,6),false,(178433/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,2,4, true⟩,[140, 18, 39, 190, 147, 137, 87],⟨areaIndex (2,4,6),false,(360591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[1, 6, 32, 36, 49, 176, 169],⟨areaIndex (4,7,8),true,(144337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,0,1, false⟩,[1, 11, 33, 186, 219, 47, 215],⟨areaIndex (0,1,7),true,(4839/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(4839/40000)⟩, ⟨areaIndex (4,7,8),true,(144337/1000000)⟩, ⟨areaIndex (2,4,6),false,(360591/500000)⟩,
   ⟨areaIndex (2,3,6),false,(178433/250000)⟩, ⟨areaIndex (1,6,9),false,(222293/500000)⟩, ⟨areaIndex (0,2,6),false,(360083/1000000)⟩,
   ⟨areaIndex (5,6,9),false,(1399/2500)⟩, ⟨areaIndex (4,6,9),false,(32677/50000)⟩, ⟨areaIndex (3,6,7),true,(4949/31250)⟩,
   ⟨areaIndex (0,5,6),true,(57441/500000)⟩, ⟨areaIndex (3,7,9),true,(65441/500000)⟩, ⟨areaIndex (0,6,7),true,(116507/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[138, 1, 183, 187, 188, 46],⟨areaIndex (2,5,7),true,(4261/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[8, 165, 15, 13, 213, 48, 210],⟨areaIndex (0,2,7),true,(27613/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,1,2, false⟩,[8, 166, 168, 42, 31, 21, 200],⟨areaIndex (1,2,7),true,(165351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[9, 167, 169, 43, 175, 25],⟨areaIndex (4,7,9),true,(139447/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[41, 35, 14],⟨areaIndex (0,3,9),true,(430223/1000000)⟩⟩, .regular ⟨.polynomial 46,[160, 211, 14],⟨areaIndex (4,5,6),false,(275813/500000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 37, 2],⟨areaIndex (0,4,9),true,(288109/500000)⟩⟩, .regular ⟨.polynomial 48,[51, 37, 3],⟨areaIndex (1,4,9),true,(243261/500000)⟩⟩,
   .regular ⟨.polynomial 49,[201, 26, 48],⟨areaIndex (1,5,7),true,(95223/200000)⟩⟩, .regular ⟨.polynomial 70,[202, 51, 30],⟨areaIndex (1,5,9),true,(763817/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[197, 193, 11],⟨areaIndex (2,4,8),true,(330337/1000000)⟩⟩, .regular ⟨.polynomial 51,[10, 193, 177],⟨areaIndex (2,5,9),true,(8911/25000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(8911/25000)⟩, ⟨areaIndex (2,4,8),true,(330337/1000000)⟩, ⟨areaIndex (1,5,9),true,(763817/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(95223/200000)⟩, ⟨areaIndex (1,4,9),true,(243261/500000)⟩, ⟨areaIndex (0,4,9),true,(288109/500000)⟩,
   ⟨areaIndex (4,5,6),false,(275813/500000)⟩, ⟨areaIndex (0,3,9),true,(430223/1000000)⟩, ⟨areaIndex (4,7,9),true,(139447/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(165351/1000000)⟩, ⟨areaIndex (0,2,7),true,(27613/100000)⟩, ⟨areaIndex (2,5,7),true,(4261/25000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 71,[20, 22, 176],⟨areaIndex (3,6,9),true,(1529/4000)⟩⟩, .regular ⟨.polynomial 72,[25, 9, 177],⟨areaIndex (4,6,9),true,(216019/500000)⟩⟩,
   .regular ⟨.polynomial 53,[234, 220, 230, 226, 19],⟨areaIndex (0,1,4),true,(22827/100000)⟩⟩, .regular ⟨.polynomial 54,[20, 170, 104, 221, 227],⟨areaIndex (0,5,6),false,(16513/62500)⟩⟩,
   .regular ⟨.polynomial 73,[228, 187, 222, 5, 18],⟨areaIndex (0,4,8),true,(7229/50000)⟩⟩, .regular ⟨.polynomial 6,[6, 194, 107, 195, 159],⟨areaIndex (4,8,9),true,(207171/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[107, 39, 2, 154, 171],⟨areaIndex (2,5,6),true,(29597/200000)⟩⟩, .regular ⟨.polynomial 55,[108, 184, 222, 7, 172],⟨areaIndex (2,5,8),true,(21719/125000)⟩⟩,
   .regular ⟨.polynomial 56,[227, 41, 29, 192, 173],⟨areaIndex (4,5,6),true,(376349/1000000)⟩⟩, .regular ⟨.polynomial 75,[237, 42, 62, 214, 25],⟨areaIndex (0,5,6),true,(123137/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[211, 4, 203, 199, 159],⟨areaIndex (3,8,9),true,(216161/1000000)⟩⟩, .regular ⟨.polynomial 11,[195, 187, 9, 189, 29],⟨areaIndex (4,7,9),true,(35703/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(35703/250000)⟩, ⟨areaIndex (3,8,9),true,(216161/1000000)⟩, ⟨areaIndex (0,5,6),true,(123137/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(376349/1000000)⟩, ⟨areaIndex (2,5,8),true,(21719/125000)⟩, ⟨areaIndex (2,5,6),true,(29597/200000)⟩,
   ⟨areaIndex (4,8,9),true,(207171/1000000)⟩, ⟨areaIndex (0,4,8),true,(7229/50000)⟩, ⟨areaIndex (0,5,6),false,(16513/62500)⟩,
   ⟨areaIndex (0,1,4),true,(22827/100000)⟩, ⟨areaIndex (4,6,9),true,(216019/500000)⟩, ⟨areaIndex (3,6,9),true,(1529/4000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 76,[53, 230, 5, 9, 217, 236, 179],⟨areaIndex (1,2,6),true,(48779/250000)⟩⟩, .regular ⟨.polynomial 58,[218, 18, 46, 10, 15, 231, 180],⟨areaIndex (1,6,9),true,(142927/500000)⟩⟩,
   .regular ⟨.polynomial 77,[190, 233, 192, 232, 47, 39, 180],⟨areaIndex (5,6,7),true,(115049/500000)⟩⟩, .regular ⟨.polynomial 78,[190, 233, 47, 40, 191, 10, 181],⟨areaIndex (6,7,8),true,(33887/250000)⟩⟩,
   .regular ⟨.polynomial 59,[200, 244, 18, 234, 20, 6, 173],⟨areaIndex (0,6,9),true,(19721/100000)⟩⟩, .regular ⟨.polynomial 79,[220, 20, 209, 26, 217, 224, 117],⟨areaIndex (1,4,7),true,(10541/62500)⟩⟩,
   .regular ⟨.polynomial 61,[156, 212, 207, 28, 25, 217, 184],⟨areaIndex (2,3,7),true,(1297/12500)⟩⟩, .regular ⟨.polynomial 80,[251, 105, 243, 226, 16, 0, 181],⟨areaIndex (0,3,7),true,(17623/125000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 53, 238, 22, 248, 204, 185],⟨areaIndex (1,4,6),true,(231619/1000000)⟩⟩, .regular ⟨.polynomial 63,[122, 197, 21, 44, 242, 6, 186],⟨areaIndex (2,6,7),true,(169919/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[225, 197, 211, 217, 223, 35, 171],⟨areaIndex (3,7,8),true,(82667/500000)⟩⟩, .regular ⟨.polynomial 29,[242, 199, 13, 11, 241, 201, 29],⟨areaIndex (0,7,9),true,(164561/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(164561/1000000)⟩, ⟨areaIndex (3,7,8),true,(82667/500000)⟩, ⟨areaIndex (2,6,7),true,(169919/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(231619/1000000)⟩, ⟨areaIndex (0,3,7),true,(17623/125000)⟩, ⟨areaIndex (2,3,7),true,(1297/12500)⟩,
   ⟨areaIndex (1,4,7),true,(10541/62500)⟩, ⟨areaIndex (0,6,9),true,(19721/100000)⟩, ⟨areaIndex (6,7,8),true,(33887/250000)⟩,
   ⟨areaIndex (5,6,7),true,(115049/500000)⟩, ⟨areaIndex (1,6,9),true,(142927/500000)⟩, ⟨areaIndex (1,2,6),true,(48779/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 30,[230, 200, 229, 12, 3, 202, 30],⟨areaIndex (1,7,9),true,(37543/200000)⟩⟩, .regular ⟨.polynomial 65,[249, 42, 243],⟨areaIndex (2,4,6),true,(419/800)⟩⟩,
   .regular ⟨.polynomial 81,[183, 5, 231],⟨areaIndex (4,5,6),false,(270431/500000)⟩⟩, .regular ⟨.polynomial 35,[232, 57, 12],⟨areaIndex (1,5,7),true,(30441/62500)⟩⟩,
   .regular ⟨.polynomial 37,[215, 5, 207],⟨areaIndex (3,5,7),true,(175667/500000)⟩⟩, .regular ⟨.polynomial 38,[216, 18, 206],⟨areaIndex (3,5,9),true,(402161/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[54, 18, 206],⟨areaIndex (4,6,9),true,(435403/1000000)⟩⟩, .regular ⟨.polynomial 40,[16, 209, 207],⟨areaIndex (5,6,9),true,(208049/500000)⟩⟩,
   .regular ⟨.polynomial 69,[16, 208, 207],⟨areaIndex (6,8,9),true,(80387/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[200, 24, 23, 251, 257, 134],⟨areaIndex (0,2,6),true,(106597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[201, 25, 24, 252, 46, 16, 6],⟨areaIndex (1,6,7),true,(173531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,2,9, false⟩,[202, 26, 25, 253, 256, 137, 35],⟨areaIndex (2,6,9),true,(188149/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(188149/1000000)⟩, ⟨areaIndex (1,6,7),true,(173531/1000000)⟩, ⟨areaIndex (0,2,6),true,(106597/500000)⟩,
   ⟨areaIndex (6,8,9),true,(80387/250000)⟩, ⟨areaIndex (5,6,9),true,(208049/500000)⟩, ⟨areaIndex (4,6,9),true,(435403/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(402161/1000000)⟩, ⟨areaIndex (3,5,7),true,(175667/500000)⟩, ⟨areaIndex (1,5,7),true,(30441/62500)⟩,
   ⟨areaIndex (4,5,6),false,(270431/500000)⟩, ⟨areaIndex (2,4,6),true,(419/800)⟩, ⟨areaIndex (1,7,9),true,(37543/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,2,5, false⟩,[201, 4, 19, 26, 137, 184],⟨areaIndex (2,5,6),true,(39153/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[202, 5, 20, 27, 175, 229, 226],⟨areaIndex (3,4,6),true,(140341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[203, 6, 21, 28, 257, 222],⟨areaIndex (4,5,6),true,(389021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[202, 20, 246, 48, 36, 263, 177],⟨areaIndex (0,4,7),true,(55833/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[203, 21, 247, 49, 19, 14, 2],⟨areaIndex (4,6,7),true,(41209/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,6, true⟩,[203, 240, 23, 50, 269, 7, 259],⟨areaIndex (0,6,7),true,(11969/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[199, 3, 247, 21, 249, 128, 13],⟨areaIndex (3,6,7),true,(81759/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,4,9, false⟩,[200, 4, 248, 22, 199, 188],⟨areaIndex (4,6,9),false,(652553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,5,9, false⟩,[201, 5, 249, 23, 199, 228],⟨areaIndex (5,6,9),false,(543231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,0,2, true⟩,[200, 13, 31, 250, 277, 215, 214],⟨areaIndex (0,2,6),false,(35019/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,1,9, true⟩,[201, 14, 32, 251, 201],⟨areaIndex (1,6,9),false,(86729/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,2,3, true⟩,[202, 15, 33, 252, 210, 147, 248],⟨areaIndex (2,3,6),false,(711177/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,6),false,(711177/1000000)⟩, ⟨areaIndex (1,6,9),false,(86729/200000)⟩, ⟨areaIndex (0,2,6),false,(35019/100000)⟩,
   ⟨areaIndex (5,6,9),false,(543231/1000000)⟩, ⟨areaIndex (4,6,9),false,(652553/1000000)⟩, ⟨areaIndex (3,6,7),true,(81759/500000)⟩,
   ⟨areaIndex (0,6,7),true,(11969/100000)⟩, ⟨areaIndex (4,6,7),true,(41209/200000)⟩, ⟨areaIndex (0,4,7),true,(55833/200000)⟩,
   ⟨areaIndex (4,5,6),true,(389021/1000000)⟩, ⟨areaIndex (3,4,6),true,(140341/1000000)⟩, ⟨areaIndex (2,5,6),true,(39153/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 6,2,4, true⟩,[203, 16, 34, 253, 210, 200, 150],⟨areaIndex (2,4,6),false,(44997/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[1, 6, 27, 30, 50, 239, 232],⟨areaIndex (4,7,8),true,(147569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,0,1, false⟩,[1, 9, 28, 249, 282, 47, 278],⟨areaIndex (0,1,7),true,(4997/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[201, 1, 246, 250, 251, 43],⟨areaIndex (2,5,7),true,(273/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[8, 228, 40, 11, 276, 18, 273],⟨areaIndex (0,2,7),true,(17427/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,0,4, false⟩,[8, 229, 231, 38, 272, 271, 219],⟨areaIndex (0,4,7),false,(395261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,1,2, false⟩,[9, 230, 232, 39, 95, 41, 264],⟨areaIndex (1,2,7),true,(21223/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,2,9, false⟩,[10, 231, 233, 40, 55, 19],⟨areaIndex (2,7,9),true,(5827/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[11, 232, 234, 41, 26, 55],⟨areaIndex (3,7,9),true,(134289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[12, 233, 235, 42, 241, 26],⟨areaIndex (4,7,9),true,(147691/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[18, 34, 0],⟨areaIndex (0,4,9),true,(591417/1000000)⟩⟩, .regular ⟨.polynomial 82,[49, 42, 27],⟨areaIndex (0,5,9),true,(147289/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(147289/200000)⟩, ⟨areaIndex (0,4,9),true,(591417/1000000)⟩, ⟨areaIndex (4,7,9),true,(147691/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(134289/1000000)⟩, ⟨areaIndex (2,7,9),true,(5827/62500)⟩, ⟨areaIndex (1,2,7),true,(21223/125000)⟩,
   ⟨areaIndex (0,4,7),false,(395261/1000000)⟩, ⟨areaIndex (0,2,7),true,(17427/62500)⟩, ⟨areaIndex (2,5,7),true,(273/1600)⟩,
   ⟨areaIndex (0,1,7),true,(4997/40000)⟩, ⟨areaIndex (4,7,8),true,(147569/1000000)⟩, ⟨areaIndex (2,4,6),false,(44997/62500)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 83,[47, 265, 23],⟨areaIndex (1,2,5),true,(55591/125000)⟩⟩, .regular ⟨.polynomial 48,[43, 36, 3],⟨areaIndex (1,4,9),true,(252031/500000)⟩⟩,
   .regular ⟨.polynomial 49,[267, 27, 47],⟨areaIndex (1,5,7),true,(496629/1000000)⟩⟩, .regular ⟨.polynomial 70,[268, 49, 31],⟨areaIndex (1,5,9),true,(99369/125000)⟩⟩,
   .regular ⟨.polynomial 50,[263, 259, 14],⟨areaIndex (2,4,8),true,(333569/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 9, 243],⟨areaIndex (2,5,9),true,(356857/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[261, 10, 241],⟨areaIndex (2,8,9),true,(4363/15625)⟩⟩, .regular ⟨.polynomial 71,[24, 10, 243],⟨areaIndex (3,6,9),true,(390807/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[27, 10, 244],⟨areaIndex (4,6,9),true,(27921/62500)⟩⟩, .regular ⟨.polynomial 53,[301, 287, 297, 293, 23],⟨areaIndex (0,1,4),true,(234719/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[24, 237, 171, 288, 294],⟨areaIndex (0,5,6),false,(127353/500000)⟩⟩, .regular ⟨.polynomial 73,[295, 254, 289, 6, 22],⟨areaIndex (0,4,8),true,(36311/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(36311/250000)⟩, ⟨areaIndex (0,5,6),false,(127353/500000)⟩, ⟨areaIndex (0,1,4),true,(234719/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(27921/62500)⟩, ⟨areaIndex (3,6,9),true,(390807/1000000)⟩, ⟨areaIndex (2,8,9),true,(4363/15625)⟩,
   ⟨areaIndex (2,5,9),true,(356857/1000000)⟩, ⟨areaIndex (2,4,8),true,(333569/1000000)⟩, ⟨areaIndex (1,5,9),true,(99369/125000)⟩,
   ⟨areaIndex (1,5,7),true,(496629/1000000)⟩, ⟨areaIndex (1,4,9),true,(252031/500000)⟩, ⟨areaIndex (1,2,5),true,(55591/125000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 6,[7, 261, 174, 262, 226],⟨areaIndex (4,8,9),true,(6519/31250)⟩⟩, .regular ⟨.polynomial 74,[174, 41, 2, 221, 238],⟨areaIndex (2,5,6),true,(162839/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[175, 251, 289, 8, 239],⟨areaIndex (2,5,8),true,(173869/1000000)⟩⟩, .regular ⟨.polynomial 75,[303, 43, 58, 280, 28],⟨areaIndex (0,5,6),true,(13153/100000)⟩⟩,
   .regular ⟨.polynomial 85,[23, 162, 56, 275, 22],⟨areaIndex (2,3,7),true,(53929/500000)⟩⟩, .regular ⟨.polynomial 9,[278, 4, 10, 266, 226],⟨areaIndex (3,8,9),true,(216903/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[12, 254, 42, 256, 33],⟨areaIndex (2,7,9),true,(93303/1000000)⟩⟩, .regular ⟨.polynomial 10,[49, 255, 11, 257, 34],⟨areaIndex (3,7,9),true,(67877/500000)⟩⟩,
   .regular ⟨.polynomial 11,[264, 256, 11, 258, 35],⟨areaIndex (4,7,9),true,(149631/1000000)⟩⟩, .regular ⟨.polynomial 76,[20, 299, 7, 11, 286, 305, 248],⟨areaIndex (1,2,6),true,(40323/200000)⟩⟩,
   .regular ⟨.polynomial 58,[287, 23, 50, 12, 18, 300, 249],⟨areaIndex (1,6,9),true,(298349/1000000)⟩⟩, .regular ⟨.polynomial 77,[259, 302, 261, 301, 51, 43, 249],⟨areaIndex (5,6,7),true,(117471/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(117471/500000)⟩, ⟨areaIndex (1,6,9),true,(298349/1000000)⟩, ⟨areaIndex (1,2,6),true,(40323/200000)⟩,
   ⟨areaIndex (4,7,9),true,(149631/1000000)⟩, ⟨areaIndex (3,7,9),true,(67877/500000)⟩, ⟨areaIndex (2,7,9),true,(93303/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(216903/1000000)⟩, ⟨areaIndex (2,3,7),true,(53929/500000)⟩, ⟨areaIndex (0,5,6),true,(13153/100000)⟩,
   ⟨areaIndex (2,5,8),true,(173869/1000000)⟩, ⟨areaIndex (2,5,6),true,(162839/1000000)⟩, ⟨areaIndex (4,8,9),true,(6519/31250)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 78,[259, 302, 51, 44, 260, 12, 250],⟨areaIndex (6,7,8),true,(13887/100000)⟩⟩, .regular ⟨.polynomial 87,[294, 9, 277, 313, 293, 303, 242],⟨areaIndex (0,3,6),true,(7827/62500)⟩⟩,
   .regular ⟨.polynomial 59,[270, 314, 22, 304, 24, 10, 243],⟨areaIndex (0,6,9),true,(207939/1000000)⟩⟩, .regular ⟨.polynomial 79,[290, 24, 279, 32, 287, 294, 187],⟨areaIndex (1,4,7),true,(172153/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[319, 266, 295, 28, 37, 58, 243],⟨areaIndex (0,3,7),true,(71807/500000)⟩⟩, .regular ⟨.polynomial 20,[19, 57, 307, 25, 317, 273, 254],⟨areaIndex (1,4,6),true,(120411/500000)⟩⟩,
   .regular ⟨.polynomial 63,[191, 266, 24, 48, 311, 6, 255],⟨areaIndex (2,6,7),true,(172301/1000000)⟩⟩, .regular ⟨.polynomial 26,[294, 266, 280, 286, 292, 41, 240],⟨areaIndex (3,7,8),true,(166771/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[311, 268, 16, 11, 310, 270, 65],⟨areaIndex (0,7,9),true,(171711/1000000)⟩⟩, .regular ⟨.polynomial 30,[299, 269, 298, 12, 3, 271, 66],⟨areaIndex (1,7,9),true,(97103/500000)⟩⟩,
   .regular ⟨.polynomial 65,[318, 48, 312],⟨areaIndex (2,4,6),true,(533643/1000000)⟩⟩, .regular ⟨.polynomial 89,[13, 300, 21],⟨areaIndex (1,2,5),true,(228727/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(228727/500000)⟩, ⟨areaIndex (2,4,6),true,(533643/1000000)⟩, ⟨areaIndex (1,7,9),true,(97103/500000)⟩,
   ⟨areaIndex (0,7,9),true,(171711/1000000)⟩, ⟨areaIndex (3,7,8),true,(166771/1000000)⟩, ⟨areaIndex (2,6,7),true,(172301/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(120411/500000)⟩, ⟨areaIndex (0,3,7),true,(71807/500000)⟩, ⟨areaIndex (1,4,7),true,(172153/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(207939/1000000)⟩, ⟨areaIndex (0,3,6),true,(7827/62500)⟩, ⟨areaIndex (6,7,8),true,(13887/100000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 81,[253, 6, 301],⟨areaIndex (4,5,6),false,(531659/1000000)⟩⟩, .regular ⟨.polynomial 35,[302, 62, 13],⟨areaIndex (1,5,7),true,(501473/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[46, 19, 276],⟨areaIndex (2,5,9),true,(5577/15625)⟩⟩, .regular ⟨.polynomial 91,[294, 20, 274],⟨areaIndex (2,8,9),true,(279303/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[287, 8, 279],⟨areaIndex (3,5,7),true,(352771/1000000)⟩⟩, .regular ⟨.polynomial 38,[288, 23, 278],⟨areaIndex (3,5,9),true,(402903/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[59, 22, 278],⟨areaIndex (3,6,9),true,(24517/62500)⟩⟩, .regular ⟨.polynomial 68,[62, 22, 279],⟨areaIndex (4,6,9),true,(112169/250000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 282, 280],⟨areaIndex (5,6,9),true,(210471/500000)⟩⟩, .regular ⟨.polynomial 69,[20, 281, 280],⟨areaIndex (6,8,9),true,(32487/100000)⟩⟩,
   .support 41 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [6, 256] ⟨areaIndex (2,4,9),true,(1697/12500)⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[274, 68, 31, 325, 331, 208],⟨areaIndex (0,2,6),true,(221933/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(221933/1000000)⟩, ⟨areaIndex (2,4,9),true,(1697/12500)⟩, ⟨areaIndex (6,8,9),true,(32487/100000)⟩,
   ⟨areaIndex (5,6,9),true,(210471/500000)⟩, ⟨areaIndex (4,6,9),true,(112169/250000)⟩, ⟨areaIndex (3,6,9),true,(24517/62500)⟩,
   ⟨areaIndex (3,5,9),true,(402903/1000000)⟩, ⟨areaIndex (3,5,7),true,(352771/1000000)⟩, ⟨areaIndex (2,8,9),true,(279303/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(5577/15625)⟩, ⟨areaIndex (1,5,7),true,(501473/1000000)⟩, ⟨areaIndex (4,5,6),false,(531659/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[275, 69, 32, 326, 57, 20, 10],⟨areaIndex (1,6,7),true,(179211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,2,9, false⟩,[276, 70, 33, 327, 330, 2, 10],⟨areaIndex (2,6,9),true,(189121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, true⟩,[275, 5, 23, 34, 280, 279],⟨areaIndex (0,2,6),false,(17249/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,2,4, true⟩,[276, 6, 24, 35, 282, 263, 4],⟨areaIndex (2,4,6),false,(715413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,2,5, false⟩,[277, 7, 25, 36, 213, 260],⟨areaIndex (2,5,6),true,(85303/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[278, 8, 26, 37, 251, 305, 302],⟨areaIndex (3,4,6),true,(35223/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[279, 9, 27, 38, 333, 298],⟨areaIndex (4,5,6),true,(198469/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[278, 38, 322, 60, 45, 339, 253],⟨areaIndex (0,4,7),true,(28039/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[279, 39, 323, 61, 26, 21, 2],⟨areaIndex (4,6,7),true,(52441/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,6, true⟩,[279, 316, 29, 62, 345, 9, 335],⟨areaIndex (0,6,7),true,(7639/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[275, 3, 323, 28, 325, 204, 17],⟨areaIndex (3,6,7),true,(33333/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,5,9, false⟩,[276, 4, 324, 29, 274, 303],⟨areaIndex (5,6,9),false,(266603/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(266603/500000)⟩, ⟨areaIndex (3,6,7),true,(33333/200000)⟩, ⟨areaIndex (0,6,7),true,(7639/62500)⟩,
   ⟨areaIndex (4,6,7),true,(52441/250000)⟩, ⟨areaIndex (0,4,7),true,(28039/100000)⟩, ⟨areaIndex (4,5,6),true,(198469/500000)⟩,
   ⟨areaIndex (3,4,6),true,(35223/250000)⟩, ⟨areaIndex (2,5,6),true,(85303/500000)⟩, ⟨areaIndex (2,4,6),false,(715413/1000000)⟩,
   ⟨areaIndex (0,2,6),false,(17249/50000)⟩, ⟨areaIndex (2,6,9),true,(189121/1000000)⟩, ⟨areaIndex (1,6,7),true,(179211/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 6,1,9, true⟩,[275, 15, 37, 325, 275],⟨areaIndex (1,6,9),false,(428801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,2,3, true⟩,[276, 16, 38, 326, 284, 221, 322],⟨areaIndex (2,3,6),false,(355023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[0, 3, 31, 45, 57, 312, 305],⟨areaIndex (4,7,8),true,(149467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,0,1, false⟩,[11, 6, 32, 322, 355, 53, 351],⟨areaIndex (0,1,7),true,(127131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[274, 1, 319, 323, 324, 49],⟨areaIndex (2,5,7),true,(85323/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,0,2, false⟩,[5, 301, 303, 41, 226, 17, 346],⟨areaIndex (0,2,7),true,(56313/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,0,4, false⟩,[6, 302, 304, 42, 345, 344, 292],⟨areaIndex (0,4,7),false,(387539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,1,2, false⟩,[7, 303, 305, 43, 31, 45, 337],⟨areaIndex (1,2,7),true,(175511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,2,4, false⟩,[8, 304, 306, 44, 328, 33, 277],⟨areaIndex (2,4,7),true,(11851/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,2,9, false⟩,[9, 305, 307, 45, 30, 19],⟨areaIndex (2,7,9),true,(2381/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[10, 306, 308, 46, 28, 27],⟨areaIndex (3,7,9),true,(138691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[11, 307, 309, 47, 315, 27],⟨areaIndex (4,7,9),true,(152783/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(152783/1000000)⟩, ⟨areaIndex (3,7,9),true,(138691/1000000)⟩, ⟨areaIndex (2,7,9),true,(2381/25000)⟩,
   ⟨areaIndex (2,4,7),true,(11851/125000)⟩, ⟨areaIndex (1,2,7),true,(175511/1000000)⟩, ⟨areaIndex (0,4,7),false,(387539/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(56313/200000)⟩, ⟨areaIndex (2,5,7),true,(85323/500000)⟩, ⟨areaIndex (0,1,7),true,(127131/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(149467/1000000)⟩, ⟨areaIndex (2,3,6),false,(355023/500000)⟩, ⟨areaIndex (1,6,9),false,(428801/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 47,[16, 39, 0],⟨areaIndex (0,4,9),true,(151221/250000)⟩⟩, .regular ⟨.polynomial 82,[57, 46, 28],⟨areaIndex (0,5,9),true,(760411/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[52, 339, 21],⟨areaIndex (1,2,5),true,(465221/1000000)⟩⟩, .regular ⟨.polynomial 48,[47, 41, 3],⟨areaIndex (1,4,9),true,(259571/500000)⟩⟩,
   .regular ⟨.polynomial 49,[341, 27, 52],⟨areaIndex (1,5,7),true,(507153/1000000)⟩⟩, .regular ⟨.polynomial 70,[342, 54, 32],⟨areaIndex (1,5,9),true,(812291/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 333, 15],⟨areaIndex (2,4,8),true,(13491/40000)⟩⟩, .regular ⟨.polynomial 51,[14, 9, 317],⟨areaIndex (2,5,9),true,(179443/500000)⟩⟩,
   .regular ⟨.polynomial 84,[335, 10, 315],⟨areaIndex (2,8,9),true,(7031/25000)⟩⟩, .regular ⟨.polynomial 71,[22, 10, 317],⟨areaIndex (3,6,9),true,(99589/250000)⟩⟩,
   .regular ⟨.polynomial 72,[25, 10, 318],⟨areaIndex (4,6,9),true,(455547/1000000)⟩⟩, .regular ⟨.polynomial 93,[375, 57, 371, 368, 32],⟨areaIndex (0,1,3),true,(180863/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(180863/1000000)⟩, ⟨areaIndex (4,6,9),true,(455547/1000000)⟩, ⟨areaIndex (3,6,9),true,(99589/250000)⟩,
   ⟨areaIndex (2,8,9),true,(7031/25000)⟩, ⟨areaIndex (2,5,9),true,(179443/500000)⟩, ⟨areaIndex (2,4,8),true,(13491/40000)⟩,
   ⟨areaIndex (1,5,9),true,(812291/1000000)⟩, ⟨areaIndex (1,5,7),true,(507153/1000000)⟩, ⟨areaIndex (1,4,9),true,(259571/500000)⟩,
   ⟨areaIndex (1,2,5),true,(465221/1000000)⟩, ⟨areaIndex (0,5,9),true,(760411/1000000)⟩, ⟨areaIndex (0,4,9),true,(151221/250000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 53,[376, 362, 372, 368, 33],⟨areaIndex (0,1,4),true,(29783/125000)⟩⟩, .regular ⟨.polynomial 3,[345, 340, 16, 70, 295],⟨areaIndex (2,5,7),true,(42811/250000)⟩⟩,
   .regular ⟨.polynomial 73,[370, 329, 364, 7, 34],⟨areaIndex (0,4,8),true,(18331/125000)⟩⟩, .regular ⟨.polynomial 6,[8, 336, 40, 337, 301],⟨areaIndex (4,8,9),true,(210321/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[249, 325, 363, 8, 313],⟨areaIndex (2,5,8),true,(4361/25000)⟩⟩, .regular ⟨.polynomial 75,[377, 44, 62, 354, 28],⟨areaIndex (0,5,6),true,(68197/500000)⟩⟩,
   .regular ⟨.polynomial 85,[24, 236, 61, 21, 23],⟨areaIndex (2,3,7),true,(22411/200000)⟩⟩, .regular ⟨.polynomial 9,[352, 3, 10, 340, 300],⟨areaIndex (3,8,9),true,(109279/500000)⟩⟩,
   .regular ⟨.polynomial 86,[12, 328, 42, 330, 32],⟨areaIndex (2,7,9),true,(95581/1000000)⟩⟩, .regular ⟨.polynomial 10,[51, 329, 11, 331, 33],⟨areaIndex (3,7,9),true,(17469/125000)⟩⟩,
   .regular ⟨.polynomial 11,[338, 330, 11, 332, 34],⟨areaIndex (4,7,9),true,(76991/500000)⟩⟩, .regular ⟨.polynomial 76,[20, 373, 42, 10, 360, 379, 322],⟨areaIndex (1,2,6),true,(207321/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(207321/1000000)⟩, ⟨areaIndex (4,7,9),true,(76991/500000)⟩, ⟨areaIndex (3,7,9),true,(17469/125000)⟩,
   ⟨areaIndex (2,7,9),true,(95581/1000000)⟩, ⟨areaIndex (3,8,9),true,(109279/500000)⟩, ⟨areaIndex (2,3,7),true,(22411/200000)⟩,
   ⟨areaIndex (0,5,6),true,(68197/500000)⟩, ⟨areaIndex (2,5,8),true,(4361/25000)⟩, ⟨areaIndex (4,8,9),true,(210321/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(18331/125000)⟩, ⟨areaIndex (2,5,7),true,(42811/250000)⟩, ⟨areaIndex (0,1,4),true,(29783/125000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 58,[361, 23, 51, 11, 18, 374, 323],⟨areaIndex (1,6,9),true,(305583/1000000)⟩⟩, .regular ⟨.polynomial 77,[333, 376, 335, 375, 52, 41, 323],⟨areaIndex (5,6,7),true,(11863/50000)⟩⟩,
   .regular ⟨.polynomial 78,[333, 376, 52, 42, 334, 11, 324],⟨areaIndex (6,7,8),true,(35169/250000)⟩⟩, .regular ⟨.polynomial 87,[368, 9, 351, 387, 367, 377, 316],⟨areaIndex (0,3,6),true,(789/6250)⟩⟩,
   .regular ⟨.polynomial 59,[344, 388, 22, 378, 24, 10, 317],⟨areaIndex (0,6,9),true,(53753/250000)⟩⟩, .regular ⟨.polynomial 79,[364, 24, 353, 33, 361, 368, 261],⟨areaIndex (1,4,7),true,(174301/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[18, 340, 369, 28, 38, 60, 317],⟨areaIndex (0,3,7),true,(147187/1000000)⟩⟩, .regular ⟨.polynomial 20,[18, 58, 381, 25, 391, 347, 328],⟨areaIndex (1,4,6),true,(30707/125000)⟩⟩,
   .regular ⟨.polynomial 63,[265, 340, 24, 46, 385, 6, 329],⟨areaIndex (2,6,7),true,(43527/250000)⟩⟩, .regular ⟨.polynomial 26,[368, 340, 354, 360, 366, 42, 314],⟨areaIndex (3,7,8),true,(33523/200000)⟩⟩,
   .regular ⟨.polynomial 29,[385, 342, 16, 11, 384, 344, 69],⟨areaIndex (0,7,9),true,(11073/62500)⟩⟩, .regular ⟨.polynomial 30,[373, 343, 372, 12, 3, 345, 70],⟨areaIndex (1,7,9),true,(99587/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(99587/500000)⟩, ⟨areaIndex (0,7,9),true,(11073/62500)⟩, ⟨areaIndex (3,7,8),true,(33523/200000)⟩,
   ⟨areaIndex (2,6,7),true,(43527/250000)⟩, ⟨areaIndex (1,4,6),true,(30707/125000)⟩, ⟨areaIndex (0,3,7),true,(147187/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(174301/1000000)⟩, ⟨areaIndex (0,6,9),true,(53753/250000)⟩, ⟨areaIndex (0,3,6),true,(789/6250)⟩,
   ⟨areaIndex (6,7,8),true,(35169/250000)⟩, ⟨areaIndex (5,6,7),true,(11863/50000)⟩, ⟨areaIndex (1,6,9),true,(305583/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 65,[392, 57, 386],⟨areaIndex (2,4,6),true,(538853/1000000)⟩⟩, .regular ⟨.polynomial 94,[19, 51, 11],⟨areaIndex (0,5,7),true,(247939/500000)⟩⟩,
   .regular ⟨.polynomial 95,[20, 335, 9],⟨areaIndex (5,6,9),false,(526149/1000000)⟩⟩, .regular ⟨.polynomial 32,[336, 4, 349],⟨areaIndex (0,5,7),false,(607387/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[16, 377, 59],⟨areaIndex (1,2,5),true,(470927/1000000)⟩⟩, .regular ⟨.polynomial 81,[330, 9, 378],⟨areaIndex (4,5,6),false,(21073/40000)⟩⟩,
   .regular ⟨.polynomial 35,[379, 65, 16],⟨areaIndex (1,5,7),true,(509471/1000000)⟩⟩, .regular ⟨.polynomial 90,[29, 22, 353],⟨areaIndex (2,5,9),true,(14393/40000)⟩⟩,
   .regular ⟨.polynomial 91,[371, 23, 351],⟨areaIndex (2,8,9),true,(281581/1000000)⟩⟩, .regular ⟨.polynomial 37,[364, 11, 356],⟨areaIndex (3,5,7),true,(70723/200000)⟩⟩,
   .regular ⟨.polynomial 38,[365, 26, 355],⟨areaIndex (3,5,9),true,(202279/500000)⟩⟩, .regular ⟨.polynomial 92,[60, 25, 355],⟨areaIndex (3,6,9),true,(399417/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(399417/1000000)⟩, ⟨areaIndex (3,5,9),true,(202279/500000)⟩, ⟨areaIndex (3,5,7),true,(70723/200000)⟩,
   ⟨areaIndex (2,8,9),true,(281581/1000000)⟩, ⟨areaIndex (2,5,9),true,(14393/40000)⟩, ⟨areaIndex (1,5,7),true,(509471/1000000)⟩,
   ⟨areaIndex (4,5,6),false,(21073/40000)⟩, ⟨areaIndex (1,2,5),true,(470927/1000000)⟩, ⟨areaIndex (0,5,7),false,(607387/1000000)⟩,
   ⟨areaIndex (5,6,9),false,(526149/1000000)⟩, ⟨areaIndex (0,5,7),true,(247939/500000)⟩, ⟨areaIndex (2,4,6),true,(538853/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 68,[63, 25, 356],⟨areaIndex (4,6,9),true,(228373/500000)⟩⟩, .regular ⟨.polynomial 40,[23, 359, 357],⟨areaIndex (5,6,9),true,(21163/50000)⟩⟩,
   .regular ⟨.polynomial 69,[23, 358, 357],⟨areaIndex (6,8,9),true,(81669/250000)⟩⟩, .support 41 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [6, 333] ⟨areaIndex (2,4,9),true,(34217/250000)⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[351, 69, 34, 402, 408, 285],⟨areaIndex (0,2,6),true,(113499/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[352, 70, 35, 403, 61, 23, 10],⟨areaIndex (1,6,7),true,(91209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,2,9, false⟩,[353, 71, 36, 404, 407, 2, 10],⟨areaIndex (2,6,9),true,(47601/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, true⟩,[352, 5, 26, 37, 357, 356],⟨areaIndex (0,2,6),false,(341117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,9, true⟩,[353, 6, 27, 38, 353],⟨areaIndex (0,6,9),false,(317901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,2,3, true⟩,[354, 7, 28, 39, 361, 289, 390],⟨areaIndex (2,3,6),false,(352231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,2,4, true⟩,[355, 8, 29, 40, 361, 342, 6],⟨areaIndex (2,4,6),false,(709691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,2,5, false⟩,[356, 9, 30, 41, 292, 339],⟨areaIndex (2,5,6),true,(22321/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(22321/125000)⟩, ⟨areaIndex (2,4,6),false,(709691/1000000)⟩, ⟨areaIndex (2,3,6),false,(352231/500000)⟩,
   ⟨areaIndex (0,6,9),false,(317901/1000000)⟩, ⟨areaIndex (0,2,6),false,(341117/1000000)⟩, ⟨areaIndex (2,6,9),true,(47601/250000)⟩,
   ⟨areaIndex (1,6,7),true,(91209/500000)⟩, ⟨areaIndex (0,2,6),true,(113499/500000)⟩, ⟨areaIndex (2,4,9),true,(34217/250000)⟩,
   ⟨areaIndex (6,8,9),true,(81669/250000)⟩, ⟨areaIndex (5,6,9),true,(21163/50000)⟩, ⟨areaIndex (4,6,9),true,(228373/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[357, 10, 31, 42, 330, 384, 381],⟨areaIndex (3,4,6),true,(35289/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[358, 11, 32, 43, 412, 377],⟨areaIndex (4,5,6),true,(20057/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,4, false⟩,[359, 372, 27, 24, 418, 394, 343],⟨areaIndex (2,4,7),true,(98697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[358, 44, 402, 67, 50, 419, 333],⟨areaIndex (0,4,7),true,(35153/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,6, true⟩,[358, 1, 34, 68, 424, 11, 414],⟨areaIndex (0,6,7),true,(123751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[355, 43, 29, 404, 33, 4, 16],⟨areaIndex (4,6,7),true,(13267/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[355, 4, 403, 34, 405, 284, 20],⟨areaIndex (3,6,7),true,(33671/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,1,9, true⟩,[354, 17, 42, 404, 354],⟨areaIndex (1,6,9),false,(426483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[10, 1, 35, 49, 61, 390, 383],⟨areaIndex (4,7,8),true,(151377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,0,1, false⟩,[10, 3, 36, 6, 433, 56, 429],⟨areaIndex (0,1,7),true,(128637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[352, 1, 397, 7, 402, 53],⟨areaIndex (2,5,7),true,(172637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,0,2, false⟩,[32, 379, 381, 45, 304, 18, 424],⟨areaIndex (0,2,7),true,(17733/62500)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(17733/62500)⟩, ⟨areaIndex (2,5,7),true,(172637/1000000)⟩, ⟨areaIndex (0,1,7),true,(128637/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(151377/1000000)⟩, ⟨areaIndex (1,6,9),false,(426483/1000000)⟩, ⟨areaIndex (3,6,7),true,(33671/200000)⟩,
   ⟨areaIndex (4,6,7),true,(13267/62500)⟩, ⟨areaIndex (0,6,7),true,(123751/1000000)⟩, ⟨areaIndex (0,4,7),true,(35153/125000)⟩,
   ⟨areaIndex (2,4,7),true,(98697/1000000)⟩, ⟨areaIndex (4,5,6),true,(20057/50000)⟩, ⟨areaIndex (3,4,6),true,(35289/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(5,6,9), 7,0,4, false⟩,[33, 380, 382, 46, 423, 422, 370],⟨areaIndex (0,4,7),false,(381927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,1,2, false⟩,[34, 381, 383, 47, 32, 49, 415],⟨areaIndex (1,2,7),true,(180007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,2,4, false⟩,[35, 382, 384, 48, 406, 37, 355],⟨areaIndex (2,4,7),true,(49903/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,2,9, false⟩,[36, 383, 385, 49, 31, 20],⟨areaIndex (2,7,9),true,(12157/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[37, 384, 386, 50, 29, 28],⟨areaIndex (3,7,9),true,(142107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[38, 385, 387, 51, 393, 28],⟨areaIndex (4,7,9),true,(156259/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[47, 43, 1],⟨areaIndex (0,3,9),true,(233231/500000)⟩⟩, .regular ⟨.polynomial 47,[15, 44, 1],⟨areaIndex (0,4,9),true,(614651/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[62, 51, 30],⟨areaIndex (0,5,9),true,(387333/500000)⟩⟩, .regular ⟨.polynomial 83,[57, 418, 21],⟨areaIndex (1,2,5),true,(478889/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[50, 419, 20],⟨areaIndex (1,4,5),true,(184949/250000)⟩⟩, .regular ⟨.polynomial 48,[53, 47, 5],⟨areaIndex (1,4,9),true,(264867/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(264867/500000)⟩, ⟨areaIndex (1,4,5),true,(184949/250000)⟩, ⟨areaIndex (1,2,5),true,(478889/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(387333/500000)⟩, ⟨areaIndex (0,4,9),true,(614651/1000000)⟩, ⟨areaIndex (0,3,9),true,(233231/500000)⟩,
   ⟨areaIndex (4,7,9),true,(156259/1000000)⟩, ⟨areaIndex (3,7,9),true,(142107/1000000)⟩, ⟨areaIndex (2,7,9),true,(12157/125000)⟩,
   ⟨areaIndex (2,4,7),true,(49903/500000)⟩, ⟨areaIndex (1,2,7),true,(180007/1000000)⟩, ⟨areaIndex (0,4,7),false,(381927/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 49,[421, 30, 58],⟨areaIndex (1,5,7),true,(256339/500000)⟩⟩, .regular ⟨.polynomial 70,[422, 60, 35],⟨areaIndex (1,5,9),true,(821843/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 413, 17],⟨areaIndex (2,4,8),true,(344183/1000000)⟩⟩, .regular ⟨.polynomial 51,[16, 11, 397],⟨areaIndex (2,5,9),true,(362893/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[415, 12, 395],⟨areaIndex (2,8,9),true,(35407/125000)⟩⟩, .regular ⟨.polynomial 71,[22, 12, 397],⟨areaIndex (3,6,9),true,(201731/500000)⟩⟩,
   .regular ⟨.polynomial 72,[24, 12, 398],⟨areaIndex (4,6,9),true,(461531/1000000)⟩⟩, .regular ⟨.polynomial 53,[455, 441, 451, 447, 35],⟨areaIndex (0,1,4),true,(120481/500000)⟩⟩,
   .regular ⟨.polynomial 97,[452, 13, 450, 64, 35],⟨areaIndex (0,1,3),true,(186119/1000000)⟩⟩, .regular ⟨.polynomial 3,[425, 420, 18, 76, 375],⟨areaIndex (2,5,7),true,(34601/200000)⟩⟩,
   .regular ⟨.polynomial 73,[450, 409, 444, 7, 35],⟨areaIndex (0,4,8),true,(29747/200000)⟩⟩, .regular ⟨.polynomial 6,[8, 416, 43, 417, 381],⟨areaIndex (4,8,9),true,(42777/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(42777/200000)⟩, ⟨areaIndex (0,4,8),true,(29747/200000)⟩, ⟨areaIndex (2,5,7),true,(34601/200000)⟩,
   ⟨areaIndex (0,1,3),true,(186119/1000000)⟩, ⟨areaIndex (0,1,4),true,(120481/500000)⟩, ⟨areaIndex (4,6,9),true,(461531/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(201731/500000)⟩, ⟨areaIndex (2,8,9),true,(35407/125000)⟩, ⟨areaIndex (2,5,9),true,(362893/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(344183/1000000)⟩, ⟨areaIndex (1,5,9),true,(821843/1000000)⟩, ⟨areaIndex (1,5,7),true,(256339/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 98,[329, 407, 443, 2, 56],⟨areaIndex (2,5,8),true,(176531/1000000)⟩⟩, .regular ⟨.polynomial 75,[457, 47, 68, 434, 29],⟨areaIndex (0,5,6),true,(139183/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[26, 316, 67, 23, 25],⟨areaIndex (2,3,7),true,(58557/500000)⟩⟩, .regular ⟨.polynomial 9,[432, 3, 10, 420, 380],⟨areaIndex (3,8,9),true,(221039/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[12, 408, 45, 410, 61],⟨areaIndex (2,7,9),true,(48899/500000)⟩⟩, .regular ⟨.polynomial 10,[54, 409, 11, 411, 62],⟨areaIndex (3,7,9),true,(71411/500000)⟩⟩,
   .regular ⟨.polynomial 11,[418, 410, 11, 412, 63],⟨areaIndex (4,7,9),true,(31421/200000)⟩⟩, .regular ⟨.polynomial 76,[21, 453, 43, 11, 440, 459, 402],⟨areaIndex (1,2,6),true,(212127/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[441, 24, 54, 12, 18, 454, 403],⟨areaIndex (1,6,9),true,(310179/1000000)⟩⟩, .regular ⟨.polynomial 77,[413, 456, 415, 455, 55, 41, 403],⟨areaIndex (5,6,7),true,(29813/125000)⟩⟩,
   .regular ⟨.polynomial 78,[413, 456, 55, 42, 414, 11, 404],⟨areaIndex (6,7,8),true,(141883/1000000)⟩⟩, .regular ⟨.polynomial 87,[448, 9, 431, 467, 447, 457, 396],⟨areaIndex (0,3,6),true,(126819/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(126819/1000000)⟩, ⟨areaIndex (6,7,8),true,(141883/1000000)⟩, ⟨areaIndex (5,6,7),true,(29813/125000)⟩,
   ⟨areaIndex (1,6,9),true,(310179/1000000)⟩, ⟨areaIndex (1,2,6),true,(212127/1000000)⟩, ⟨areaIndex (4,7,9),true,(31421/200000)⟩,
   ⟨areaIndex (3,7,9),true,(71411/500000)⟩, ⟨areaIndex (2,7,9),true,(48899/500000)⟩, ⟨areaIndex (3,8,9),true,(221039/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(58557/500000)⟩, ⟨areaIndex (0,5,6),true,(139183/1000000)⟩, ⟨areaIndex (2,5,8),true,(176531/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 59,[424, 468, 22, 458, 24, 10, 397],⟨areaIndex (0,6,9),true,(43883/200000)⟩⟩, .regular ⟨.polynomial 79,[444, 24, 433, 35, 441, 448, 341],⟨areaIndex (1,4,7),true,(87791/500000)⟩⟩,
   .regular ⟨.polynomial 88,[17, 420, 449, 29, 40, 63, 397],⟨areaIndex (0,3,7),true,(149981/1000000)⟩⟩, .regular ⟨.polynomial 20,[19, 61, 461, 25, 471, 427, 408],⟨areaIndex (1,4,6),true,(124299/500000)⟩⟩,
   .regular ⟨.polynomial 63,[345, 420, 24, 47, 465, 6, 409],⟨areaIndex (2,6,7),true,(175563/1000000)⟩⟩, .regular ⟨.polynomial 26,[448, 420, 434, 440, 446, 44, 394],⟨areaIndex (3,7,8),true,(33693/200000)⟩⟩,
   .regular ⟨.polynomial 29,[465, 422, 16, 11, 464, 424, 72],⟨areaIndex (0,7,9),true,(90217/500000)⟩⟩, .regular ⟨.polynomial 30,[32, 423, 452, 12, 3, 425, 73],⟨areaIndex (1,7,9),true,(101107/500000)⟩⟩,
   .regular ⟨.polynomial 65,[472, 60, 466],⟨areaIndex (2,4,6),true,(135679/250000)⟩⟩, .regular ⟨.polynomial 99,[468, 53, 77],⟨areaIndex (4,5,7),true,(367837/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[469, 38, 415],⟨areaIndex (4,5,9),true,(53887/125000)⟩⟩, .regular ⟨.polynomial 94,[21, 54, 13],⟨areaIndex (0,5,7),true,(250719/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(250719/500000)⟩, ⟨areaIndex (4,5,9),true,(53887/125000)⟩, ⟨areaIndex (4,5,7),true,(367837/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(135679/250000)⟩, ⟨areaIndex (1,7,9),true,(101107/500000)⟩, ⟨areaIndex (0,7,9),true,(90217/500000)⟩,
   ⟨areaIndex (3,7,8),true,(33693/200000)⟩, ⟨areaIndex (2,6,7),true,(175563/1000000)⟩, ⟨areaIndex (1,4,6),true,(124299/500000)⟩,
   ⟨areaIndex (0,3,7),true,(149981/1000000)⟩, ⟨areaIndex (1,4,7),true,(87791/500000)⟩, ⟨areaIndex (0,6,9),true,(43883/200000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 95,[22, 417, 11],⟨areaIndex (5,6,9),false,(518957/1000000)⟩⟩, .regular ⟨.polynomial 32,[418, 6, 431],⟨areaIndex (0,5,7),false,(604121/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[18, 459, 62],⟨areaIndex (1,2,5),true,(96739/200000)⟩⟩, .regular ⟨.polynomial 81,[412, 11, 460],⟨areaIndex (4,5,6),false,(523883/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[461, 70, 18],⟨areaIndex (1,5,7),true,(256961/500000)⟩⟩, .regular ⟨.polynomial 101,[462, 20, 75],⟨areaIndex (1,5,9),true,(826439/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[32, 25, 436],⟨areaIndex (2,5,9),true,(363803/1000000)⟩⟩, .regular ⟨.polynomial 91,[454, 26, 434],⟨areaIndex (2,8,9),true,(141899/500000)⟩⟩,
   .regular ⟨.polynomial 37,[447, 14, 439],⟨areaIndex (3,5,7),true,(70893/200000)⟩⟩, .regular ⟨.polynomial 38,[448, 29, 438],⟨areaIndex (3,5,9),true,(407039/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[63, 28, 438],⟨areaIndex (3,6,9),true,(404177/1000000)⟩⟩, .regular ⟨.polynomial 68,[65, 28, 439],⟨areaIndex (4,6,9),true,(462377/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(462377/1000000)⟩, ⟨areaIndex (3,6,9),true,(404177/1000000)⟩, ⟨areaIndex (3,5,9),true,(407039/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(70893/200000)⟩, ⟨areaIndex (2,8,9),true,(141899/500000)⟩, ⟨areaIndex (2,5,9),true,(363803/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(826439/1000000)⟩, ⟨areaIndex (1,5,7),true,(256961/500000)⟩, ⟨areaIndex (4,5,6),false,(523883/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(96739/200000)⟩, ⟨areaIndex (0,5,7),false,(604121/1000000)⟩, ⟨areaIndex (5,6,9),false,(518957/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 40,[11, 442, 440],⟨areaIndex (5,6,7),false,(332957/1000000)⟩⟩, .regular ⟨.polynomial 40,[27, 443, 441],⟨areaIndex (5,6,9),true,(53063/125000)⟩⟩,
   .regular ⟨.polynomial 69,[27, 442, 441],⟨areaIndex (6,8,9),true,(327883/1000000)⟩⟩, .support 41 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [7, 417] ⟨areaIndex (2,4,9),true,(27589/200000)⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[435, 74, 38, 486, 492, 369],⟨areaIndex (0,2,6),true,(114951/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[436, 75, 39, 487, 67, 27, 12],⟨areaIndex (1,6,7),true,(184417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,2,9, false⟩,[437, 76, 40, 488, 491, 2, 11],⟨areaIndex (2,6,9),true,(38309/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, true⟩,[436, 5, 30, 41, 441, 440],⟨areaIndex (0,2,6),false,(10593/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,9, true⟩,[437, 6, 31, 42, 437],⟨areaIndex (0,6,9),false,(78467/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,2,3, true⟩,[438, 7, 32, 43, 445, 373, 474],⟨areaIndex (2,3,6),false,(140229/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,2,4, true⟩,[439, 8, 33, 44, 445, 426, 6],⟨areaIndex (2,4,6),false,(141267/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,2,5, false⟩,[440, 9, 34, 45, 376, 423],⟨areaIndex (2,5,6),true,(183237/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(183237/1000000)⟩, ⟨areaIndex (2,4,6),false,(141267/200000)⟩, ⟨areaIndex (2,3,6),false,(140229/200000)⟩,
   ⟨areaIndex (0,6,9),false,(78467/250000)⟩, ⟨areaIndex (0,2,6),false,(10593/31250)⟩, ⟨areaIndex (2,6,9),true,(38309/200000)⟩,
   ⟨areaIndex (1,6,7),true,(184417/1000000)⟩, ⟨areaIndex (0,2,6),true,(114951/500000)⟩, ⟨areaIndex (2,4,9),true,(27589/200000)⟩,
   ⟨areaIndex (6,8,9),true,(327883/1000000)⟩, ⟨areaIndex (5,6,9),true,(53063/125000)⟩, ⟨areaIndex (5,6,7),false,(332957/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[441, 10, 35, 46, 414, 468, 465],⟨areaIndex (3,4,6),true,(70649/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[442, 11, 36, 47, 496, 26],⟨areaIndex (4,5,6),true,(80817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,4, false⟩,[443, 456, 31, 26, 502, 478, 427],⟨areaIndex (2,4,7),true,(102419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[442, 48, 486, 73, 55, 503, 417],⟨areaIndex (0,4,7),true,(141009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,6, true⟩,[442, 1, 38, 74, 508, 11, 498],⟨areaIndex (0,6,7),true,(15581/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[439, 47, 33, 488, 37, 4, 17],⟨areaIndex (4,6,7),true,(107203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[439, 4, 487, 38, 489, 368, 21],⟨areaIndex (3,6,7),true,(33897/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,1,9, true⟩,[438, 17, 46, 488, 438],⟨areaIndex (1,6,9),false,(425239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[10, 1, 39, 53, 65, 474, 467],⟨areaIndex (4,7,8),true,(153717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,0,1, false⟩,[10, 3, 40, 6, 517, 61, 513],⟨areaIndex (0,1,7),true,(8111/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[436, 1, 481, 7, 486, 57],⟨areaIndex (2,5,7),true,(174279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,0,2, false⟩,[34, 463, 465, 49, 388, 18, 508],⟨areaIndex (0,2,7),true,(71397/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(71397/250000)⟩, ⟨areaIndex (2,5,7),true,(174279/1000000)⟩, ⟨areaIndex (0,1,7),true,(8111/62500)⟩,
   ⟨areaIndex (4,7,8),true,(153717/1000000)⟩, ⟨areaIndex (1,6,9),false,(425239/1000000)⟩, ⟨areaIndex (3,6,7),true,(33897/200000)⟩,
   ⟨areaIndex (4,6,7),true,(107203/500000)⟩, ⟨areaIndex (0,6,7),true,(15581/125000)⟩, ⟨areaIndex (0,4,7),true,(141009/500000)⟩,
   ⟨areaIndex (2,4,7),true,(102419/1000000)⟩, ⟨areaIndex (4,5,6),true,(80817/200000)⟩, ⟨areaIndex (3,4,6),true,(70649/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(5,6,9), 7,0,4, false⟩,[35, 464, 466, 50, 507, 506, 454],⟨areaIndex (0,4,7),false,(376051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,1,2, false⟩,[36, 465, 467, 51, 34, 53, 499],⟨areaIndex (1,2,7),true,(92181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,1,9, false⟩,[37, 466, 468, 52, 32, 53],⟨areaIndex (1,7,9),true,(25461/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,2,4, false⟩,[38, 467, 469, 53, 491, 42, 440],⟨areaIndex (2,4,7),true,(5239/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,2,9, false⟩,[39, 468, 470, 54, 33, 21],⟨areaIndex (2,7,9),true,(99521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[40, 469, 471, 55, 31, 30],⟨areaIndex (3,7,9),true,(72687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[41, 470, 472, 56, 43, 30],⟨areaIndex (4,7,9),true,(32023/200000)⟩⟩, .regular ⟨.polynomial 45,[52, 48, 1],⟨areaIndex (0,3,9),true,(475789/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[16, 49, 1],⟨areaIndex (0,4,9),true,(622567/1000000)⟩⟩, .regular ⟨.polynomial 82,[67, 56, 31],⟨areaIndex (0,5,9),true,(391551/500000)⟩⟩,
   .regular ⟨.polynomial 83,[62, 503, 22],⟨areaIndex (1,2,5),true,(122091/250000)⟩⟩, .regular ⟨.polynomial 96,[55, 504, 21],⟨areaIndex (1,4,5),true,(745683/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(745683/1000000)⟩, ⟨areaIndex (1,2,5),true,(122091/250000)⟩, ⟨areaIndex (0,5,9),true,(391551/500000)⟩,
   ⟨areaIndex (0,4,9),true,(622567/1000000)⟩, ⟨areaIndex (0,3,9),true,(475789/1000000)⟩, ⟨areaIndex (4,7,9),true,(32023/200000)⟩,
   ⟨areaIndex (3,7,9),true,(72687/500000)⟩, ⟨areaIndex (2,7,9),true,(99521/1000000)⟩, ⟨areaIndex (2,4,7),true,(5239/50000)⟩,
   ⟨areaIndex (1,7,9),true,(25461/125000)⟩, ⟨areaIndex (1,2,7),true,(92181/500000)⟩, ⟨areaIndex (0,4,7),false,(376051/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 48,[58, 9, 5],⟨areaIndex (1,4,9),true,(107877/200000)⟩⟩, .regular ⟨.polynomial 49,[506, 31, 63],⟨areaIndex (1,5,7),true,(515921/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[507, 65, 36],⟨areaIndex (1,5,9),true,(827683/1000000)⟩⟩, .regular ⟨.polynomial 50,[11, 498, 18],⟨areaIndex (2,4,8),true,(351497/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 11, 482],⟨areaIndex (2,5,9),true,(917/2500)⟩⟩, .regular ⟨.polynomial 84,[500, 12, 480],⟨areaIndex (2,8,9),true,(285521/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[24, 11, 482],⟨areaIndex (4,6,9),true,(467521/1000000)⟩⟩, .regular ⟨.polynomial 53,[539, 525, 535, 531, 35],⟨areaIndex (0,1,4),true,(60621/250000)⟩⟩,
   .regular ⟨.polynomial 97,[536, 12, 534, 68, 35],⟨areaIndex (0,1,3),true,(38301/200000)⟩⟩, .regular ⟨.polynomial 3,[509, 504, 17, 80, 459],⟨areaIndex (2,5,7),true,(5471/31250)⟩⟩,
   .regular ⟨.polynomial 73,[534, 493, 528, 6, 35],⟨areaIndex (0,4,8),true,(30081/200000)⟩⟩, .regular ⟨.polynomial 6,[7, 500, 43, 501, 465],⟨areaIndex (4,8,9),true,(13601/62500)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(13601/62500)⟩, ⟨areaIndex (0,4,8),true,(30081/200000)⟩, ⟨areaIndex (2,5,7),true,(5471/31250)⟩,
   ⟨areaIndex (0,1,3),true,(38301/200000)⟩, ⟨areaIndex (0,1,4),true,(60621/250000)⟩, ⟨areaIndex (4,6,9),true,(467521/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(285521/1000000)⟩, ⟨areaIndex (2,5,9),true,(917/2500)⟩, ⟨areaIndex (2,4,8),true,(351497/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(827683/1000000)⟩, ⟨areaIndex (1,5,7),true,(515921/1000000)⟩, ⟨areaIndex (1,4,9),true,(107877/200000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 98,[413, 491, 527, 2, 58],⟨areaIndex (2,5,8),true,(17833/100000)⟩⟩, .regular ⟨.polynomial 75,[541, 47, 72, 518, 29],⟨areaIndex (0,5,6),true,(5633/40000)⟩⟩,
   .regular ⟨.polynomial 85,[26, 400, 71, 22, 25],⟨areaIndex (2,3,7),true,(122193/1000000)⟩⟩, .regular ⟨.polynomial 102,[54, 491, 32, 493, 50],⟨areaIndex (3,7,9),true,(146347/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[66, 492, 34, 494, 51],⟨areaIndex (4,7,9),true,(162629/1000000)⟩⟩, .regular ⟨.polynomial 9,[518, 5, 11, 506, 466],⟨areaIndex (3,8,9),true,(44741/200000)⟩⟩,
   .regular ⟨.polynomial 86,[13, 494, 47, 496, 65],⟨areaIndex (2,7,9),true,(50029/500000)⟩⟩, .regular ⟨.polynomial 76,[20, 537, 43, 11, 524, 543, 486],⟨areaIndex (1,2,6),true,(6723/31250)⟩⟩,
   .regular ⟨.polynomial 58,[525, 23, 54, 12, 17, 538, 487],⟨areaIndex (1,6,9),true,(313109/1000000)⟩⟩, .regular ⟨.polynomial 77,[497, 540, 499, 539, 55, 41, 487],⟨areaIndex (5,6,7),true,(239357/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[497, 540, 55, 42, 498, 11, 488],⟨areaIndex (6,7,8),true,(7141/50000)⟩⟩, .regular ⟨.polynomial 87,[532, 9, 515, 551, 531, 541, 480],⟨areaIndex (0,3,6),true,(127159/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(127159/1000000)⟩, ⟨areaIndex (6,7,8),true,(7141/50000)⟩, ⟨areaIndex (5,6,7),true,(239357/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(313109/1000000)⟩, ⟨areaIndex (1,2,6),true,(6723/31250)⟩, ⟨areaIndex (2,7,9),true,(50029/500000)⟩,
   ⟨areaIndex (3,8,9),true,(44741/200000)⟩, ⟨areaIndex (4,7,9),true,(162629/1000000)⟩, ⟨areaIndex (3,7,9),true,(146347/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(122193/1000000)⟩, ⟨areaIndex (0,5,6),true,(5633/40000)⟩, ⟨areaIndex (2,5,8),true,(17833/100000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 59,[73, 552, 21, 542, 23, 10, 481],⟨areaIndex (0,6,9),true,(111513/500000)⟩⟩, .regular ⟨.polynomial 16,[52, 482, 543, 22, 28, 530, 18],⟨areaIndex (0,1,5),false,(292551/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[529, 24, 518, 36, 526, 533, 426],⟨areaIndex (1,4,7),true,(176509/1000000)⟩⟩, .regular ⟨.polynomial 88,[18, 505, 534, 29, 41, 65, 482],⟨areaIndex (0,3,7),true,(6087/40000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 62, 546, 25, 556, 77, 493],⟨areaIndex (1,4,6),true,(125349/500000)⟩⟩, .regular ⟨.polynomial 63,[430, 505, 24, 48, 550, 7, 494],⟨areaIndex (2,6,7),true,(176671/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[533, 505, 519, 525, 531, 45, 479],⟨areaIndex (3,7,8),true,(33901/200000)⟩⟩, .regular ⟨.polynomial 29,[550, 507, 17, 14, 549, 509, 75],⟨areaIndex (0,7,9),true,(2866/15625)⟩⟩,
   .regular ⟨.polynomial 30,[32, 508, 537, 15, 3, 510, 76],⟨areaIndex (1,7,9),true,(51437/250000)⟩⟩, .regular ⟨.polynomial 64,[565, 7, 434],⟨areaIndex (1,2,5),true,(494449/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[558, 62, 552],⟨areaIndex (2,4,6),true,(544857/1000000)⟩⟩, .regular ⟨.polynomial 99,[554, 55, 81],⟨areaIndex (4,5,7),true,(371897/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(371897/1000000)⟩, ⟨areaIndex (2,4,6),true,(544857/1000000)⟩, ⟨areaIndex (1,2,5),true,(494449/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(51437/250000)⟩, ⟨areaIndex (0,7,9),true,(2866/15625)⟩, ⟨areaIndex (3,7,8),true,(33901/200000)⟩,
   ⟨areaIndex (2,6,7),true,(176671/1000000)⟩, ⟨areaIndex (1,4,6),true,(125349/500000)⟩, ⟨areaIndex (0,3,7),true,(6087/40000)⟩,
   ⟨areaIndex (1,4,7),true,(176509/1000000)⟩, ⟨areaIndex (0,1,5),false,(292551/1000000)⟩, ⟨areaIndex (0,6,9),true,(111513/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 100,[555, 39, 501],⟨areaIndex (4,5,9),true,(109753/250000)⟩⟩, .regular ⟨.polynomial 94,[23, 56, 15],⟨areaIndex (0,5,7),true,(50483/100000)⟩⟩,
   .regular ⟨.polynomial 95,[24, 503, 13],⟨areaIndex (5,6,9),false,(64213/125000)⟩⟩, .regular ⟨.polynomial 32,[504, 7, 517],⟨areaIndex (0,5,7),false,(601131/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[497, 11, 545],⟨areaIndex (4,5,6),false,(521783/1000000)⟩⟩, .regular ⟨.polynomial 35,[546, 71, 19],⟨areaIndex (1,5,7),true,(258387/500000)⟩⟩,
   .regular ⟨.polynomial 101,[547, 21, 76],⟨areaIndex (1,5,9),true,(830613/1000000)⟩⟩, .regular ⟨.polynomial 90,[33, 24, 521],⟨areaIndex (2,5,9),true,(36813/100000)⟩⟩,
   .regular ⟨.polynomial 91,[539, 25, 519],⟨areaIndex (2,8,9),true,(143029/500000)⟩⟩, .regular ⟨.polynomial 37,[532, 14, 524],⟨areaIndex (3,5,7),true,(71101/200000)⟩⟩,
   .regular ⟨.polynomial 38,[533, 28, 523],⟨areaIndex (3,5,9),true,(81941/200000)⟩⟩, .regular ⟨.polynomial 92,[64, 31, 523],⟨areaIndex (3,6,9),true,(6388/15625)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(6388/15625)⟩, ⟨areaIndex (3,5,9),true,(81941/200000)⟩, ⟨areaIndex (3,5,7),true,(71101/200000)⟩,
   ⟨areaIndex (2,8,9),true,(143029/500000)⟩, ⟨areaIndex (2,5,9),true,(36813/100000)⟩, ⟨areaIndex (1,5,9),true,(830613/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(258387/500000)⟩, ⟨areaIndex (4,5,6),false,(521783/1000000)⟩, ⟨areaIndex (0,5,7),false,(601131/1000000)⟩,
   ⟨areaIndex (5,6,9),false,(64213/125000)⟩, ⟨areaIndex (0,5,7),true,(50483/100000)⟩, ⟨areaIndex (4,5,9),true,(109753/250000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 68,[66, 31, 524],⟨areaIndex (4,6,9),true,(94007/200000)⟩⟩, .regular ⟨.polynomial 40,[10, 527, 525],⟨areaIndex (5,6,7),false,(40963/125000)⟩⟩,
   .regular ⟨.polynomial 40,[28, 528, 526],⟨areaIndex (5,6,9),true,(425357/1000000)⟩⟩, .regular ⟨.polynomial 69,[28, 527, 526],⟨areaIndex (6,8,9),true,(16441/50000)⟩⟩,
   .support 41 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [7, 502] ⟨areaIndex (2,4,9),true,(34761/250000)⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[520, 75, 39, 571, 577, 454],⟨areaIndex (0,2,6),true,(57903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[521, 76, 40, 572, 68, 27, 12],⟨areaIndex (1,6,7),true,(46457/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,2,9, false⟩,[522, 77, 41, 573, 576, 2, 11],⟨areaIndex (2,6,9),true,(38529/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, true⟩,[521, 5, 31, 42, 526, 525],⟨areaIndex (0,2,6),false,(33761/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,0,9, true⟩,[522, 6, 32, 43, 522],⟨areaIndex (0,6,9),false,(311373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,2,3, true⟩,[523, 7, 33, 44, 530, 458, 559],⟨areaIndex (2,3,6),false,(699179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,2,4, true⟩,[524, 8, 34, 45, 530, 511, 6],⟨areaIndex (2,4,6),false,(704281/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,6),false,(704281/1000000)⟩, ⟨areaIndex (2,3,6),false,(699179/1000000)⟩, ⟨areaIndex (0,6,9),false,(311373/1000000)⟩,
   ⟨areaIndex (0,2,6),false,(33761/100000)⟩, ⟨areaIndex (2,6,9),true,(38529/200000)⟩, ⟨areaIndex (1,6,7),true,(46457/250000)⟩,
   ⟨areaIndex (0,2,6),true,(57903/250000)⟩, ⟨areaIndex (2,4,9),true,(34761/250000)⟩, ⟨areaIndex (6,8,9),true,(16441/50000)⟩,
   ⟨areaIndex (5,6,9),true,(425357/1000000)⟩, ⟨areaIndex (5,6,7),false,(40963/125000)⟩, ⟨areaIndex (4,6,9),true,(94007/200000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,2,5, false⟩,[525, 9, 35, 46, 461, 508],⟨areaIndex (2,5,6),true,(7473/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[526, 10, 36, 47, 499, 553, 550],⟨areaIndex (3,4,6),true,(28279/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[527, 11, 37, 48, 581, 25],⟨areaIndex (4,5,6),true,(101709/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,4, false⟩,[528, 541, 31, 25, 587, 563, 512],⟨areaIndex (2,4,7),true,(52913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[527, 49, 571, 74, 56, 588, 502],⟨areaIndex (0,4,7),true,(56529/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,6, true⟩,[527, 1, 38, 75, 593, 11, 583],⟨areaIndex (0,6,7),true,(125213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[524, 50, 33, 573, 37, 4, 17],⟨areaIndex (4,6,7),true,(216727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[524, 4, 572, 38, 574, 453, 21],⟨areaIndex (3,6,7),true,(170421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,1,9, true⟩,[523, 17, 47, 573, 523],⟨areaIndex (1,6,9),false,(212193/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[10, 1, 39, 54, 65, 559, 552],⟨areaIndex (4,7,8),true,(156007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,0,1, false⟩,[10, 3, 40, 6, 602, 62, 598],⟨areaIndex (0,1,7),true,(65249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[521, 1, 566, 7, 571, 58],⟨areaIndex (2,5,7),true,(35157/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(35157/200000)⟩, ⟨areaIndex (0,1,7),true,(65249/500000)⟩, ⟨areaIndex (4,7,8),true,(156007/1000000)⟩,
   ⟨areaIndex (1,6,9),false,(212193/500000)⟩, ⟨areaIndex (3,6,7),true,(170421/1000000)⟩, ⟨areaIndex (4,6,7),true,(216727/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(125213/1000000)⟩, ⟨areaIndex (0,4,7),true,(56529/200000)⟩, ⟨areaIndex (2,4,7),true,(52913/500000)⟩,
   ⟨areaIndex (4,5,6),true,(101709/250000)⟩, ⟨areaIndex (3,4,6),true,(28279/200000)⟩, ⟨areaIndex (2,5,6),true,(7473/40000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(5,6,9), 7,0,2, false⟩,[33, 548, 550, 50, 473, 18, 593],⟨areaIndex (0,2,7),true,(57381/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,0,4, false⟩,[34, 549, 551, 51, 592, 591, 539],⟨areaIndex (0,4,7),false,(74331/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,1,2, false⟩,[35, 550, 552, 52, 40, 54, 584],⟨areaIndex (1,2,7),true,(46947/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,1,9, false⟩,[36, 551, 553, 53, 32, 54],⟨areaIndex (1,7,9),true,(207057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,2,4, false⟩,[37, 552, 554, 54, 576, 41, 525],⟨areaIndex (2,4,7),true,(54189/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,2,9, false⟩,[38, 553, 555, 55, 33, 21],⟨areaIndex (2,7,9),true,(101521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[39, 554, 556, 56, 31, 30],⟨areaIndex (3,7,9),true,(74093/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[40, 555, 557, 57, 42, 30],⟨areaIndex (4,7,9),true,(41143/250000)⟩⟩,
   .regular ⟨.polynomial 45,[52, 48, 1],⟨areaIndex (0,3,9),true,(96757/200000)⟩⟩, .regular ⟨.polynomial 47,[16, 49, 1],⟨areaIndex (0,4,9),true,(630641/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[68, 57, 31],⟨areaIndex (0,5,9),true,(98651/125000)⟩⟩, .regular ⟨.polynomial 83,[63, 588, 22],⟨areaIndex (1,2,5),true,(494961/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(494961/1000000)⟩, ⟨areaIndex (0,5,9),true,(98651/125000)⟩, ⟨areaIndex (0,4,9),true,(630641/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(96757/200000)⟩, ⟨areaIndex (4,7,9),true,(41143/250000)⟩, ⟨areaIndex (3,7,9),true,(74093/500000)⟩,
   ⟨areaIndex (2,7,9),true,(101521/1000000)⟩, ⟨areaIndex (2,4,7),true,(54189/500000)⟩, ⟨areaIndex (1,7,9),true,(207057/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(46947/250000)⟩, ⟨areaIndex (0,4,7),false,(74331/200000)⟩, ⟨areaIndex (0,2,7),true,(57381/200000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 96,[55, 589, 21],⟨areaIndex (1,4,5),true,(375267/500000)⟩⟩, .regular ⟨.polynomial 48,[58, 9, 5],⟨areaIndex (1,4,9),true,(274069/500000)⟩⟩,
   .regular ⟨.polynomial 49,[591, 31, 64],⟨areaIndex (1,5,7),true,(103637/200000)⟩⟩, .regular ⟨.polynomial 70,[592, 66, 36],⟨areaIndex (1,5,9),true,(415733/500000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 583, 18],⟨areaIndex (2,4,8),true,(71477/200000)⟩⟩, .regular ⟨.polynomial 51,[17, 11, 567],⟨areaIndex (2,5,9),true,(185153/500000)⟩⟩,
   .regular ⟨.polynomial 84,[585, 12, 565],⟨areaIndex (2,8,9),true,(287521/1000000)⟩⟩, .regular ⟨.polynomial 72,[24, 11, 567],⟨areaIndex (4,6,9),true,(474299/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[624, 610, 620, 616, 35],⟨areaIndex (0,1,4),true,(48693/200000)⟩⟩, .regular ⟨.polynomial 97,[621, 12, 619, 69, 35],⟨areaIndex (0,1,3),true,(48891/250000)⟩⟩,
   .regular ⟨.polynomial 3,[594, 589, 17, 81, 544],⟨areaIndex (2,5,7),true,(176651/1000000)⟩⟩, .regular ⟨.polynomial 73,[619, 578, 613, 6, 35],⟨areaIndex (0,4,8),true,(151621/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(151621/1000000)⟩, ⟨areaIndex (2,5,7),true,(176651/1000000)⟩, ⟨areaIndex (0,1,3),true,(48891/250000)⟩,
   ⟨areaIndex (0,1,4),true,(48693/200000)⟩, ⟨areaIndex (4,6,9),true,(474299/1000000)⟩, ⟨areaIndex (2,8,9),true,(287521/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(185153/500000)⟩, ⟨areaIndex (2,4,8),true,(71477/200000)⟩, ⟨areaIndex (1,5,9),true,(415733/500000)⟩,
   ⟨areaIndex (1,5,7),true,(103637/200000)⟩, ⟨areaIndex (1,4,9),true,(274069/500000)⟩, ⟨areaIndex (1,4,5),true,(375267/500000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 6,[7, 585, 43, 586, 550],⟨areaIndex (4,8,9),true,(110361/500000)⟩⟩, .regular ⟨.polynomial 98,[498, 576, 612, 2, 57],⟨areaIndex (2,5,8),true,(35973/200000)⟩⟩,
   .regular ⟨.polynomial 75,[626, 47, 73, 603, 29],⟨areaIndex (0,5,6),true,(71043/500000)⟩⟩, .regular ⟨.polynomial 85,[26, 485, 71, 22, 25],⟨areaIndex (2,3,7),true,(25221/200000)⟩⟩,
   .regular ⟨.polynomial 102,[54, 576, 32, 578, 50],⟨areaIndex (3,7,9),true,(149253/1000000)⟩⟩, .regular ⟨.polynomial 103,[65, 577, 34, 579, 51],⟨areaIndex (4,7,9),true,(167047/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[603, 5, 11, 591, 551],⟨areaIndex (3,8,9),true,(9039/40000)⟩⟩, .regular ⟨.polynomial 86,[13, 579, 47, 581, 64],⟨areaIndex (2,7,9),true,(20383/200000)⟩⟩,
   .regular ⟨.polynomial 76,[20, 622, 43, 11, 609, 628, 571],⟨areaIndex (1,2,6),true,(21733/100000)⟩⟩, .regular ⟨.polynomial 58,[610, 23, 54, 12, 17, 623, 572],⟨areaIndex (1,6,9),true,(157691/500000)⟩⟩,
   .regular ⟨.polynomial 77,[582, 625, 584, 624, 55, 41, 572],⟨areaIndex (5,6,7),true,(119993/500000)⟩⟩, .regular ⟨.polynomial 78,[582, 625, 55, 42, 583, 11, 573],⟨areaIndex (6,7,8),true,(17943/125000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(17943/125000)⟩, ⟨areaIndex (5,6,7),true,(119993/500000)⟩, ⟨areaIndex (1,6,9),true,(157691/500000)⟩,
   ⟨areaIndex (1,2,6),true,(21733/100000)⟩, ⟨areaIndex (2,7,9),true,(20383/200000)⟩, ⟨areaIndex (3,8,9),true,(9039/40000)⟩,
   ⟨areaIndex (4,7,9),true,(167047/1000000)⟩, ⟨areaIndex (3,7,9),true,(149253/1000000)⟩, ⟨areaIndex (2,3,7),true,(25221/200000)⟩,
   ⟨areaIndex (0,5,6),true,(71043/500000)⟩, ⟨areaIndex (2,5,8),true,(35973/200000)⟩, ⟨areaIndex (4,8,9),true,(110361/500000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 87,[617, 9, 600, 636, 616, 626, 565],⟨areaIndex (0,3,6),true,(6371/50000)⟩⟩, .regular ⟨.polynomial 59,[72, 637, 21, 627, 23, 10, 566],⟨areaIndex (0,6,9),true,(113253/500000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 567, 628, 22, 28, 615, 18],⟨areaIndex (0,1,5),false,(281493/1000000)⟩⟩, .regular ⟨.polynomial 79,[614, 24, 603, 36, 611, 618, 511],⟨areaIndex (1,4,7),true,(44299/250000)⟩⟩,
   .regular ⟨.polynomial 88,[18, 590, 619, 29, 41, 65, 567],⟨areaIndex (0,3,7),true,(153859/1000000)⟩⟩, .regular ⟨.polynomial 20,[20, 62, 631, 25, 641, 76, 578],⟨areaIndex (1,4,6),true,(252649/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[515, 590, 24, 48, 635, 7, 579],⟨areaIndex (2,6,7),true,(177541/1000000)⟩⟩, .regular ⟨.polynomial 26,[618, 590, 604, 610, 616, 45, 564],⟨areaIndex (3,7,8),true,(170523/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[635, 592, 17, 14, 634, 594, 75],⟨areaIndex (0,7,9),true,(185759/1000000)⟩⟩, .regular ⟨.polynomial 30,[32, 593, 622, 15, 3, 595, 76],⟨areaIndex (1,7,9),true,(8343/40000)⟩⟩,
   .regular ⟨.polynomial 64,[650, 7, 519],⟨areaIndex (1,2,5),true,(505507/1000000)⟩⟩, .regular ⟨.polynomial 65,[643, 62, 637],⟨areaIndex (2,4,6),true,(546223/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(546223/1000000)⟩, ⟨areaIndex (1,2,5),true,(505507/1000000)⟩, ⟨areaIndex (1,7,9),true,(8343/40000)⟩,
   ⟨areaIndex (0,7,9),true,(185759/1000000)⟩, ⟨areaIndex (3,7,8),true,(170523/1000000)⟩, ⟨areaIndex (2,6,7),true,(177541/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(252649/1000000)⟩, ⟨areaIndex (0,3,7),true,(153859/1000000)⟩, ⟨areaIndex (1,4,7),true,(44299/250000)⟩,
   ⟨areaIndex (0,1,5),false,(281493/1000000)⟩, ⟨areaIndex (0,6,9),true,(113253/500000)⟩, ⟨areaIndex (0,3,6),true,(6371/50000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 99,[639, 55, 80],⟨areaIndex (4,5,7),true,(187757/500000)⟩⟩, .regular ⟨.polynomial 100,[640, 39, 586],⟨areaIndex (4,5,9),true,(223543/500000)⟩⟩,
   .regular ⟨.polynomial 94,[23, 56, 15],⟨areaIndex (0,5,7),true,(101457/200000)⟩⟩, .regular ⟨.polynomial 95,[24, 13, 72],⟨areaIndex (0,5,9),true,(793949/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[25, 589, 14],⟨areaIndex (5,6,9),false,(508963/1000000)⟩⟩, .regular ⟨.polynomial 81,[582, 11, 630],⟨areaIndex (4,5,6),false,(64979/125000)⟩⟩,
   .regular ⟨.polynomial 35,[631, 71, 19],⟨areaIndex (1,5,7),true,(259407/500000)⟩⟩, .regular ⟨.polynomial 101,[632, 21, 76],⟨areaIndex (1,5,9),true,(833739/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[33, 24, 606],⟨areaIndex (2,5,9),true,(185783/500000)⟩⟩, .regular ⟨.polynomial 91,[624, 25, 604],⟨areaIndex (2,8,9),true,(57583/200000)⟩⟩,
   .regular ⟨.polynomial 37,[617, 14, 609],⟨areaIndex (3,5,7),true,(356523/1000000)⟩⟩, .regular ⟨.polynomial 38,[618, 28, 608],⟨areaIndex (3,5,9),true,(16479/40000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(16479/40000)⟩, ⟨areaIndex (3,5,7),true,(356523/1000000)⟩, ⟨areaIndex (2,8,9),true,(57583/200000)⟩,
   ⟨areaIndex (2,5,9),true,(185783/500000)⟩, ⟨areaIndex (1,5,9),true,(833739/1000000)⟩, ⟨areaIndex (1,5,7),true,(259407/500000)⟩,
   ⟨areaIndex (4,5,6),false,(64979/125000)⟩, ⟨areaIndex (5,6,9),false,(508963/1000000)⟩, ⟨areaIndex (0,5,9),true,(793949/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(101457/200000)⟩, ⟨areaIndex (4,5,9),true,(223543/500000)⟩, ⟨areaIndex (4,5,7),true,(187757/500000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 92,[64, 31, 608],⟨areaIndex (3,6,9),true,(206337/500000)⟩⟩, .regular ⟨.polynomial 68,[66, 31, 609],⟨areaIndex (4,6,9),true,(238387/500000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 612, 610],⟨areaIndex (5,6,7),false,(322963/1000000)⟩⟩, .regular ⟨.polynomial 40,[28, 613, 611],⟨areaIndex (5,6,9),true,(212993/500000)⟩⟩,
   .regular ⟨.polynomial 69,[28, 612, 611],⟨areaIndex (6,8,9),true,(41193/125000)⟩⟩, .support 41 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [7, 587] ⟨areaIndex (2,4,9),true,(69973/500000)⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[605, 75, 39, 656, 662, 539],⟨areaIndex (0,2,6),true,(9317/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[606, 76, 40, 657, 68, 27, 12],⟨areaIndex (1,6,7),true,(93391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,2,9, false⟩,[607, 77, 41, 658, 661, 2, 11],⟨areaIndex (2,6,9),true,(48387/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, true⟩,[606, 5, 31, 42, 611, 610],⟨areaIndex (0,2,6),false,(67317/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,5, false⟩,[607, 6, 32, 43, 607],⟨areaIndex (0,5,6),false,(225063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,0,9, true⟩,[608, 7, 33, 44, 608],⟨areaIndex (0,6,9),false,(309483/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,6,9),false,(309483/1000000)⟩, ⟨areaIndex (0,5,6),false,(225063/1000000)⟩, ⟨areaIndex (0,2,6),false,(67317/200000)⟩,
   ⟨areaIndex (2,6,9),true,(48387/250000)⟩, ⟨areaIndex (1,6,7),true,(93391/500000)⟩, ⟨areaIndex (0,2,6),true,(9317/40000)⟩,
   ⟨areaIndex (2,4,9),true,(69973/500000)⟩, ⟨areaIndex (6,8,9),true,(41193/125000)⟩, ⟨areaIndex (5,6,9),true,(212993/500000)⟩,
   ⟨areaIndex (5,6,7),false,(322963/1000000)⟩, ⟨areaIndex (4,6,9),true,(238387/500000)⟩, ⟨areaIndex (3,6,9),true,(206337/500000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,2,3, true⟩,[609, 8, 34, 45, 616, 544, 645],⟨areaIndex (2,3,6),false,(87209/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,2,4, true⟩,[610, 9, 35, 46, 616, 597, 7],⟨areaIndex (2,4,6),false,(175673/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[611, 10, 36, 47, 584, 638, 635],⟨areaIndex (3,4,6),true,(70733/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[612, 11, 37, 48, 666, 25],⟨areaIndex (4,5,6),true,(51159/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,4, false⟩,[613, 626, 31, 25, 672, 648, 597],⟨areaIndex (2,4,7),true,(108487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[612, 49, 656, 74, 56, 673, 587],⟨areaIndex (0,4,7),true,(70777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,6, true⟩,[612, 1, 38, 75, 678, 11, 668],⟨areaIndex (0,6,7),true,(31411/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[609, 50, 33, 658, 37, 4, 17],⟨areaIndex (4,6,7),true,(218769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[609, 4, 657, 38, 659, 538, 21],⟨areaIndex (3,6,7),true,(17131/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,1,9, true⟩,[608, 17, 47, 658, 608],⟨areaIndex (1,6,9),false,(423757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[9, 1, 39, 54, 65, 644, 637],⟨areaIndex (4,7,8),true,(78959/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,0,1, false⟩,[9, 3, 40, 6, 687, 62, 683],⟨areaIndex (0,1,7),true,(16377/125000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(16377/125000)⟩, ⟨areaIndex (4,7,8),true,(78959/500000)⟩, ⟨areaIndex (1,6,9),false,(423757/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(17131/100000)⟩, ⟨areaIndex (4,6,7),true,(218769/1000000)⟩, ⟨areaIndex (0,6,7),true,(31411/250000)⟩,
   ⟨areaIndex (0,4,7),true,(70777/250000)⟩, ⟨areaIndex (2,4,7),true,(108487/1000000)⟩, ⟨areaIndex (4,5,6),true,(51159/125000)⟩,
   ⟨areaIndex (3,4,6),true,(70733/500000)⟩, ⟨areaIndex (2,4,6),false,(175673/250000)⟩, ⟨areaIndex (2,3,6),false,(87209/125000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[606, 1, 651, 7, 656, 58],⟨areaIndex (2,5,7),true,(35401/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,0,2, false⟩,[32, 633, 635, 50, 558, 18, 678],⟨areaIndex (0,2,7),true,(11523/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,0,4, false⟩,[33, 634, 636, 51, 677, 676, 624],⟨areaIndex (0,4,7),false,(36761/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,0,5, false⟩,[34, 635, 637, 52, 16, 624],⟨areaIndex (0,5,7),false,(298989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,0,9, false⟩,[35, 636, 638, 53, 36, 50],⟨areaIndex (0,7,9),true,(93231/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,1,2, false⟩,[36, 637, 639, 54, 42, 56, 671],⟨areaIndex (1,2,7),true,(191093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,1,9, false⟩,[37, 638, 640, 55, 34, 56],⟨areaIndex (1,7,9),true,(52493/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,2,4, false⟩,[38, 639, 641, 56, 663, 43, 612],⟨areaIndex (2,4,7),true,(22317/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,2,9, false⟩,[39, 640, 642, 57, 35, 23],⟨areaIndex (2,7,9),true,(5163/50000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[40, 641, 643, 58, 33, 32],⟨areaIndex (3,7,9),true,(150683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,4,5, true⟩,[41, 642, 644, 59, 40, 611],⟨areaIndex (4,5,7),false,(16677/31250)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[42, 643, 645, 60, 45, 33],⟨areaIndex (4,7,9),true,(168811/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(168811/1000000)⟩, ⟨areaIndex (4,5,7),false,(16677/31250)⟩, ⟨areaIndex (3,7,9),true,(150683/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(5163/50000)⟩, ⟨areaIndex (2,4,7),true,(22317/200000)⟩, ⟨areaIndex (1,7,9),true,(52493/250000)⟩,
   ⟨areaIndex (1,2,7),true,(191093/1000000)⟩, ⟨areaIndex (0,7,9),true,(93231/500000)⟩, ⟨areaIndex (0,5,7),false,(298989/500000)⟩,
   ⟨areaIndex (0,4,7),false,(36761/100000)⟩, ⟨areaIndex (0,2,7),true,(11523/40000)⟩, ⟨areaIndex (2,5,7),true,(35401/200000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 45,[55, 7, 2],⟨areaIndex (0,3,9),true,(122751/250000)⟩⟩, .regular ⟨.polynomial 47,[19, 8, 1],⟨areaIndex (0,4,9),true,(638381/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[71, 60, 34],⟨areaIndex (0,5,9),true,(397289/500000)⟩⟩, .regular ⟨.polynomial 96,[57, 676, 23],⟨areaIndex (1,4,5),true,(754921/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[60, 9, 4],⟨areaIndex (1,4,9),true,(555979/1000000)⟩⟩, .regular ⟨.polynomial 49,[678, 33, 66],⟨areaIndex (1,5,7),true,(64971/125000)⟩⟩,
   .regular ⟨.polynomial 70,[679, 68, 38],⟨areaIndex (1,5,9),true,(13037/15625)⟩⟩, .regular ⟨.polynomial 50,[11, 670, 20],⟨areaIndex (2,4,8),true,(362503/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[19, 11, 654],⟨areaIndex (2,5,9),true,(74653/200000)⟩⟩, .regular ⟨.polynomial 84,[672, 12, 652],⟨areaIndex (2,8,9),true,(14463/50000)⟩⟩,
   .regular ⟨.polynomial 72,[26, 10, 654],⟨areaIndex (4,6,9),true,(24029/50000)⟩⟩, .regular ⟨.polynomial 53,[711, 697, 707, 703, 37],⟨areaIndex (0,1,4),true,(244207/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(244207/1000000)⟩, ⟨areaIndex (4,6,9),true,(24029/50000)⟩, ⟨areaIndex (2,8,9),true,(14463/50000)⟩,
   ⟨areaIndex (2,5,9),true,(74653/200000)⟩, ⟨areaIndex (2,4,8),true,(362503/1000000)⟩, ⟨areaIndex (1,5,9),true,(13037/15625)⟩,
   ⟨areaIndex (1,5,7),true,(64971/125000)⟩, ⟨areaIndex (1,4,9),true,(555979/1000000)⟩, ⟨areaIndex (1,4,5),true,(754921/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(397289/500000)⟩, ⟨areaIndex (0,4,9),true,(638381/1000000)⟩, ⟨areaIndex (0,3,9),true,(122751/250000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 97,[708, 11, 706, 71, 36],⟨areaIndex (0,1,3),true,(199033/1000000)⟩⟩, .regular ⟨.polynomial 3,[681, 676, 17, 83, 631],⟨areaIndex (2,5,7),true,(11129/62500)⟩⟩,
   .regular ⟨.polynomial 73,[706, 665, 700, 6, 36],⟨areaIndex (0,4,8),true,(152641/1000000)⟩⟩, .regular ⟨.polynomial 104,[11, 569, 71, 675, 16],⟨areaIndex (1,3,4),true,(180647/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 673, 46, 674, 638],⟨areaIndex (4,8,9),true,(223399/1000000)⟩⟩, .regular ⟨.polynomial 98,[586, 664, 700, 3, 25],⟨areaIndex (2,5,8),true,(45349/250000)⟩⟩,
   .regular ⟨.polynomial 75,[714, 50, 76, 691, 32],⟨areaIndex (0,5,6),true,(143199/1000000)⟩⟩, .regular ⟨.polynomial 85,[29, 573, 74, 23, 28],⟨areaIndex (2,3,7),true,(129669/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[57, 664, 35, 666, 53],⟨areaIndex (3,7,9),true,(75997/500000)⟩⟩, .regular ⟨.polynomial 103,[68, 665, 37, 667, 54],⟨areaIndex (4,7,9),true,(21391/125000)⟩⟩,
   .regular ⟨.polynomial 9,[691, 5, 12, 679, 639],⟨areaIndex (3,8,9),true,(113969/500000)⟩⟩, .regular ⟨.polynomial 86,[14, 667, 50, 669, 66],⟨areaIndex (2,7,9),true,(10357/100000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(10357/100000)⟩, ⟨areaIndex (3,8,9),true,(113969/500000)⟩, ⟨areaIndex (4,7,9),true,(21391/125000)⟩,
   ⟨areaIndex (3,7,9),true,(75997/500000)⟩, ⟨areaIndex (2,3,7),true,(129669/1000000)⟩, ⟨areaIndex (0,5,6),true,(143199/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(45349/250000)⟩, ⟨areaIndex (4,8,9),true,(223399/1000000)⟩, ⟨areaIndex (1,3,4),true,(180647/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(152641/1000000)⟩, ⟨areaIndex (2,5,7),true,(11129/62500)⟩, ⟨areaIndex (0,1,3),true,(199033/1000000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 58,[697, 22, 56, 12, 17, 710, 659],⟨areaIndex (1,6,9),true,(317303/1000000)⟩⟩, .regular ⟨.polynomial 77,[669, 712, 671, 711, 57, 43, 659],⟨areaIndex (5,6,7),true,(240451/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[669, 712, 57, 44, 670, 11, 660],⟨areaIndex (6,7,8),true,(28821/200000)⟩⟩, .regular ⟨.polynomial 87,[11, 8, 687, 723, 703, 713, 652],⟨areaIndex (0,3,6),true,(31963/250000)⟩⟩,
   .regular ⟨.polynomial 59,[74, 724, 21, 714, 23, 9, 653],⟨areaIndex (0,6,9),true,(28711/125000)⟩⟩, .regular ⟨.polynomial 16,[53, 654, 715, 22, 27, 702, 18],⟨areaIndex (0,1,5),false,(272351/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[701, 24, 690, 36, 698, 705, 598],⟨areaIndex (1,4,7),true,(17777/100000)⟩⟩, .regular ⟨.polynomial 88,[18, 677, 706, 28, 43, 67, 654],⟨areaIndex (0,3,7),true,(155271/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 64, 718, 25, 728, 78, 665],⟨areaIndex (1,4,6),true,(254347/1000000)⟩⟩, .regular ⟨.polynomial 63,[602, 677, 24, 50, 722, 7, 666],⟨areaIndex (2,6,7),true,(89123/500000)⟩⟩,
   .regular ⟨.polynomial 25,[726, 681, 721, 697, 603, 47, 654],⟨areaIndex (0,7,8),true,(286181/1000000)⟩⟩, .regular ⟨.polynomial 26,[706, 678, 692, 698, 704, 48, 652],⟨areaIndex (3,7,8),true,(171373/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(171373/1000000)⟩, ⟨areaIndex (0,7,8),true,(286181/1000000)⟩, ⟨areaIndex (2,6,7),true,(89123/500000)⟩,
   ⟨areaIndex (1,4,6),true,(254347/1000000)⟩, ⟨areaIndex (0,3,7),true,(155271/1000000)⟩, ⟨areaIndex (1,4,7),true,(17777/100000)⟩,
   ⟨areaIndex (0,1,5),false,(272351/1000000)⟩, ⟨areaIndex (0,6,9),true,(28711/125000)⟩, ⟨areaIndex (0,3,6),true,(31963/250000)⟩,
   ⟨areaIndex (6,7,8),true,(28821/200000)⟩, ⟨areaIndex (5,6,7),true,(240451/1000000)⟩, ⟨areaIndex (1,6,9),true,(317303/1000000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 30,[32, 680, 709, 14, 3, 682, 78],⟨areaIndex (1,7,9),true,(211177/1000000)⟩⟩, .regular ⟨.polynomial 65,[729, 63, 723],⟨areaIndex (2,4,6),true,(34203/62500)⟩⟩,
   .regular ⟨.polynomial 105,[607, 671, 29],⟨areaIndex (0,2,9),true,(18971/100000)⟩⟩, .regular ⟨.polynomial 99,[726, 57, 47],⟨areaIndex (4,5,7),true,(37913/100000)⟩⟩,
   .regular ⟨.polynomial 100,[727, 38, 673],⟨areaIndex (4,5,9),true,(227413/500000)⟩⟩, .regular ⟨.polynomial 95,[22, 12, 73],⟨areaIndex (0,5,9),true,(798873/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[23, 675, 13],⟨areaIndex (5,6,9),false,(126167/250000)⟩⟩, .regular ⟨.polynomial 81,[668, 10, 716],⟨areaIndex (4,5,6),false,(259067/500000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 7, 22],⟨areaIndex (1,4,9),true,(22403/40000)⟩⟩, .regular ⟨.polynomial 35,[718, 73, 19],⟨areaIndex (1,5,7),true,(520233/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[719, 21, 78],⟨areaIndex (1,5,9),true,(836289/1000000)⟩⟩, .regular ⟨.polynomial 90,[33, 23, 693],⟨areaIndex (2,5,9),true,(187317/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(187317/500000)⟩, ⟨areaIndex (1,5,9),true,(836289/1000000)⟩, ⟨areaIndex (1,5,7),true,(520233/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(22403/40000)⟩, ⟨areaIndex (4,5,6),false,(259067/500000)⟩, ⟨areaIndex (5,6,9),false,(126167/250000)⟩,
   ⟨areaIndex (0,5,9),true,(798873/1000000)⟩, ⟨areaIndex (4,5,9),true,(227413/500000)⟩, ⟨areaIndex (4,5,7),true,(37913/100000)⟩,
   ⟨areaIndex (0,2,9),true,(18971/100000)⟩, ⟨areaIndex (2,4,6),true,(34203/62500)⟩, ⟨areaIndex (1,7,9),true,(211177/1000000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 91,[711, 24, 691],⟨areaIndex (2,8,9),true,(28957/100000)⟩⟩, .regular ⟨.polynomial 37,[704, 13, 696],⟨areaIndex (3,5,7),true,(357373/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[705, 27, 695],⟨areaIndex (3,5,9),true,(206969/500000)⟩⟩, .regular ⟨.polynomial 92,[66, 30, 695],⟨areaIndex (3,6,9),true,(26019/62500)⟩⟩,
   .regular ⟨.polynomial 68,[68, 30, 696],⟨areaIndex (4,6,9),true,(482897/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 699, 697],⟨areaIndex (5,6,7),false,(79667/250000)⟩⟩,
   .regular ⟨.polynomial 40,[28, 700, 698],⟨areaIndex (5,6,9),true,(426451/1000000)⟩⟩, .regular ⟨.polynomial 69,[28, 699, 698],⟨areaIndex (6,8,9),true,(66021/200000)⟩⟩,
   .support 41 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [7, 674] ⟨areaIndex (2,4,9),true,(140751/1000000)⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[692, 77, 38, 743, 69, 26, 11],⟨areaIndex (1,6,7),true,(187489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,2,9, false⟩,[693, 78, 39, 744, 19, 1, 10],⟨areaIndex (2,6,9),true,(195771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,0,1, true⟩,[692, 4, 30, 40, 29, 700],⟨areaIndex (0,1,6),false,(18427/125000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,1,6),false,(18427/125000)⟩, ⟨areaIndex (2,6,9),true,(195771/1000000)⟩, ⟨areaIndex (1,6,7),true,(187489/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(140751/1000000)⟩, ⟨areaIndex (6,8,9),true,(66021/200000)⟩, ⟨areaIndex (5,6,9),true,(426451/1000000)⟩,
   ⟨areaIndex (5,6,7),false,(79667/250000)⟩, ⟨areaIndex (4,6,9),true,(482897/1000000)⟩, ⟨areaIndex (3,6,9),true,(26019/62500)⟩,
   ⟨areaIndex (3,5,9),true,(206969/500000)⟩, ⟨areaIndex (3,5,7),true,(357373/1000000)⟩, ⟨areaIndex (2,8,9),true,(28957/100000)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,0,2, true⟩,[693, 5, 31, 41, 698, 697],⟨areaIndex (0,2,6),false,(335757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,0,5, false⟩,[694, 6, 32, 42, 694],⟨areaIndex (0,5,6),false,(27677/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,9, true⟩,[695, 7, 33, 43, 695],⟨areaIndex (0,6,9),false,(61581/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,2,3, true⟩,[696, 8, 34, 44, 703, 631, 732],⟨areaIndex (2,3,6),false,(21761/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,2,4, true⟩,[697, 9, 35, 45, 703, 684, 7],⟨areaIndex (2,4,6),false,(140257/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[698, 10, 36, 46, 671, 725, 722],⟨areaIndex (3,4,6),true,(141519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[699, 11, 37, 47, 753, 25],⟨areaIndex (4,5,6),true,(41147/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[698, 47, 742, 73, 55, 759, 673],⟨areaIndex (0,4,7),true,(283511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[694, 47, 31, 743, 35, 2, 15],⟨areaIndex (4,6,7),true,(220633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[694, 2, 742, 36, 744, 623, 19],⟨areaIndex (3,6,7),true,(172077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,1,4, true⟩,[693, 15, 45, 743, 695, 25],⟨areaIndex (1,4,6),false,(333351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,1,9, true⟩,[694, 16, 46, 744, 694],⟨areaIndex (1,6,9),false,(105823/250000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,6,9),false,(105823/250000)⟩, ⟨areaIndex (1,4,6),false,(333351/1000000)⟩, ⟨areaIndex (3,6,7),true,(172077/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(220633/1000000)⟩, ⟨areaIndex (0,4,7),true,(283511/1000000)⟩, ⟨areaIndex (4,5,6),true,(41147/100000)⟩,
   ⟨areaIndex (3,4,6),true,(141519/1000000)⟩, ⟨areaIndex (2,4,6),false,(140257/200000)⟩, ⟨areaIndex (2,3,6),false,(21761/31250)⟩,
   ⟨areaIndex (0,6,9),false,(61581/200000)⟩, ⟨areaIndex (0,5,6),false,(27677/125000)⟩, ⟨areaIndex (0,2,6),false,(335757/1000000)⟩] ++ state55

theorem steps56_checked : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[8, 2, 38, 52, 64, 730, 723],⟨areaIndex (4,7,8),true,(159597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,0,1, false⟩,[8, 4, 39, 77, 773, 61, 769],⟨areaIndex (0,1,7),true,(16429/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[692, 1, 737, 78, 742, 56],⟨areaIndex (2,5,7),true,(178389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,0,5, false⟩,[32, 719, 721, 49, 13, 708],⟨areaIndex (0,5,7),false,(594927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,0,9, false⟩,[33, 720, 722, 50, 34, 47],⟨areaIndex (0,7,9),true,(94771/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,1,9, false⟩,[34, 721, 723, 51, 30, 52],⟨areaIndex (1,7,9),true,(212583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,2,4, false⟩,[35, 722, 724, 52, 746, 40, 695],⟨areaIndex (2,4,7),true,(14313/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,2,9, false⟩,[36, 723, 725, 53, 31, 20],⟨areaIndex (2,7,9),true,(105113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[37, 724, 726, 54, 29, 28],⟨areaIndex (3,7,9),true,(38249/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[38, 725, 727, 55, 40, 28],⟨areaIndex (4,7,9),true,(172803/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[50, 5, 1],⟨areaIndex (0,3,9),true,(497809/1000000)⟩⟩, .regular ⟨.polynomial 47,[15, 6, 1],⟨areaIndex (0,4,9),true,(20183/31250)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(20183/31250)⟩, ⟨areaIndex (0,3,9),true,(497809/1000000)⟩, ⟨areaIndex (4,7,9),true,(172803/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(38249/250000)⟩, ⟨areaIndex (2,7,9),true,(105113/1000000)⟩, ⟨areaIndex (2,4,7),true,(14313/125000)⟩,
   ⟨areaIndex (1,7,9),true,(212583/1000000)⟩, ⟨areaIndex (0,7,9),true,(94771/500000)⟩, ⟨areaIndex (0,5,7),false,(594927/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(178389/1000000)⟩, ⟨areaIndex (0,1,7),true,(16429/125000)⟩, ⟨areaIndex (4,7,8),true,(159597/1000000)⟩] ++ state56

theorem steps57_checked : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 82,[65, 55, 29],⟨areaIndex (0,5,9),true,(399669/500000)⟩⟩, .regular ⟨.polynomial 106,[50, 8, 728],⟨areaIndex (0,8,9),true,(568723/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[53, 759, 19],⟨areaIndex (1,4,5),true,(758817/1000000)⟩⟩, .regular ⟨.polynomial 48,[56, 9, 5],⟨areaIndex (1,4,9),true,(140789/250000)⟩⟩,
   .regular ⟨.polynomial 49,[761, 30, 62],⟨areaIndex (1,5,7),true,(26047/50000)⟩⟩, .regular ⟨.polynomial 70,[762, 64, 34],⟨areaIndex (1,5,9),true,(418377/500000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 753, 17],⟨areaIndex (2,4,8),true,(367101/1000000)⟩⟩, .regular ⟨.polynomial 51,[16, 11, 737],⟨areaIndex (2,5,9),true,(188251/500000)⟩⟩,
   .regular ⟨.polynomial 53,[792, 778, 788, 784, 31],⟨areaIndex (0,1,4),true,(244809/1000000)⟩⟩, .regular ⟨.polynomial 97,[789, 10, 787, 65, 30],⟨areaIndex (0,1,3),true,(50571/250000)⟩⟩,
   .regular ⟨.polynomial 107,[663, 8, 55, 777, 727],⟨areaIndex (0,2,8),true,(503097/1000000)⟩⟩, .regular ⟨.polynomial 3,[763, 758, 16, 77, 713],⟨areaIndex (2,5,7),true,(44849/250000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(44849/250000)⟩, ⟨areaIndex (0,2,8),true,(503097/1000000)⟩, ⟨areaIndex (0,1,3),true,(50571/250000)⟩,
   ⟨areaIndex (0,1,4),true,(244809/1000000)⟩, ⟨areaIndex (2,5,9),true,(188251/500000)⟩, ⟨areaIndex (2,4,8),true,(367101/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(418377/500000)⟩, ⟨areaIndex (1,5,7),true,(26047/50000)⟩, ⟨areaIndex (1,4,9),true,(140789/250000)⟩,
   ⟨areaIndex (1,4,5),true,(758817/1000000)⟩, ⟨areaIndex (0,8,9),true,(568723/1000000)⟩, ⟨areaIndex (0,5,9),true,(399669/500000)⟩] ++ state57

theorem steps58_checked : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 73,[788, 747, 782, 5, 31],⟨areaIndex (0,4,8),true,(153557/1000000)⟩⟩, .regular ⟨.polynomial 75,[793, 42, 68, 770, 25],⟨areaIndex (0,5,6),true,(144157/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[48, 742, 28, 744, 44],⟨areaIndex (3,7,9),true,(77257/500000)⟩⟩, .regular ⟨.polynomial 103,[59, 743, 30, 745, 45],⟨areaIndex (4,7,9),true,(87517/500000)⟩⟩,
   .regular ⟨.polynomial 86,[8, 744, 41, 746, 57],⟨areaIndex (2,7,9),true,(52729/500000)⟩⟩, .regular ⟨.polynomial 58,[774, 17, 46, 8, 11, 787, 736],⟨areaIndex (1,6,9),true,(159499/500000)⟩⟩,
   .regular ⟨.polynomial 77,[746, 789, 748, 788, 47, 34, 736],⟨areaIndex (5,6,7),true,(60207/250000)⟩⟩, .regular ⟨.polynomial 78,[746, 789, 47, 35, 747, 6, 737],⟨areaIndex (6,7,8),true,(144573/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[64, 800, 15, 790, 73, 6, 729],⟨areaIndex (0,6,7),true,(63163/500000)⟩⟩, .regular ⟨.polynomial 59,[64, 801, 15, 791, 17, 7, 730],⟨areaIndex (0,6,9),true,(232587/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[12, 752, 781, 21, 32, 55, 729],⟨areaIndex (0,3,7),true,(156517/1000000)⟩⟩, .regular ⟨.polynomial 20,[14, 52, 793, 17, 803, 66, 740],⟨areaIndex (1,4,6),true,(127921/500000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(127921/500000)⟩, ⟨areaIndex (0,3,7),true,(156517/1000000)⟩, ⟨areaIndex (0,6,9),true,(232587/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(63163/500000)⟩, ⟨areaIndex (6,7,8),true,(144573/1000000)⟩, ⟨areaIndex (5,6,7),true,(60207/250000)⟩,
   ⟨areaIndex (1,6,9),true,(159499/500000)⟩, ⟨areaIndex (2,7,9),true,(52729/500000)⟩, ⟨areaIndex (4,7,9),true,(87517/500000)⟩,
   ⟨areaIndex (3,7,9),true,(77257/500000)⟩, ⟨areaIndex (0,5,6),true,(144157/1000000)⟩, ⟨areaIndex (0,4,8),true,(153557/1000000)⟩] ++ state58

theorem steps59_checked : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 25,[800, 755, 795, 771, 677, 35, 728],⟨areaIndex (0,7,8),true,(287527/1000000)⟩⟩, .regular ⟨.polynomial 29,[796, 753, 11, 9, 795, 755, 65],⟨areaIndex (0,7,9),true,(189957/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 754, 783, 10, 2, 756, 66],⟨areaIndex (1,7,9),true,(106769/500000)⟩⟩, .regular ⟨.polynomial 109,[51, 797, 40],⟨areaIndex (0,1,4),false,(387767/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[804, 51, 798],⟨areaIndex (2,4,6),true,(137019/250000)⟩⟩, .regular ⟨.polynomial 105,[682, 746, 21],⟨areaIndex (0,2,9),true,(192947/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[7, 4, 15],⟨areaIndex (0,3,9),true,(125247/250000)⟩⟩, .regular ⟨.polynomial 99,[802, 47, 39],⟨areaIndex (4,5,7),true,(47823/125000)⟩⟩,
   .regular ⟨.polynomial 100,[803, 32, 749],⟨areaIndex (4,5,9),true,(462301/1000000)⟩⟩, .regular ⟨.polynomial 94,[19, 12, 14],⟨areaIndex (0,5,7),true,(511311/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[20, 12, 63],⟨areaIndex (0,5,9),true,(160639/200000)⟩⟩, .regular ⟨.polynomial 95,[21, 752, 13],⟨areaIndex (5,6,9),false,(500811/1000000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(500811/1000000)⟩, ⟨areaIndex (0,5,9),true,(160639/200000)⟩, ⟨areaIndex (0,5,7),true,(511311/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(462301/1000000)⟩, ⟨areaIndex (4,5,7),true,(47823/125000)⟩, ⟨areaIndex (0,3,9),true,(125247/250000)⟩,
   ⟨areaIndex (0,2,9),true,(192947/1000000)⟩, ⟨areaIndex (2,4,6),true,(137019/250000)⟩, ⟨areaIndex (0,1,4),false,(387767/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(106769/500000)⟩, ⟨areaIndex (0,7,9),true,(189957/1000000)⟩, ⟨areaIndex (0,7,8),true,(287527/1000000)⟩] ++ state59

theorem steps60_checked : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 111,[11, 10, 763],⟨areaIndex (0,8,9),true,(142621/250000)⟩⟩, .regular ⟨.polynomial 33,[796, 10, 22],⟨areaIndex (1,3,9),true,(115263/250000)⟩⟩,
   .regular ⟨.polynomial 81,[747, 14, 795],⟨areaIndex (4,5,6),false,(516639/1000000)⟩⟩, .regular ⟨.polynomial 101,[796, 21, 68],⟨areaIndex (1,5,9),true,(838449/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[28, 23, 770],⟨areaIndex (2,5,9),true,(188927/500000)⟩⟩, .regular ⟨.polynomial 91,[788, 24, 768],⟨areaIndex (2,8,9),true,(145729/500000)⟩⟩,
   .regular ⟨.polynomial 92,[56, 27, 770],⟨areaIndex (3,6,9),true,(419591/1000000)⟩⟩, .regular ⟨.polynomial 68,[58, 27, 771],⟨areaIndex (4,6,9),true,(488667/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[25, 774, 772],⟨areaIndex (5,6,9),true,(106707/250000)⟩⟩, .regular ⟨.polynomial 69,[25, 773, 772],⟨areaIndex (6,8,9),true,(330573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[765, 63, 32, 816, 822, 699],⟨areaIndex (0,2,6),true,(235081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,0,5, false⟩,[764, 2, 25, 33, 764],⟨areaIndex (0,5,6),false,(10907/50000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (0,5,6),false,(10907/50000)⟩, ⟨areaIndex (0,2,6),true,(235081/1000000)⟩, ⟨areaIndex (6,8,9),true,(330573/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(106707/250000)⟩, ⟨areaIndex (4,6,9),true,(488667/1000000)⟩, ⟨areaIndex (3,6,9),true,(419591/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(145729/500000)⟩, ⟨areaIndex (2,5,9),true,(188927/500000)⟩, ⟨areaIndex (1,5,9),true,(838449/1000000)⟩,
   ⟨areaIndex (4,5,6),false,(516639/1000000)⟩, ⟨areaIndex (1,3,9),true,(115263/250000)⟩, ⟨areaIndex (0,8,9),true,(142621/250000)⟩] ++ state60

theorem steps61_checked : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[765, 3, 26, 34, 819, 15],⟨areaIndex (4,5,6),true,(103373/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,1,2, true⟩,[756, 4, 31, 806, 762, 761],⟨areaIndex (1,2,6),false,(375159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,0,2, false⟩,[14, 778, 780, 31, 703, 3, 20],⟨areaIndex (0,2,7),true,(36727/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,0,9, false⟩,[15, 779, 781, 32, 16, 29],⟨areaIndex (0,7,9),true,(192343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,2,4, false⟩,[16, 780, 782, 33, 804, 23, 753],⟨areaIndex (2,4,7),true,(2343/20000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,4,5, true⟩,[17, 781, 783, 34, 14, 750],⟨areaIndex (4,5,7),false,(106101/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[18, 782, 784, 35, 21, 10],⟨areaIndex (4,7,9),true,(176593/1000000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(176593/1000000)⟩, ⟨areaIndex (4,5,7),false,(106101/200000)⟩, ⟨areaIndex (2,4,7),true,(2343/20000)⟩,
   ⟨areaIndex (0,7,9),true,(192343/1000000)⟩, ⟨areaIndex (0,2,7),true,(36727/125000)⟩, ⟨areaIndex (1,2,6),false,(375159/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(103373/250000)⟩] ++ state61

theorem steps62_checked : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),false,(387767/1000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(347/500)⟩, ⟨areaIndex (0,2,7),true,(36727/125000)⟩, ⟨areaIndex (0,2,8),true,(503097/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(125247/250000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(153557/1000000)⟩, ⟨areaIndex (0,5,6),true,(144157/1000000)⟩, ⟨areaIndex (0,5,6),false,(10907/50000)⟩,
   ⟨areaIndex (0,5,7),true,(511311/1000000)⟩, ⟨areaIndex (0,5,9),true,(160639/200000)⟩, ⟨areaIndex (0,7,9),true,(192343/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(142621/250000)⟩, ⟨areaIndex (1,2,6),false,(375159/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(115263/250000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(838449/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(2343/20000)⟩,
   ⟨areaIndex (2,4,8),true,(367101/1000000)⟩, ⟨areaIndex (2,5,9),true,(188927/500000)⟩, ⟨areaIndex (2,8,9),true,(145729/500000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(419591/1000000)⟩, ⟨areaIndex (4,5,6),true,(103373/250000)⟩,
   ⟨areaIndex (4,5,7),true,(47823/125000)⟩, ⟨areaIndex (4,5,7),false,(106101/200000)⟩, ⟨areaIndex (4,7,9),true,(176593/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(106707/250000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(330573/1000000)⟩]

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
  have hsub : exported.all (state62.contains) = true := by decide +kernel
  intro e he
  exact hb63 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhpmmStage0
