module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmmmppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((133711/1000000),(681553/1000000)), ((107347/1000000),(58353/200000)), ((309229/500000),(200701/250000)), ((749731/1000000),(907/1000)), ((114749/500000),(628037/1000000)), ((749731/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((560261/1000000),(155043/200000)), ((168017/1000000),(189949/500000)), ((245061/1000000),(594969/1000000)), ((76409/200000),(722687/1000000)), ((452073/500000),(1)), ((435389/1000000),(118497/200000))]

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
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,8) false, Bracket.fact (1,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(250269/1000000)⟩, ⟨areaIndex (2,5,9),false,(74796908813/100000000000)⟩, ⟨areaIndex (2,3,9),false,(89969702081/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(471241703/500000000)⟩, ⟨areaIndex (2,3,4),false,(9179109/12500000)⟩, ⟨areaIndex (1,4,5),false,(628037/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(990016729/1000000000)⟩, ⟨areaIndex (1,3,4),false,(801072608619/1000000000000)⟩, ⟨areaIndex (1,2,9),false,(82409568129/200000000000)⟩,
   ⟨areaIndex (1,2,3),false,(630779499/1000000000)⟩, ⟨areaIndex (0,3,9),false,(471611/1000000)⟩, ⟨areaIndex (0,2,9),false,(78308522857/125000000000)⟩,
   ⟨areaIndex (0,2,7),false,(68357832181/200000000000)⟩, ⟨areaIndex (0,2,3),false,(215635688347/250000000000)⟩, ⟨areaIndex (0,1,3),false,(149466108791/200000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(6056903417/31250000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(749731/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(5164311051/12500000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(749731/1000000)⟩, ⟨areaIndex (1,3,4),true,(50404537/125000000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(244931869583/1000000000000)⟩,
   ⟨areaIndex (1,2,4),true,(326693/1000000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(176857942461/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(30746943833/100000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(19159811759/125000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (250269/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (74796908813/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (89969702081/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (471241703/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (9179109/12500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (628037/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990016729/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (801072608619/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (82409568129/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (630779499/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (471611/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (78308522857/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (68357832181/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (215635688347/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (149466108791/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (6056903417/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (749731/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (5164311051/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (749731/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (50404537/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (244931869583/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (326693/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (176857942461/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (30746943833/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (19159811759/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,2,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,2,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 3 2 5 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 7 0 2 3 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 9 2 3 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 9 2 3 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 7 0 3 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 0 2 3 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 9 0 1 2 3

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 1 2 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,7,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((-1),[(2,8,9),(1,2,9)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(1,8,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 8) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,3) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,9) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,2,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,3,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (4,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,1,7,8,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,2,7,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,2,3) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,4,5) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 0 8 2 3 4 5

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,2,4,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,2,4) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 7 8 1 2 3 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (1,4,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,2,3,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨7,1,2,4,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,3,5,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (2,4,7,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (2,7,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 50, 31],⟨areaIndex (0,3,7),false,(676543/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 47, 44],⟨areaIndex (3,8,9),false,(285611/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 35, 26],⟨areaIndex (1,2,7),false,(3532/15625)⟩⟩, .regular ⟨.polynomial 3,[34, 30, 24],⟨areaIndex (2,3,4),true,(18991/50000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 51, 59, 55, 18],⟨areaIndex (0,2,5),true,(6121/62500)⟩⟩, .regular ⟨.polynomial 5,[56, 48, 54, 51, 15],⟨areaIndex (0,2,8),true,(98743/500000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 33, 37, 34, 10],⟨areaIndex (2,5,7),true,(32571/250000)⟩⟩, .regular ⟨.polynomial 7,[62, 29, 51, 44, 12],⟨areaIndex (0,3,5),true,(124791/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 37, 53, 47, 19],⟨areaIndex (1,3,9),true,(2297/15625)⟩⟩, .regular ⟨.polynomial 9,[61, 32, 52, 48, 20],⟨areaIndex (1,8,9),true,(109681/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 56, 25, 61, 35, 2, 9],⟨areaIndex (2,5,8),true,(130463/1000000)⟩⟩, .regular ⟨.polynomial 11,[62, 44, 40, 65, 56, 51, 22],⟨areaIndex (1,3,7),true,(158249/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(158249/1000000)⟩, ⟨areaIndex (2,5,8),true,(130463/1000000)⟩, ⟨areaIndex (1,8,9),true,(109681/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(2297/15625)⟩, ⟨areaIndex (0,3,5),true,(124791/1000000)⟩, ⟨areaIndex (2,5,7),true,(32571/250000)⟩,
   ⟨areaIndex (0,2,8),true,(98743/500000)⟩, ⟨areaIndex (0,2,5),true,(6121/62500)⟩, ⟨areaIndex (2,3,4),true,(18991/50000)⟩,
   ⟨areaIndex (1,2,7),false,(3532/15625)⟩, ⟨areaIndex (3,8,9),false,(285611/1000000)⟩, ⟨areaIndex (0,3,7),false,(676543/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[8, 45, 39, 3, 43, 46, 20],⟨areaIndex (3,4,7),true,(212153/1000000)⟩⟩, .regular ⟨.polynomial 13,[44, 3, 38, 4, 43, 46, 21],⟨areaIndex (3,7,8),true,(60453/500000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 38, 57, 45, 59, 39, 26],⟨areaIndex (3,8,9),true,(5061/40000)⟩⟩, .regular ⟨.polynomial 14,[61, 39, 58, 46, 60, 40, 13],⟨areaIndex (0,2,7),true,(37853/250000)⟩⟩,
   .regular ⟨.polynomial 15,[67, 31, 8, 41, 11, 2, 19],⟨areaIndex (0,7,8),true,(46679/500000)⟩⟩, .regular ⟨.polynomial 16,[74, 36, 68, 50, 73, 41, 26],⟨areaIndex (0,7,9),true,(157167/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[50, 51, 55, 42, 59, 37, 27],⟨areaIndex (5,7,9),true,(257187/1000000)⟩⟩, .regular ⟨.polynomial 18,[32, 3, 50],⟨areaIndex (0,3,7),false,(618131/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 2, 44],⟨areaIndex (0,2,9),true,(401579/1000000)⟩⟩, .regular ⟨.polynomial 20,[31, 64, 6],⟨areaIndex (0,3,8),false,(126043/500000)⟩⟩,
   .regular ⟨.polynomial 20,[68, 65, 7],⟨areaIndex (0,3,9),true,(12501/40000)⟩⟩, .regular ⟨.polynomial 21,[63, 11, 54],⟨areaIndex (1,2,3),true,(344249/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(344249/1000000)⟩, ⟨areaIndex (0,3,9),true,(12501/40000)⟩, ⟨areaIndex (0,3,8),false,(126043/500000)⟩,
   ⟨areaIndex (0,2,9),true,(401579/1000000)⟩, ⟨areaIndex (0,3,7),false,(618131/1000000)⟩, ⟨areaIndex (5,7,9),true,(257187/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(157167/1000000)⟩, ⟨areaIndex (0,7,8),true,(46679/500000)⟩, ⟨areaIndex (0,2,7),true,(37853/250000)⟩,
   ⟨areaIndex (3,8,9),true,(5061/40000)⟩, ⟨areaIndex (3,7,8),true,(60453/500000)⟩, ⟨areaIndex (3,4,7),true,(212153/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[55, 51, 11],⟨areaIndex (2,3,4),true,(398153/1000000)⟩⟩, .regular ⟨.polynomial 23,[56, 50, 11],⟨areaIndex (2,3,8),true,(153453/500000)⟩⟩,
   .regular ⟨.polynomial 24,[52, 15, 43],⟨areaIndex (2,4,5),true,(316463/1000000)⟩⟩, .support 25 ⟨areaIndex (2,8,9), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [50, 35] ⟨areaIndex (1,8,9),true,(166623/1000000)⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(344249/1000000)⟩⟩, .regular ⟨.polynomial 27,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,4,5),false,(601847/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,4),false,(683537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[45, 6, 78, 26, 24, 64],⟨areaIndex (3,5,8),true,(125239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[13, 19, 16, 79, 77, 55, 51],⟨areaIndex (4,5,8),true,(15123/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,2, false⟩,[44, 19, 77, 80, 85, 13],⟨areaIndex (0,2,8),true,(54011/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[45, 20, 78, 81, 48, 64],⟨areaIndex (2,3,8),false,(504023/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(504023/1000000)⟩, ⟨areaIndex (0,2,8),true,(54011/250000)⟩, ⟨areaIndex (4,5,8),true,(15123/125000)⟩,
   ⟨areaIndex (3,5,8),true,(125239/1000000)⟩, ⟨areaIndex (2,3,4),false,(683537/1000000)⟩, ⟨areaIndex (2,4,5),false,(601847/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(344249/1000000)⟩, ⟨areaIndex (1,8,9),true,(166623/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(316463/1000000)⟩, ⟨areaIndex (2,3,8),true,(153453/500000)⟩, ⟨areaIndex (2,3,4),true,(398153/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[46, 21, 79, 82, 47, 38],⟨areaIndex (2,8,9),false,(207439/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,2, true⟩,[45, 61, 70, 77, 94, 48],⟨areaIndex (0,2,7),false,(5042/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[46, 62, 71, 78, 91, 3, 81],⟨areaIndex (0,7,8),true,(120771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[47, 63, 72, 79, 77, 14, 59],⟨areaIndex (3,4,7),true,(115947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[48, 64, 73, 80, 76, 14, 25],⟨areaIndex (3,7,8),true,(29769/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 1, 68, 72, 11, 63],⟨areaIndex (3,5,7),false,(32377/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 2, 69, 73, 11, 42],⟨areaIndex (4,5,7),false,(472127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[13, 10, 32, 17, 100, 99, 98],⟨areaIndex (0,1,8),true,(59877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[8, 3, 69, 75, 101, 100, 0],⟨areaIndex (0,1,7),true,(4133/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[9, 4, 70, 76, 96, 10],⟨areaIndex (0,2,7),true,(167917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, false⟩,[10, 5, 71, 77, 59, 24],⟨areaIndex (0,3,7),false,(18461/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[11, 6, 72, 78, 79, 36],⟨areaIndex (2,5,7),true,(162409/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(162409/1000000)⟩, ⟨areaIndex (0,3,7),false,(18461/31250)⟩, ⟨areaIndex (0,2,7),true,(167917/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(4133/31250)⟩, ⟨areaIndex (0,1,8),true,(59877/500000)⟩, ⟨areaIndex (4,5,7),false,(472127/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(32377/50000)⟩, ⟨areaIndex (3,7,8),true,(29769/200000)⟩, ⟨areaIndex (3,4,7),true,(115947/500000)⟩,
   ⟨areaIndex (0,7,8),true,(120771/1000000)⟩, ⟨areaIndex (0,2,7),false,(5042/15625)⟩, ⟨areaIndex (2,8,9),false,(207439/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,1,2, false⟩,[49, 29, 72, 0, 19, 87],⟨areaIndex (1,2,7),true,(51691/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[7, 64, 8, 16, 105, 104, 4],⟨areaIndex (0,1,8),true,(25461/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[8, 65, 9, 17, 82, 2],⟨areaIndex (2,5,8),true,(139087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[8, 66, 67, 17, 93, 22, 2],⟨areaIndex (1,2,8),true,(3044/15625)⟩⟩,
   .regular ⟨.polynomial 29,[13, 77],⟨areaIndex (0,2,3),true,(720621/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 99, 89],⟨areaIndex (0,1,3),true,(62661/200000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 36, 78],⟨areaIndex (0,2,9),true,(104521/250000)⟩⟩, .regular ⟨.polynomial 32,[3, 90, 81],⟨areaIndex (1,2,4),true,(23801/62500)⟩⟩,
   .regular ⟨.polynomial 2,[7, 89, 80],⟨areaIndex (1,2,9),true,(144691/500000)⟩⟩, .regular ⟨.polynomial 3,[88, 84, 17],⟨areaIndex (2,3,4),true,(208947/500000)⟩⟩,
   .regular ⟨.polynomial 33,[89, 83, 17],⟨areaIndex (2,3,8),true,(66969/200000)⟩⟩, .regular ⟨.polynomial 34,[25, 75, 74],⟨areaIndex (4,5,7),true,(38373/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(38373/125000)⟩, ⟨areaIndex (2,3,8),true,(66969/200000)⟩, ⟨areaIndex (2,3,4),true,(208947/500000)⟩,
   ⟨areaIndex (1,2,9),true,(144691/500000)⟩, ⟨areaIndex (1,2,4),true,(23801/62500)⟩, ⟨areaIndex (0,2,9),true,(104521/250000)⟩,
   ⟨areaIndex (0,1,3),true,(62661/200000)⟩, ⟨areaIndex (0,2,3),true,(720621/1000000)⟩, ⟨areaIndex (1,2,8),true,(3044/15625)⟩,
   ⟨areaIndex (2,5,8),true,(139087/1000000)⟩, ⟨areaIndex (0,1,8),true,(25461/200000)⟩, ⟨areaIndex (1,2,7),true,(51691/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[117, 37, 6, 5, 73],⟨areaIndex (0,1,9),true,(185559/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 104, 6, 107, 71],⟨areaIndex (0,2,8),true,(56137/250000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 87, 0, 93, 26],⟨areaIndex (0,2,7),true,(87199/500000)⟩⟩, .regular ⟨.polynomial 37,[11, 87, 6, 88, 26],⟨areaIndex (1,2,7),true,(54269/500000)⟩⟩,
   .regular ⟨.polynomial 38,[96, 89, 95, 13, 28],⟨areaIndex (2,5,7),true,(41/250)⟩⟩, .regular ⟨.polynomial 39,[120, 97, 57, 36, 71],⟨areaIndex (0,2,5),true,(5691/50000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 88, 110, 98, 35],⟨areaIndex (0,3,5),true,(133439/1000000)⟩⟩, .regular ⟨.polynomial 8,[6, 96, 44, 10, 78],⟨areaIndex (1,3,9),true,(171909/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 114, 83, 15, 93, 1, 21],⟨areaIndex (2,5,8),true,(160269/1000000)⟩⟩, .regular ⟨.polynomial 11,[16, 102, 98, 24, 46, 5, 80],⟨areaIndex (1,3,7),true,(45189/250000)⟩⟩,
   .regular ⟨.polynomial 13,[101, 42, 95, 2, 11, 103, 78],⟨areaIndex (3,7,8),true,(75991/500000)⟩⟩, .regular ⟨.polynomial 14,[117, 95, 114, 102, 48, 96, 33],⟨areaIndex (3,8,9),true,(35919/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(35919/250000)⟩, ⟨areaIndex (3,7,8),true,(75991/500000)⟩, ⟨areaIndex (1,3,7),true,(45189/250000)⟩,
   ⟨areaIndex (2,5,8),true,(160269/1000000)⟩, ⟨areaIndex (1,3,9),true,(171909/1000000)⟩, ⟨areaIndex (0,3,5),true,(133439/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(5691/50000)⟩, ⟨areaIndex (2,5,7),true,(41/250)⟩, ⟨areaIndex (1,2,7),true,(54269/500000)⟩,
   ⟨areaIndex (0,2,7),true,(87199/500000)⟩, ⟨areaIndex (0,2,8),true,(56137/250000)⟩, ⟨areaIndex (0,1,9),true,(185559/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[129, 91, 19, 105, 18, 96, 81],⟨areaIndex (0,7,9),true,(3323/20000)⟩⟩, .regular ⟨.polynomial 17,[105, 106, 110, 97, 44, 92, 82],⟨areaIndex (5,7,9),true,(27183/100000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 1, 98],⟨areaIndex (0,2,9),true,(108387/250000)⟩⟩, .regular ⟨.polynomial 20,[121, 118, 3],⟨areaIndex (0,3,9),true,(82419/250000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 6, 107],⟨areaIndex (1,2,3),true,(191147/500000)⟩⟩, .regular ⟨.polynomial 41,[13, 110, 101],⟨areaIndex (1,2,9),true,(147269/500000)⟩⟩,
   .regular ⟨.polynomial 23,[109, 103, 7],⟨areaIndex (2,3,8),true,(168991/500000)⟩⟩, .regular ⟨.polynomial 24,[105, 10, 45],⟨areaIndex (2,4,5),true,(374253/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (1,2,5),true,(191147/500000)⟩⟩, .regular ⟨.polynomial 28,[23],⟨areaIndex (2,4,5),false,(291053/500000)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (2,3,4),false,(625747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[96, 4, 129, 21, 16, 115],⟨areaIndex (3,5,8),true,(133123/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(133123/1000000)⟩, ⟨areaIndex (2,3,4),false,(625747/1000000)⟩, ⟨areaIndex (2,4,5),false,(291053/500000)⟩,
   ⟨areaIndex (1,2,5),true,(191147/500000)⟩, ⟨areaIndex (2,4,5),true,(374253/1000000)⟩, ⟨areaIndex (2,3,8),true,(168991/500000)⟩,
   ⟨areaIndex (1,2,9),true,(147269/500000)⟩, ⟨areaIndex (1,2,3),true,(191147/500000)⟩, ⟨areaIndex (0,3,9),true,(82419/250000)⟩,
   ⟨areaIndex (0,2,9),true,(108387/250000)⟩, ⟨areaIndex (5,7,9),true,(27183/100000)⟩, ⟨areaIndex (0,7,9),true,(3323/20000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[37, 13, 45, 130, 128, 106, 24],⟨areaIndex (4,5,8),true,(63343/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,2, false⟩,[95, 13, 128, 131, 32, 10],⟨areaIndex (0,2,8),true,(227597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[94, 110, 119, 22, 36, 0, 129],⟨areaIndex (0,7,8),true,(131121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[95, 111, 120, 23, 125, 29, 107],⟨areaIndex (3,4,7),true,(4727/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[96, 112, 121, 24, 124, 9, 16],⟨areaIndex (3,7,8),true,(161641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[6, 1, 116, 120, 102, 137],⟨areaIndex (0,3,7),false,(18121/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 2, 117, 121, 60, 112],⟨areaIndex (3,5,7),false,(311789/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 3, 118, 122, 9, 91],⟨areaIndex (4,5,7),false,(223137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[62, 8, 23, 13, 149, 38, 147],⟨areaIndex (0,1,8),true,(16491/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[57, 4, 118, 124, 150, 39, 0],⟨areaIndex (0,1,7),true,(4401/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[58, 5, 119, 125, 41, 8],⟨areaIndex (0,2,7),true,(2187/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[59, 6, 120, 126, 127, 26],⟨areaIndex (2,5,7),true,(167909/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(167909/1000000)⟩, ⟨areaIndex (0,2,7),true,(2187/12500)⟩, ⟨areaIndex (0,1,7),true,(4401/31250)⟩,
   ⟨areaIndex (0,1,8),true,(16491/125000)⟩, ⟨areaIndex (4,5,7),false,(223137/500000)⟩, ⟨areaIndex (3,5,7),false,(311789/500000)⟩,
   ⟨areaIndex (0,3,7),false,(18121/31250)⟩, ⟨areaIndex (3,7,8),true,(161641/1000000)⟩, ⟨areaIndex (3,4,7),true,(4727/20000)⟩,
   ⟨areaIndex (0,7,8),true,(131121/1000000)⟩, ⟨areaIndex (0,2,8),true,(227597/1000000)⟩, ⟨areaIndex (4,5,8),true,(63343/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,1,2, false⟩,[97, 22, 120, 0, 15, 18],⟨areaIndex (1,2,7),true,(28413/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[6, 112, 8, 13, 43, 152, 3],⟨areaIndex (0,1,8),true,(136067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[6, 113, 114, 13, 42, 17, 1],⟨areaIndex (1,2,8),true,(225309/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 124],⟨areaIndex (0,2,3),true,(730971/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 146, 136],⟨areaIndex (0,1,3),true,(322067/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 28, 125],⟨areaIndex (0,2,9),true,(43411/100000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 32, 133],⟨areaIndex (1,2,3),true,(24213/62500)⟩⟩, .regular ⟨.polynomial 32,[4, 138, 129],⟨areaIndex (1,2,4),true,(411309/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[135, 131, 16],⟨areaIndex (2,3,4),true,(8447/20000)⟩⟩, .regular ⟨.polynomial 33,[136, 130, 16],⟨areaIndex (2,3,8),true,(347641/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 122, 121],⟨areaIndex (4,5,7),true,(156343/500000)⟩⟩, .regular ⟨.polynomial 5,[7, 150, 5, 153, 117],⟨areaIndex (0,2,8),true,(229749/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(229749/1000000)⟩, ⟨areaIndex (4,5,7),true,(156343/500000)⟩, ⟨areaIndex (2,3,8),true,(347641/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(8447/20000)⟩, ⟨areaIndex (1,2,4),true,(411309/1000000)⟩, ⟨areaIndex (1,2,3),true,(24213/62500)⟩,
   ⟨areaIndex (0,2,9),true,(43411/100000)⟩, ⟨areaIndex (0,1,3),true,(322067/1000000)⟩, ⟨areaIndex (0,2,3),true,(730971/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(225309/1000000)⟩, ⟨areaIndex (0,1,8),true,(136067/1000000)⟩, ⟨areaIndex (1,2,7),true,(28413/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[8, 133, 0, 139, 72],⟨areaIndex (0,2,7),true,(177267/1000000)⟩⟩, .regular ⟨.polynomial 43,[6, 136, 5, 140, 26],⟨areaIndex (1,2,7),true,(118707/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[158, 4, 156, 5, 123],⟨areaIndex (3,4,8),true,(116819/1000000)⟩⟩, .regular ⟨.polynomial 39,[166, 143, 44, 30, 117],⟨areaIndex (0,2,5),true,(24391/200000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 134, 156, 144, 30],⟨areaIndex (0,3,5),true,(2176/15625)⟩⟩, .regular ⟨.polynomial 10,[17, 159, 128, 13, 138, 0, 23],⟨areaIndex (2,5,8),true,(166497/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 147, 143, 20, 38, 4, 125],⟨areaIndex (1,3,7),true,(191889/1000000)⟩⟩, .regular ⟨.polynomial 14,[161, 139, 158, 146, 39, 140, 77],⟨areaIndex (3,8,9),true,(148619/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[173, 135, 16, 149, 15, 140, 125],⟨areaIndex (0,7,9),true,(168967/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 0, 141],⟨areaIndex (0,2,9),true,(219617/500000)⟩⟩,
   .regular ⟨.polynomial 20,[164, 161, 2],⟨areaIndex (0,3,9),true,(334619/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 4, 150],⟨areaIndex (1,2,3),true,(100899/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(100899/250000)⟩, ⟨areaIndex (0,3,9),true,(334619/1000000)⟩, ⟨areaIndex (0,2,9),true,(219617/500000)⟩,
   ⟨areaIndex (0,7,9),true,(168967/1000000)⟩, ⟨areaIndex (3,8,9),true,(148619/1000000)⟩, ⟨areaIndex (1,3,7),true,(191889/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(166497/1000000)⟩, ⟨areaIndex (0,3,5),true,(2176/15625)⟩, ⟨areaIndex (0,2,5),true,(24391/200000)⟩,
   ⟨areaIndex (3,4,8),true,(116819/1000000)⟩, ⟨areaIndex (1,2,7),true,(118707/1000000)⟩, ⟨areaIndex (0,2,7),true,(177267/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 24,[146, 6, 35],⟨areaIndex (2,4,5),true,(386183/1000000)⟩⟩, .regular ⟨.polynomial 26,[1],⟨areaIndex (1,2,5),true,(100899/250000)⟩⟩,
   .regular ⟨.polynomial 28,[17],⟨areaIndex (2,4,5),false,(11553/20000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,3,4),false,(613817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[137, 18, 170, 16, 11, 156],⟨areaIndex (3,5,8),true,(27393/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[35, 36, 38, 171, 169, 147, 18],⟨areaIndex (4,5,8),true,(128233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,2, false⟩,[136, 10, 169, 172, 26, 8],⟨areaIndex (0,2,8),true,(5769/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[135, 151, 160, 17, 29, 0, 170],⟨areaIndex (0,7,8),true,(133813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[136, 152, 161, 18, 166, 23, 148],⟨areaIndex (3,4,7),true,(47471/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[137, 153, 162, 19, 165, 23, 13],⟨areaIndex (3,7,8),true,(5203/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[137, 19, 165, 166, 185, 17, 174],⟨areaIndex (0,5,8),true,(9837/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 2, 158, 162, 144, 179],⟨areaIndex (0,3,7),false,(287189/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(287189/500000)⟩, ⟨areaIndex (0,5,8),true,(9837/100000)⟩, ⟨areaIndex (3,7,8),true,(5203/31250)⟩,
   ⟨areaIndex (3,4,7),true,(47471/200000)⟩, ⟨areaIndex (0,7,8),true,(133813/1000000)⟩, ⟨areaIndex (0,2,8),true,(5769/25000)⟩,
   ⟨areaIndex (4,5,8),true,(128233/1000000)⟩, ⟨areaIndex (3,5,8),true,(27393/200000)⟩, ⟨areaIndex (2,3,4),false,(613817/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(11553/20000)⟩, ⟨areaIndex (1,2,5),true,(100899/250000)⟩, ⟨areaIndex (2,4,5),true,(386183/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 3, 159, 163, 12, 28],⟨areaIndex (1,2,7),true,(123467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 4, 160, 164, 103, 155],⟨areaIndex (3,5,7),false,(618069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 5, 161, 165, 11, 134],⟨areaIndex (4,5,7),false,(27533/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[99, 5, 160, 166, 192, 34, 37],⟨areaIndex (0,1,7),true,(35803/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[100, 6, 161, 167, 36, 9],⟨areaIndex (0,2,7),true,(88727/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 152, 7, 12, 36, 192, 1],⟨areaIndex (0,1,8),true,(69297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 153, 154, 12, 34, 16, 5],⟨areaIndex (1,2,8),true,(243371/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 164],⟨areaIndex (0,2,3),true,(733663/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 186, 176],⟨areaIndex (0,1,3),true,(162297/500000)⟩⟩, .regular ⟨.polynomial 31,[4, 24, 165],⟨areaIndex (0,2,9),true,(439421/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 27, 173],⟨areaIndex (1,2,3),true,(102089/250000)⟩⟩, .regular ⟨.polynomial 32,[4, 178, 169],⟨areaIndex (1,2,4),true,(429371/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(429371/1000000)⟩, ⟨areaIndex (1,2,3),true,(102089/250000)⟩, ⟨areaIndex (0,2,9),true,(439421/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(162297/500000)⟩, ⟨areaIndex (0,2,3),true,(733663/1000000)⟩, ⟨areaIndex (1,2,8),true,(243371/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(69297/500000)⟩, ⟨areaIndex (0,2,7),true,(88727/500000)⟩, ⟨areaIndex (0,1,7),true,(35803/250000)⟩,
   ⟨areaIndex (4,5,7),false,(27533/62500)⟩, ⟨areaIndex (3,5,7),false,(618069/1000000)⟩, ⟨areaIndex (1,2,7),true,(123467/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 3,[175, 171, 15],⟨areaIndex (2,3,4),true,(84671/200000)⟩⟩, .regular ⟨.polynomial 33,[176, 170, 15],⟨areaIndex (2,3,8),true,(22031/62500)⟩⟩,
   .regular ⟨.polynomial 45,[172, 32, 20],⟨areaIndex (2,4,5),true,(38773/100000)⟩⟩, .regular ⟨.polynomial 34,[21, 163, 162],⟨areaIndex (4,5,7),true,(314233/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 191, 6, 194, 158],⟨areaIndex (0,2,8),true,(231327/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 174, 0, 180, 113],⟨areaIndex (0,2,7),true,(35611/200000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 177, 6, 181, 26],⟨areaIndex (1,2,7),true,(31731/250000)⟩⟩, .regular ⟨.polynomial 6,[183, 178, 182, 4, 27],⟨areaIndex (2,5,7),true,(172337/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[200, 6, 198, 7, 165],⟨areaIndex (3,4,8),true,(117923/1000000)⟩⟩, .regular ⟨.polynomial 39,[208, 185, 40, 31, 159],⟨areaIndex (0,2,5),true,(127201/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 176, 198, 186, 31],⟨areaIndex (0,3,5),true,(141183/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 201, 170, 15, 180, 0, 23],⟨areaIndex (2,5,8),true,(169553/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(169553/1000000)⟩, ⟨areaIndex (0,3,5),true,(141183/1000000)⟩, ⟨areaIndex (0,2,5),true,(127201/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(117923/1000000)⟩, ⟨areaIndex (2,5,7),true,(172337/1000000)⟩, ⟨areaIndex (1,2,7),true,(31731/250000)⟩,
   ⟨areaIndex (0,2,7),true,(35611/200000)⟩, ⟨areaIndex (0,2,8),true,(231327/1000000)⟩, ⟨areaIndex (4,5,7),true,(314233/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(38773/100000)⟩, ⟨areaIndex (2,3,8),true,(22031/62500)⟩, ⟨areaIndex (2,3,4),true,(84671/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 46,[11, 25, 178, 7, 9, 202, 126],⟨areaIndex (0,4,8),true,(109391/1000000)⟩⟩, .regular ⟨.polynomial 11,[17, 190, 186, 21, 38, 6, 168],⟨areaIndex (1,3,7),true,(197967/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[204, 182, 201, 189, 39, 183, 120],⟨areaIndex (3,8,9),true,(37511/250000)⟩⟩, .regular ⟨.polynomial 16,[216, 178, 19, 192, 18, 183, 168],⟨areaIndex (0,7,9),true,(169737/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 3, 186],⟨areaIndex (0,2,4),true,(216859/500000)⟩⟩, .regular ⟨.polynomial 19,[11, 1, 185],⟨areaIndex (0,2,9),true,(55099/125000)⟩⟩,
   .regular ⟨.polynomial 20,[208, 205, 3],⟨areaIndex (0,3,9),true,(84011/250000)⟩⟩, .regular ⟨.polynomial 21,[12, 5, 194],⟨areaIndex (1,2,3),true,(417891/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[190, 8, 38],⟨areaIndex (2,4,5),true,(195393/500000)⟩⟩, .regular ⟨.polynomial 26,[1],⟨areaIndex (1,2,5),true,(417891/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[21],⟨areaIndex (2,4,5),false,(115329/200000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,3,4),false,(304607/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(304607/500000)⟩, ⟨areaIndex (2,4,5),false,(115329/200000)⟩, ⟨areaIndex (1,2,5),true,(417891/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(195393/500000)⟩, ⟨areaIndex (1,2,3),true,(417891/1000000)⟩, ⟨areaIndex (0,3,9),true,(84011/250000)⟩,
   ⟨areaIndex (0,2,9),true,(55099/125000)⟩, ⟨areaIndex (0,2,4),true,(216859/500000)⟩, ⟨areaIndex (0,7,9),true,(169737/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(37511/250000)⟩, ⟨areaIndex (1,3,7),true,(197967/1000000)⟩, ⟨areaIndex (0,4,8),true,(109391/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[181, 22, 214, 19, 13, 200],⟨areaIndex (3,5,8),true,(138533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[37, 39, 41, 215, 213, 191, 21],⟨areaIndex (4,5,8),true,(6441/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,2, false⟩,[180, 11, 213, 216, 30, 8],⟨areaIndex (0,2,8),true,(115799/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[179, 195, 204, 20, 33, 0, 214],⟨areaIndex (0,7,8),true,(33643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[180, 196, 205, 21, 210, 27, 192],⟨areaIndex (3,4,7),true,(118791/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[181, 197, 206, 22, 209, 27, 14],⟨areaIndex (3,7,8),true,(8457/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[181, 21, 209, 210, 229, 19, 218],⟨areaIndex (0,5,8),true,(98593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 2, 202, 206, 35, 14],⟨areaIndex (0,2,7),true,(178207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 3, 203, 207, 189, 224],⟨areaIndex (0,3,7),false,(572201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 4, 204, 208, 13, 33],⟨areaIndex (1,2,7),true,(129339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 5, 205, 209, 148, 200],⟨areaIndex (3,5,7),false,(307943/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 6, 206, 210, 12, 179],⟨areaIndex (4,5,7),false,(219397/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(219397/500000)⟩, ⟨areaIndex (3,5,7),false,(307943/500000)⟩, ⟨areaIndex (1,2,7),true,(129339/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(572201/1000000)⟩, ⟨areaIndex (0,2,7),true,(178207/1000000)⟩, ⟨areaIndex (0,5,8),true,(98593/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(8457/50000)⟩, ⟨areaIndex (3,4,7),true,(118791/500000)⟩, ⟨areaIndex (0,7,8),true,(33643/250000)⟩,
   ⟨areaIndex (0,2,8),true,(115799/500000)⟩, ⟨areaIndex (4,5,8),true,(6441/50000)⟩, ⟨areaIndex (3,5,8),true,(138533/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[144, 6, 205, 211, 237, 39, 42],⟨areaIndex (0,1,7),true,(28829/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 196, 7, 12, 40, 236, 0],⟨areaIndex (0,1,8),true,(5579/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 197, 198, 12, 38, 16, 4],⟨areaIndex (1,2,8),true,(127043/500000)⟩⟩, .regular ⟨.polynomial 29,[11, 208],⟨areaIndex (0,2,3),true,(367211/500000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 230, 220],⟨areaIndex (0,1,3),true,(13019/40000)⟩⟩, .regular ⟨.polynomial 48,[14, 28, 211],⟨areaIndex (0,2,4),true,(433989/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 26, 210],⟨areaIndex (0,2,9),true,(27559/62500)⟩⟩, .regular ⟨.polynomial 42,[9, 29, 218],⟨areaIndex (1,2,3),true,(210153/500000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 223, 214],⟨areaIndex (1,2,4),true,(220043/500000)⟩⟩, .regular ⟨.polynomial 3,[220, 216, 16],⟨areaIndex (2,3,4),true,(211791/500000)⟩⟩,
   .regular ⟨.polynomial 33,[221, 215, 16],⟨areaIndex (2,3,8),true,(17757/50000)⟩⟩, .regular ⟨.polynomial 45,[217, 35, 21],⟨areaIndex (2,4,5),true,(391373/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(391373/1000000)⟩, ⟨areaIndex (2,3,8),true,(17757/50000)⟩, ⟨areaIndex (2,3,4),true,(211791/500000)⟩,
   ⟨areaIndex (1,2,4),true,(220043/500000)⟩, ⟨areaIndex (1,2,3),true,(210153/500000)⟩, ⟨areaIndex (0,2,9),true,(27559/62500)⟩,
   ⟨areaIndex (0,2,4),true,(433989/1000000)⟩, ⟨areaIndex (0,1,3),true,(13019/40000)⟩, ⟨areaIndex (0,2,3),true,(367211/500000)⟩,
   ⟨areaIndex (1,2,8),true,(127043/500000)⟩, ⟨areaIndex (0,1,8),true,(5579/40000)⟩, ⟨areaIndex (0,1,7),true,(28829/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 34,[22, 208, 207],⟨areaIndex (4,5,7),true,(15741/50000)⟩⟩, .regular ⟨.polynomial 5,[9, 236, 6, 239, 203],⟨areaIndex (0,2,8),true,(231777/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 221, 8, 225, 26],⟨areaIndex (0,2,7),true,(44591/250000)⟩⟩, .regular ⟨.polynomial 43,[7, 222, 6, 226, 27],⟨areaIndex (1,2,7),true,(131343/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[228, 223, 227, 4, 28],⟨areaIndex (2,5,7),true,(43549/250000)⟩⟩, .regular ⟨.polynomial 44,[245, 6, 243, 7, 210],⟨areaIndex (3,4,8),true,(118489/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[253, 230, 43, 32, 204],⟨areaIndex (0,2,5),true,(65011/500000)⟩⟩, .regular ⟨.polynomial 40,[0, 221, 243, 231, 32],⟨areaIndex (0,3,5),true,(35471/250000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 246, 215, 16, 225, 0, 23],⟨areaIndex (2,5,8),true,(85369/500000)⟩⟩, .regular ⟨.polynomial 46,[11, 26, 223, 7, 9, 247, 171],⟨areaIndex (0,4,8),true,(109939/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 235, 231, 21, 39, 6, 213],⟨areaIndex (1,3,7),true,(100439/500000)⟩⟩, .regular ⟨.polynomial 14,[249, 227, 246, 234, 40, 228, 165],⟨areaIndex (3,8,9),true,(30091/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(30091/200000)⟩, ⟨areaIndex (1,3,7),true,(100439/500000)⟩, ⟨areaIndex (0,4,8),true,(109939/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(85369/500000)⟩, ⟨areaIndex (0,3,5),true,(35471/250000)⟩, ⟨areaIndex (0,2,5),true,(65011/500000)⟩,
   ⟨areaIndex (3,4,8),true,(118489/1000000)⟩, ⟨areaIndex (2,5,7),true,(43549/250000)⟩, ⟨areaIndex (1,2,7),true,(131343/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(44591/250000)⟩, ⟨areaIndex (0,2,8),true,(231777/1000000)⟩, ⟨areaIndex (4,5,7),true,(15741/50000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 50,[16, 219, 241, 229, 38, 30, 174],⟨areaIndex (1,7,8),true,(1979/10000)⟩⟩, .regular ⟨.polynomial 16,[262, 224, 21, 238, 20, 229, 214],⟨areaIndex (0,7,9),true,(169979/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 4, 232],⟨areaIndex (0,2,4),true,(108679/250000)⟩⟩, .regular ⟨.polynomial 19,[12, 1, 231],⟨areaIndex (0,2,9),true,(441343/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[254, 251, 4],⟨areaIndex (0,3,9),true,(67291/200000)⟩⟩, .regular ⟨.polynomial 21,[13, 6, 240],⟨areaIndex (1,2,3),true,(425221/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[245, 5, 226],⟨areaIndex (1,4,7),true,(3839/10000)⟩⟩, .regular ⟨.polynomial 24,[237, 10, 41],⟨areaIndex (2,4,5),true,(196279/500000)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (1,2,5),true,(425221/1000000)⟩⟩, .regular ⟨.polynomial 28,[23],⟨areaIndex (2,4,5),false,(288209/500000)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (2,3,4),false,(303721/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[228, 24, 261, 21, 15, 247],⟨areaIndex (3,5,8),true,(27851/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(27851/200000)⟩, ⟨areaIndex (2,3,4),false,(303721/500000)⟩, ⟨areaIndex (2,4,5),false,(288209/500000)⟩,
   ⟨areaIndex (1,2,5),true,(425221/1000000)⟩, ⟨areaIndex (2,4,5),true,(196279/500000)⟩, ⟨areaIndex (1,4,7),true,(3839/10000)⟩,
   ⟨areaIndex (1,2,3),true,(425221/1000000)⟩, ⟨areaIndex (0,3,9),true,(67291/200000)⟩, ⟨areaIndex (0,2,9),true,(441343/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(108679/250000)⟩, ⟨areaIndex (0,7,9),true,(169979/1000000)⟩, ⟨areaIndex (1,7,8),true,(1979/10000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[39, 42, 44, 262, 260, 238, 23],⟨areaIndex (4,5,8),true,(32263/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,2, false⟩,[227, 13, 260, 263, 33, 9],⟨areaIndex (0,2,8),true,(14491/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[226, 242, 251, 22, 36, 0, 261],⟨areaIndex (0,7,8),true,(134829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[227, 243, 252, 23, 257, 29, 239],⟨areaIndex (3,4,7),true,(237633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[228, 244, 253, 24, 256, 29, 16],⟨areaIndex (3,7,8),true,(170479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[228, 23, 256, 257, 276, 21, 265],⟨areaIndex (0,5,8),true,(3947/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 2, 249, 253, 38, 15],⟨areaIndex (0,2,7),true,(44749/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 3, 250, 254, 236, 271],⟨areaIndex (0,3,7),false,(285677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 4, 251, 255, 14, 35],⟨areaIndex (1,2,7),true,(132479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 5, 252, 256, 195, 247],⟨areaIndex (3,5,7),false,(615037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 6, 253, 257, 12, 226],⟨areaIndex (4,5,7),false,(87647/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[191, 6, 252, 258, 284, 42, 45],⟨areaIndex (0,1,7),true,(14447/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(14447/100000)⟩, ⟨areaIndex (4,5,7),false,(87647/200000)⟩, ⟨areaIndex (3,5,7),false,(615037/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(132479/1000000)⟩, ⟨areaIndex (0,3,7),false,(285677/500000)⟩, ⟨areaIndex (0,2,7),true,(44749/250000)⟩,
   ⟨areaIndex (0,5,8),true,(3947/40000)⟩, ⟨areaIndex (3,7,8),true,(170479/1000000)⟩, ⟨areaIndex (3,4,7),true,(237633/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(134829/1000000)⟩, ⟨areaIndex (0,2,8),true,(14491/62500)⟩, ⟨areaIndex (4,5,8),true,(32263/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 243, 7, 12, 43, 283, 0],⟨areaIndex (0,1,8),true,(69903/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 244, 8, 13, 45, 30, 6],⟨areaIndex (0,2,8),true,(116251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 245, 246, 13, 41, 17, 5],⟨areaIndex (1,2,8),true,(129941/500000)⟩⟩, .regular ⟨.polynomial 29,[12, 256],⟨areaIndex (0,2,3),true,(734679/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 278, 268],⟨areaIndex (0,1,3),true,(162903/500000)⟩⟩, .regular ⟨.polynomial 42,[8, 30, 264],⟨areaIndex (1,2,3),true,(426357/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 269, 260],⟨areaIndex (1,2,4),true,(222941/500000)⟩⟩, .regular ⟨.polynomial 3,[266, 262, 15],⟨areaIndex (2,3,4),true,(423633/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[267, 261, 15],⟨areaIndex (2,3,8),true,(356479/1000000)⟩⟩, .regular ⟨.polynomial 45,[263, 36, 20],⟨areaIndex (2,4,5),true,(39279/100000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 254, 253],⟨areaIndex (4,5,7),true,(78763/250000)⟩⟩, .regular ⟨.polynomial 43,[5, 266, 4, 270, 24],⟨areaIndex (1,2,7),true,(6677/50000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(6677/50000)⟩, ⟨areaIndex (4,5,7),true,(78763/250000)⟩, ⟨areaIndex (2,4,5),true,(39279/100000)⟩,
   ⟨areaIndex (2,3,8),true,(356479/1000000)⟩, ⟨areaIndex (2,3,4),true,(423633/1000000)⟩, ⟨areaIndex (1,2,4),true,(222941/500000)⟩,
   ⟨areaIndex (1,2,3),true,(426357/1000000)⟩, ⟨areaIndex (0,1,3),true,(162903/500000)⟩, ⟨areaIndex (0,2,3),true,(734679/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(129941/500000)⟩, ⟨areaIndex (0,2,8),true,(116251/500000)⟩, ⟨areaIndex (0,1,8),true,(69903/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 6,[272, 267, 271, 2, 25],⟨areaIndex (2,5,7),true,(174921/1000000)⟩⟩, .regular ⟨.polynomial 39,[296, 273, 41, 28, 247],⟨areaIndex (0,2,5),true,(16421/125000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 264, 286, 274, 28],⟨areaIndex (0,3,5),true,(142157/1000000)⟩⟩, .regular ⟨.polynomial 52,[40, 270, 32, 274, 240],⟨areaIndex (3,4,7),true,(240587/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 290, 259, 12, 269, 1, 20],⟨areaIndex (2,5,8),true,(34239/200000)⟩⟩, .regular ⟨.polynomial 46,[9, 23, 267, 15, 7, 291, 215],⟨areaIndex (0,4,8),true,(110203/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 279, 275, 18, 37, 6, 257],⟨areaIndex (1,3,7),true,(20223/100000)⟩⟩, .regular ⟨.polynomial 14,[293, 271, 290, 278, 38, 272, 209],⟨areaIndex (3,8,9),true,(150573/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 263, 285, 273, 35, 27, 218],⟨areaIndex (1,7,8),true,(40103/200000)⟩⟩, .regular ⟨.polynomial 47,[19, 3, 275],⟨areaIndex (0,2,4),true,(87141/200000)⟩⟩,
   .regular ⟨.polynomial 20,[296, 293, 2],⟨areaIndex (0,3,9),true,(336573/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 4, 282],⟨areaIndex (1,2,3),true,(42877/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(42877/100000)⟩, ⟨areaIndex (0,3,9),true,(336573/1000000)⟩, ⟨areaIndex (0,2,4),true,(87141/200000)⟩,
   ⟨areaIndex (1,7,8),true,(40103/200000)⟩, ⟨areaIndex (3,8,9),true,(150573/1000000)⟩, ⟨areaIndex (1,3,7),true,(20223/100000)⟩,
   ⟨areaIndex (0,4,8),true,(110203/1000000)⟩, ⟨areaIndex (2,5,8),true,(34239/200000)⟩, ⟨areaIndex (3,4,7),true,(240587/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(142157/1000000)⟩, ⟨areaIndex (0,2,5),true,(16421/125000)⟩, ⟨areaIndex (2,5,7),true,(174921/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 51,[287, 3, 268],⟨areaIndex (1,4,7),true,(77303/200000)⟩⟩, .regular ⟨.polynomial 22,[284, 280, 9],⟨areaIndex (2,3,4),true,(426587/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[280, 9, 37],⟨areaIndex (2,4,5),true,(393247/1000000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (1,2,5),true,(42877/100000)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (2,4,5),false,(573413/1000000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,3,4),false,(606753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[271, 21, 304, 28, 306, 4],⟨areaIndex (3,4,8),true,(7443/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[272, 22, 305, 29, 16, 291],⟨areaIndex (3,5,8),true,(34897/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[36, 39, 41, 306, 304, 282, 21],⟨areaIndex (4,5,8),true,(129143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[269, 285, 294, 21, 32, 31, 304],⟨areaIndex (0,7,8),true,(2701/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[270, 286, 295, 22, 298, 25, 14],⟨areaIndex (3,7,8),true,(85563/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[270, 4, 298, 299, 318, 20, 307],⟨areaIndex (0,5,8),true,(49353/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(49353/500000)⟩, ⟨areaIndex (3,7,8),true,(85563/500000)⟩, ⟨areaIndex (0,7,8),true,(2701/20000)⟩,
   ⟨areaIndex (4,5,8),true,(129143/1000000)⟩, ⟨areaIndex (3,5,8),true,(34897/250000)⟩, ⟨areaIndex (3,4,8),true,(7443/62500)⟩,
   ⟨areaIndex (2,3,4),false,(606753/1000000)⟩, ⟨areaIndex (2,4,5),false,(573413/1000000)⟩, ⟨areaIndex (1,2,5),true,(42877/100000)⟩,
   ⟨areaIndex (2,4,5),true,(393247/1000000)⟩, ⟨areaIndex (2,3,4),true,(426587/1000000)⟩, ⟨areaIndex (1,4,7),true,(77303/200000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 20, 291, 295, 32, 14],⟨areaIndex (0,2,7),true,(17939/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 21, 292, 296, 278, 313],⟨areaIndex (0,3,7),false,(571023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 22, 293, 297, 14, 31],⟨areaIndex (1,2,7),true,(67031/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 23, 294, 298, 237, 289],⟨areaIndex (3,5,7),false,(122941/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 24, 295, 299, 11, 268],⟨areaIndex (4,5,7),false,(217997/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[233, 6, 294, 300, 326, 36, 40],⟨areaIndex (0,1,7),true,(9037/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 285, 7, 10, 37, 325, 0],⟨areaIndex (0,1,8),true,(139937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 286, 8, 11, 39, 29, 6],⟨areaIndex (0,2,8),true,(233549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 287, 288, 11, 37, 16, 5],⟨areaIndex (1,2,8),true,(263437/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 298],⟨areaIndex (0,2,3),true,(7349/10000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 320, 310],⟨areaIndex (0,1,3),true,(325937/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 28, 306],⟨areaIndex (1,2,3),true,(107323/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(107323/250000)⟩, ⟨areaIndex (0,1,3),true,(325937/1000000)⟩, ⟨areaIndex (0,2,3),true,(7349/10000)⟩,
   ⟨areaIndex (1,2,8),true,(263437/1000000)⟩, ⟨areaIndex (0,2,8),true,(233549/1000000)⟩, ⟨areaIndex (0,1,8),true,(139937/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(9037/62500)⟩, ⟨areaIndex (4,5,7),false,(217997/500000)⟩, ⟨areaIndex (3,5,7),false,(122941/200000)⟩,
   ⟨areaIndex (1,2,7),true,(67031/500000)⟩, ⟨areaIndex (0,3,7),false,(571023/1000000)⟩, ⟨areaIndex (0,2,7),true,(17939/100000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 32,[3, 311, 302],⟨areaIndex (1,2,4),true,(449437/1000000)⟩⟩, .regular ⟨.polynomial 33,[308, 302, 14],⟨areaIndex (2,3,8),true,(178563/500000)⟩⟩,
   .regular ⟨.polynomial 45,[304, 33, 17],⟨areaIndex (2,4,5),true,(196669/500000)⟩⟩, .regular ⟨.polynomial 34,[18, 295, 294],⟨areaIndex (4,5,7),true,(315143/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 307, 3, 311, 22],⟨areaIndex (1,2,7),true,(134687/1000000)⟩⟩, .regular ⟨.polynomial 6,[313, 308, 312, 2, 23],⟨areaIndex (2,5,7),true,(175203/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[337, 314, 39, 26, 288],⟨areaIndex (0,2,5),true,(26399/200000)⟩⟩, .regular ⟨.polynomial 40,[0, 305, 327, 315, 26],⟨areaIndex (0,3,5),true,(35751/250000)⟩⟩,
   .regular ⟨.polynomial 52,[37, 311, 31, 315, 281],⟨areaIndex (3,4,7),true,(242219/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 331, 300, 11, 310, 1, 19],⟨areaIndex (2,5,8),true,(85757/500000)⟩⟩,
   .regular ⟨.polynomial 46,[32, 22, 308, 14, 7, 332, 256],⟨areaIndex (0,4,8),true,(55351/500000)⟩⟩, .regular ⟨.polynomial 11,[13, 320, 316, 17, 36, 6, 298],⟨areaIndex (1,3,7),true,(101461/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(101461/500000)⟩, ⟨areaIndex (0,4,8),true,(55351/500000)⟩, ⟨areaIndex (2,5,8),true,(85757/500000)⟩,
   ⟨areaIndex (3,4,7),true,(242219/1000000)⟩, ⟨areaIndex (0,3,5),true,(35751/250000)⟩, ⟨areaIndex (0,2,5),true,(26399/200000)⟩,
   ⟨areaIndex (2,5,7),true,(175203/1000000)⟩, ⟨areaIndex (1,2,7),true,(134687/1000000)⟩, ⟨areaIndex (4,5,7),true,(315143/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(196669/500000)⟩, ⟨areaIndex (2,3,8),true,(178563/500000)⟩, ⟨areaIndex (1,2,4),true,(449437/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 14,[334, 312, 331, 319, 37, 313, 250],⟨areaIndex (3,8,9),true,(150607/1000000)⟩⟩, .regular ⟨.polynomial 50,[13, 304, 326, 314, 33, 26, 259],⟨areaIndex (1,7,8),true,(201789/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[18, 3, 316],⟨areaIndex (0,2,4),true,(437251/1000000)⟩⟩, .regular ⟨.polynomial 20,[337, 334, 2],⟨areaIndex (0,3,9),true,(336607/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 4, 323],⟨areaIndex (1,2,3),true,(430609/1000000)⟩⟩, .regular ⟨.polynomial 51,[328, 3, 309],⟨areaIndex (1,4,7),true,(387789/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[325, 321, 9],⟨areaIndex (2,3,4),true,(428219/1000000)⟩⟩, .regular ⟨.polynomial 24,[321, 9, 34],⟨areaIndex (2,4,5),true,(393657/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (1,2,5),true,(430609/1000000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,4,5),false,(571781/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (2,3,4),false,(606343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[312, 21, 345, 27, 347, 4],⟨areaIndex (3,4,8),true,(29849/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(29849/250000)⟩, ⟨areaIndex (2,3,4),false,(606343/1000000)⟩, ⟨areaIndex (2,4,5),false,(571781/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(430609/1000000)⟩, ⟨areaIndex (2,4,5),true,(393657/1000000)⟩, ⟨areaIndex (2,3,4),true,(428219/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(387789/1000000)⟩, ⟨areaIndex (1,2,3),true,(430609/1000000)⟩, ⟨areaIndex (0,3,9),true,(336607/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(437251/1000000)⟩, ⟨areaIndex (1,7,8),true,(201789/1000000)⟩, ⟨areaIndex (3,8,9),true,(150607/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[313, 22, 346, 28, 16, 332],⟨areaIndex (3,5,8),true,(28009/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[35, 38, 39, 347, 345, 323, 21],⟨areaIndex (4,5,8),true,(129179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[310, 326, 335, 21, 31, 30, 345],⟨areaIndex (0,7,8),true,(27063/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[311, 327, 336, 22, 339, 25, 14],⟨areaIndex (3,7,8),true,(171443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[311, 4, 339, 340, 359, 20, 348],⟨areaIndex (0,5,8),true,(19761/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 20, 332, 336, 31, 14],⟨areaIndex (0,2,7),true,(89891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 21, 333, 337, 319, 354],⟨areaIndex (0,3,7),false,(285413/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 22, 334, 338, 14, 30],⟨areaIndex (1,2,7),true,(6749/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 23, 335, 339, 278, 330],⟨areaIndex (3,5,7),false,(153627/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 24, 336, 340, 11, 309],⟨areaIndex (4,5,7),false,(43477/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[274, 6, 335, 341, 367, 35, 39],⟨areaIndex (0,1,7),true,(144641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 326, 7, 10, 36, 366, 0],⟨areaIndex (0,1,8),true,(140021/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(140021/1000000)⟩, ⟨areaIndex (0,1,7),true,(144641/1000000)⟩, ⟨areaIndex (4,5,7),false,(43477/100000)⟩,
   ⟨areaIndex (3,5,7),false,(153627/250000)⟩, ⟨areaIndex (1,2,7),true,(6749/50000)⟩, ⟨areaIndex (0,3,7),false,(285413/500000)⟩,
   ⟨areaIndex (0,2,7),true,(89891/500000)⟩, ⟨areaIndex (0,5,8),true,(19761/200000)⟩, ⟨areaIndex (3,7,8),true,(171443/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(27063/200000)⟩, ⟨areaIndex (4,5,8),true,(129179/1000000)⟩, ⟨areaIndex (3,5,8),true,(28009/200000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 327, 8, 11, 38, 29, 6],⟨areaIndex (0,2,8),true,(234129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 328, 329, 11, 36, 16, 5],⟨areaIndex (1,2,8),true,(265481/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 339],⟨areaIndex (0,2,3),true,(147033/200000)⟩⟩, .regular ⟨.polynomial 30,[3, 361, 351],⟨areaIndex (0,1,3),true,(326021/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 28, 347],⟨areaIndex (1,2,3),true,(215451/500000)⟩⟩, .regular ⟨.polynomial 32,[3, 352, 343],⟨areaIndex (1,2,4),true,(451481/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[349, 343, 14],⟨areaIndex (2,3,8),true,(357443/1000000)⟩⟩, .regular ⟨.polynomial 45,[345, 33, 17],⟨areaIndex (2,4,5),true,(393693/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 336, 335],⟨areaIndex (4,5,7),true,(315179/1000000)⟩⟩, .regular ⟨.polynomial 43,[4, 348, 3, 352, 22],⟨areaIndex (1,2,7),true,(67669/500000)⟩⟩,
   .regular ⟨.polynomial 6,[354, 349, 353, 2, 23],⟨areaIndex (2,5,7),true,(10961/62500)⟩⟩, .regular ⟨.polynomial 39,[378, 355, 39, 26, 329],⟨areaIndex (0,2,5),true,(132627/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(132627/1000000)⟩, ⟨areaIndex (2,5,7),true,(10961/62500)⟩, ⟨areaIndex (1,2,7),true,(67669/500000)⟩,
   ⟨areaIndex (4,5,7),true,(315179/1000000)⟩, ⟨areaIndex (2,4,5),true,(393693/1000000)⟩, ⟨areaIndex (2,3,8),true,(357443/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(451481/1000000)⟩, ⟨areaIndex (1,2,3),true,(215451/500000)⟩, ⟨areaIndex (0,1,3),true,(326021/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(147033/200000)⟩, ⟨areaIndex (1,2,8),true,(265481/1000000)⟩, ⟨areaIndex (0,2,8),true,(234129/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 40,[0, 346, 368, 356, 26],⟨areaIndex (0,3,5),true,(28703/200000)⟩⟩, .regular ⟨.polynomial 52,[37, 352, 31, 356, 322],⟨areaIndex (3,4,7),true,(60757/250000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 372, 341, 11, 351, 1, 19],⟨areaIndex (2,5,8),true,(10733/62500)⟩⟩, .regular ⟨.polynomial 46,[32, 22, 349, 14, 7, 373, 297],⟨areaIndex (0,4,8),true,(55511/500000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 361, 357, 17, 36, 6, 339],⟨areaIndex (1,3,7),true,(101663/500000)⟩⟩, .regular ⟨.polynomial 14,[375, 353, 372, 360, 37, 354, 291],⟨areaIndex (3,8,9),true,(150617/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 345, 367, 355, 33, 26, 300],⟨areaIndex (1,7,8),true,(202451/1000000)⟩⟩, .regular ⟨.polynomial 47,[18, 3, 357],⟨areaIndex (0,2,4),true,(438151/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[378, 375, 2],⟨areaIndex (0,3,9),true,(336617/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 4, 364],⟨areaIndex (1,2,3),true,(26979/62500)⟩⟩,
   .regular ⟨.polynomial 51,[369, 3, 350],⟨areaIndex (1,4,7),true,(388451/1000000)⟩⟩, .regular ⟨.polynomial 22,[366, 362, 9],⟨areaIndex (2,3,4),true,(107257/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(107257/250000)⟩, ⟨areaIndex (1,4,7),true,(388451/1000000)⟩, ⟨areaIndex (1,2,3),true,(26979/62500)⟩,
   ⟨areaIndex (0,3,9),true,(336617/1000000)⟩, ⟨areaIndex (0,2,4),true,(438151/1000000)⟩, ⟨areaIndex (1,7,8),true,(202451/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(150617/1000000)⟩, ⟨areaIndex (1,3,7),true,(101663/500000)⟩, ⟨areaIndex (0,4,8),true,(55511/500000)⟩,
   ⟨areaIndex (2,5,8),true,(10733/62500)⟩, ⟨areaIndex (3,4,7),true,(60757/250000)⟩, ⟨areaIndex (0,3,5),true,(28703/200000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 24,[362, 9, 34],⟨areaIndex (2,4,5),true,(393907/1000000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (1,2,5),true,(26979/62500)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (2,4,5),false,(142743/250000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,3,4),false,(606093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[353, 21, 386, 27, 388, 4],⟨areaIndex (3,4,8),true,(119549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[354, 22, 387, 28, 16, 373],⟨areaIndex (3,5,8),true,(14031/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[35, 38, 39, 388, 386, 364, 21],⟨areaIndex (4,5,8),true,(129197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[351, 367, 376, 21, 31, 30, 386],⟨areaIndex (0,7,8),true,(27093/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[352, 368, 377, 22, 380, 25, 14],⟨areaIndex (3,7,8),true,(171609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[352, 4, 380, 381, 400, 20, 389],⟨areaIndex (0,5,8),true,(6179/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 20, 373, 377, 31, 14],⟨areaIndex (0,2,7),true,(36007/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 21, 374, 378, 360, 395],⟨areaIndex (0,3,7),false,(285353/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(285353/500000)⟩, ⟨areaIndex (0,2,7),true,(36007/200000)⟩, ⟨areaIndex (0,5,8),true,(6179/62500)⟩,
   ⟨areaIndex (3,7,8),true,(171609/1000000)⟩, ⟨areaIndex (0,7,8),true,(27093/200000)⟩, ⟨areaIndex (4,5,8),true,(129197/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(14031/100000)⟩, ⟨areaIndex (3,4,8),true,(119549/1000000)⟩, ⟨areaIndex (2,3,4),false,(606093/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(142743/250000)⟩, ⟨areaIndex (1,2,5),true,(26979/62500)⟩, ⟨areaIndex (2,4,5),true,(393907/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 22, 375, 379, 14, 30],⟨areaIndex (1,2,7),true,(135511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 23, 376, 380, 319, 371],⟨areaIndex (3,5,7),false,(614387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 24, 377, 381, 11, 350],⟨areaIndex (4,5,7),false,(54269/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[315, 6, 376, 382, 408, 35, 39],⟨areaIndex (0,1,7),true,(4521/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 367, 7, 10, 36, 407, 0],⟨areaIndex (0,1,8),true,(140073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 368, 8, 11, 38, 29, 6],⟨areaIndex (0,2,8),true,(11733/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 369, 370, 11, 36, 16, 5],⟨areaIndex (1,2,8),true,(133317/500000)⟩⟩, .regular ⟨.polynomial 29,[11, 380],⟨areaIndex (0,2,3),true,(147063/200000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 402, 392],⟨areaIndex (0,1,3),true,(326073/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 28, 388],⟨areaIndex (1,2,3),true,(431837/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 393, 384],⟨areaIndex (1,2,4),true,(226317/500000)⟩⟩, .regular ⟨.polynomial 33,[390, 384, 14],⟨areaIndex (2,3,8),true,(357609/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(357609/1000000)⟩, ⟨areaIndex (1,2,4),true,(226317/500000)⟩, ⟨areaIndex (1,2,3),true,(431837/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(326073/1000000)⟩, ⟨areaIndex (0,2,3),true,(147063/200000)⟩, ⟨areaIndex (1,2,8),true,(133317/500000)⟩,
   ⟨areaIndex (0,2,8),true,(11733/50000)⟩, ⟨areaIndex (0,1,8),true,(140073/1000000)⟩, ⟨areaIndex (0,1,7),true,(4521/31250)⟩,
   ⟨areaIndex (4,5,7),false,(54269/125000)⟩, ⟨areaIndex (3,5,7),false,(614387/1000000)⟩, ⟨areaIndex (1,2,7),true,(135511/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 45,[386, 33, 17],⟨areaIndex (2,4,5),true,(15757/40000)⟩⟩, .regular ⟨.polynomial 34,[18, 377, 376],⟨areaIndex (4,5,7),true,(315197/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 389, 3, 393, 22],⟨areaIndex (1,2,7),true,(67857/500000)⟩⟩, .regular ⟨.polynomial 6,[395, 390, 394, 2, 23],⟨areaIndex (2,5,7),true,(43871/250000)⟩⟩,
   .regular ⟨.polynomial 39,[419, 396, 39, 26, 370],⟨areaIndex (0,2,5),true,(133003/1000000)⟩⟩, .regular ⟨.polynomial 40,[0, 387, 409, 397, 26],⟨areaIndex (0,3,5),true,(143779/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[37, 393, 31, 397, 363],⟨areaIndex (3,4,7),true,(243467/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 413, 382, 11, 392, 1, 19],⟨areaIndex (2,5,8),true,(171849/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[32, 22, 390, 14, 7, 414, 338],⟨areaIndex (0,4,8),true,(111217/1000000)⟩⟩, .regular ⟨.polynomial 11,[13, 402, 398, 17, 36, 6, 380],⟨areaIndex (1,3,7),true,(203557/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[416, 394, 413, 401, 37, 395, 332],⟨areaIndex (3,8,9),true,(7531/50000)⟩⟩, .regular ⟨.polynomial 50,[13, 386, 408, 396, 33, 26, 341],⟨areaIndex (1,7,8),true,(101413/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(101413/500000)⟩, ⟨areaIndex (3,8,9),true,(7531/50000)⟩, ⟨areaIndex (1,3,7),true,(203557/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(111217/1000000)⟩, ⟨areaIndex (2,5,8),true,(171849/1000000)⟩, ⟨areaIndex (3,4,7),true,(243467/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(143779/1000000)⟩, ⟨areaIndex (0,2,5),true,(133003/1000000)⟩, ⟨areaIndex (2,5,7),true,(43871/250000)⟩,
   ⟨areaIndex (1,2,7),true,(67857/500000)⟩, ⟨areaIndex (4,5,7),true,(315197/1000000)⟩, ⟨areaIndex (2,4,5),true,(15757/40000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 53,[385, 418, 12],⟨areaIndex (0,2,8),false,(205967/500000)⟩⟩, .regular ⟨.polynomial 47,[19, 4, 399],⟨areaIndex (0,2,4),true,(438877/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[420, 417, 3],⟨areaIndex (0,3,9),true,(16831/50000)⟩⟩, .regular ⟨.polynomial 21,[12, 5, 406],⟨areaIndex (1,2,3),true,(432271/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[411, 4, 392],⟨areaIndex (1,4,7),true,(194413/500000)⟩⟩, .regular ⟨.polynomial 22,[408, 404, 10],⟨areaIndex (2,3,4),true,(429467/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[404, 10, 35],⟨areaIndex (2,4,5),true,(197023/500000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (1,2,5),true,(432271/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (2,4,5),false,(570533/1000000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,3,4),false,(302977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[395, 22, 428, 28, 430, 4],⟨areaIndex (3,4,8),true,(11963/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[396, 23, 429, 29, 17, 415],⟨areaIndex (3,5,8),true,(140447/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(140447/1000000)⟩, ⟨areaIndex (3,4,8),true,(11963/100000)⟩, ⟨areaIndex (2,3,4),false,(302977/500000)⟩,
   ⟨areaIndex (2,4,5),false,(570533/1000000)⟩, ⟨areaIndex (1,2,5),true,(432271/1000000)⟩, ⟨areaIndex (2,4,5),true,(197023/500000)⟩,
   ⟨areaIndex (2,3,4),true,(429467/1000000)⟩, ⟨areaIndex (1,4,7),true,(194413/500000)⟩, ⟨areaIndex (1,2,3),true,(432271/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(16831/50000)⟩, ⟨areaIndex (0,2,4),true,(438877/1000000)⟩, ⟨areaIndex (0,2,8),false,(205967/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[36, 39, 40, 430, 428, 406, 22],⟨areaIndex (4,5,8),true,(16151/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[393, 409, 418, 22, 32, 31, 428],⟨areaIndex (0,7,8),true,(135597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[394, 410, 419, 23, 422, 26, 15],⟨areaIndex (3,7,8),true,(1717/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[394, 4, 422, 423, 442, 21, 431],⟨areaIndex (0,5,8),true,(19779/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 21, 415, 419, 32, 14],⟨areaIndex (0,2,7),true,(180211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 22, 416, 420, 402, 437],⟨areaIndex (0,3,7),false,(570639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 23, 417, 421, 14, 31],⟨areaIndex (1,2,7),true,(33953/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 24, 418, 422, 361, 413],⟨areaIndex (3,5,7),false,(7679/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 25, 419, 423, 11, 392],⟨areaIndex (4,5,7),false,(433817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[357, 6, 418, 424, 450, 36, 40],⟨areaIndex (0,1,7),true,(144691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 409, 7, 10, 38, 29, 5],⟨areaIndex (0,2,8),true,(234977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 410, 411, 10, 36, 15, 4],⟨areaIndex (1,2,8),true,(66821/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(66821/250000)⟩, ⟨areaIndex (0,2,8),true,(234977/1000000)⟩, ⟨areaIndex (0,1,7),true,(144691/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(433817/1000000)⟩, ⟨areaIndex (3,5,7),false,(7679/12500)⟩, ⟨areaIndex (1,2,7),true,(33953/250000)⟩,
   ⟨areaIndex (0,3,7),false,(570639/1000000)⟩, ⟨areaIndex (0,2,7),true,(180211/1000000)⟩, ⟨areaIndex (0,5,8),true,(19779/200000)⟩,
   ⟨areaIndex (3,7,8),true,(1717/10000)⟩, ⟨areaIndex (0,7,8),true,(135597/1000000)⟩, ⟨areaIndex (4,5,8),true,(16151/125000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[3, 411, 412, 11, 418, 4],⟨areaIndex (3,5,8),false,(20687/62500)⟩⟩, .regular ⟨.polynomial 29,[11, 422],⟨areaIndex (0,2,3),true,(735447/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 28, 429],⟨areaIndex (1,2,3),true,(432369/1000000)⟩⟩, .regular ⟨.polynomial 32,[3, 434, 425],⟨areaIndex (1,2,4),true,(113321/250000)⟩⟩,
   .regular ⟨.polynomial 33,[431, 425, 13],⟨areaIndex (2,3,8),true,(3577/10000)⟩⟩, .regular ⟨.polynomial 45,[427, 33, 16],⟨areaIndex (2,4,5),true,(394057/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 418, 417],⟨areaIndex (4,5,7),true,(39401/125000)⟩⟩, .regular ⟨.polynomial 43,[4, 430, 3, 434, 21],⟨areaIndex (1,2,7),true,(135927/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[436, 431, 435, 2, 22],⟨areaIndex (2,5,7),true,(35109/200000)⟩⟩, .regular ⟨.polynomial 39,[460, 437, 39, 25, 411],⟨areaIndex (0,2,5),true,(66603/500000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 428, 450, 438, 25],⟨areaIndex (0,3,5),true,(143923/1000000)⟩⟩, .regular ⟨.polynomial 52,[37, 434, 30, 438, 404],⟨areaIndex (3,4,7),true,(60929/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(60929/250000)⟩, ⟨areaIndex (0,3,5),true,(143923/1000000)⟩, ⟨areaIndex (0,2,5),true,(66603/500000)⟩,
   ⟨areaIndex (2,5,7),true,(35109/200000)⟩, ⟨areaIndex (1,2,7),true,(135927/1000000)⟩, ⟨areaIndex (4,5,7),true,(39401/125000)⟩,
   ⟨areaIndex (2,4,5),true,(394057/1000000)⟩, ⟨areaIndex (2,3,8),true,(3577/10000)⟩, ⟨areaIndex (1,2,4),true,(113321/250000)⟩,
   ⟨areaIndex (1,2,3),true,(432369/1000000)⟩, ⟨areaIndex (0,2,3),true,(735447/1000000)⟩, ⟨areaIndex (3,5,8),false,(20687/62500)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 54,[31, 432, 441, 435, 405],⟨areaIndex (4,7,9),true,(198231/1000000)⟩⟩, .regular ⟨.polynomial 55,[37, 433, 442, 434, 406],⟨areaIndex (7,8,9),true,(121707/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[37, 13, 456, 42, 9],⟨areaIndex (0,5,8),false,(336497/1000000)⟩⟩, .regular ⟨.polynomial 10,[6, 457, 426, 13, 436, 4, 21],⟨areaIndex (2,5,8),true,(42981/250000)⟩⟩,
   .regular ⟨.polynomial 46,[34, 24, 434, 17, 10, 458, 382],⟨areaIndex (0,4,8),true,(4453/40000)⟩⟩, .regular ⟨.polynomial 11,[15, 446, 442, 19, 38, 9, 424],⟨areaIndex (1,3,7),true,(40739/200000)⟩⟩,
   .regular ⟨.polynomial 14,[460, 438, 457, 445, 39, 439, 376],⟨areaIndex (3,8,9),true,(150621/1000000)⟩⟩, .regular ⟨.polynomial 47,[20, 2, 441],⟨areaIndex (0,2,4),true,(219651/500000)⟩⟩,
   .regular ⟨.polynomial 57,[462, 5, 19],⟨areaIndex (0,3,5),false,(574489/1000000)⟩⟩, .regular ⟨.polynomial 20,[463, 460, 2],⟨areaIndex (0,3,9),true,(336621/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 4, 449],⟨areaIndex (1,2,3),true,(216311/500000)⟩⟩, .regular ⟨.polynomial 41,[15, 452, 443],⟨areaIndex (1,2,9),true,(321927/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(321927/1000000)⟩, ⟨areaIndex (1,2,3),true,(216311/500000)⟩, ⟨areaIndex (0,3,9),true,(336621/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(574489/1000000)⟩, ⟨areaIndex (0,2,4),true,(219651/500000)⟩, ⟨areaIndex (3,8,9),true,(150621/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(40739/200000)⟩, ⟨areaIndex (0,4,8),true,(4453/40000)⟩, ⟨areaIndex (2,5,8),true,(42981/250000)⟩,
   ⟨areaIndex (0,5,8),false,(336497/1000000)⟩, ⟨areaIndex (7,8,9),true,(121707/1000000)⟩, ⟨areaIndex (4,7,9),true,(198231/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 22,[451, 447, 12],⟨areaIndex (2,3,4),true,(107429/250000)⟩⟩, .regular ⟨.polynomial 24,[447, 9, 36],⟨areaIndex (2,4,5),true,(98533/250000)⟩⟩,
   .regular ⟨.polynomial 58,[449, 446, 13],⟨areaIndex (2,4,9),true,(384231/1000000)⟩⟩, .regular ⟨.polynomial 59,[448, 447, 13],⟨areaIndex (2,8,9),true,(307707/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (1,2,5),true,(216311/500000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,5),false,(142571/250000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,4),false,(151467/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[37, 40, 41, 473, 471, 449, 24],⟨areaIndex (4,5,8),true,(64607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[1, 20, 455, 459, 30, 12],⟨areaIndex (0,2,7),true,(90161/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[2, 21, 456, 460, 10, 29],⟨areaIndex (1,2,7),true,(27197/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 22, 457, 461, 462, 8],⟨areaIndex (2,5,7),true,(175581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 23, 458, 462, 401, 453],⟨areaIndex (3,5,7),false,(307139/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(307139/500000)⟩, ⟨areaIndex (2,5,7),true,(175581/1000000)⟩, ⟨areaIndex (1,2,7),true,(27197/200000)⟩,
   ⟨areaIndex (0,2,7),true,(90161/500000)⟩, ⟨areaIndex (4,5,8),true,(64607/500000)⟩, ⟨areaIndex (2,3,4),false,(151467/250000)⟩,
   ⟨areaIndex (2,4,5),false,(142571/250000)⟩, ⟨areaIndex (1,2,5),true,(216311/500000)⟩, ⟨areaIndex (2,8,9),true,(307707/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(384231/1000000)⟩, ⟨areaIndex (2,4,5),true,(98533/250000)⟩, ⟨areaIndex (2,3,4),true,(107429/250000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 24, 459, 463, 6, 432],⟨areaIndex (4,5,7),false,(3469/8000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 448, 449, 5, 33, 8, 3],⟨areaIndex (1,2,8),true,(33457/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[1, 449, 450, 6, 456, 2],⟨areaIndex (3,5,8),false,(330843/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(330843/1000000)⟩, ⟨areaIndex (1,2,8),true,(33457/125000)⟩, ⟨areaIndex (4,5,7),false,(3469/8000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(90161/500000)⟩,
   ⟨areaIndex (0,3,5),false,(574489/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(336621/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(27197/200000)⟩, ⟨areaIndex (1,2,8),true,(33457/125000)⟩, ⟨areaIndex (1,2,9),true,(321927/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(107429/250000)⟩,
   ⟨areaIndex (2,3,4),false,(151467/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(384231/1000000)⟩, ⟨areaIndex (2,5,7),true,(175581/1000000)⟩, ⟨areaIndex (2,5,8),true,(42981/250000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(307707/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(330843/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmpStage1
