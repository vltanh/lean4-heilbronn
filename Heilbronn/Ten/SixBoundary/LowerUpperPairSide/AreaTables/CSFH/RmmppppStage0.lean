module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmppppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((393447/1000000),(168467/200000)), ((6133/40000),(589857/1000000)), ((278231/500000),(440319/500000)), ((575731/1000000),(907/1000)), ((278231/500000),(440319/500000)), ((575731/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((134563/500000),(393819/500000)), ((127867/1000000),(298497/500000)), ((6133/40000),(147863/250000)), ((21533/62500),(787583/1000000)), ((721461/1000000),(1)), ((63931/500000),(8392/15625))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(440319/500000)⟩, ⟨areaIndex (2,3,9),false,(86394327561/250000000000)⟩, ⟨areaIndex (1,8,9),false,(26673073461/40000000000)⟩,
   ⟨areaIndex (1,4,5),false,(440319/500000)⟩, ⟨areaIndex (1,3,5),false,(39429631/40000000)⟩, ⟨areaIndex (0,3,9),false,(389569/500000)⟩,
   ⟨areaIndex (0,2,9),false,(336238321943/500000000000)⟩, ⟨areaIndex (0,2,4),false,(440319/500000)⟩, ⟨areaIndex (0,2,3),false,(89928145627/100000000000)⟩,
   ⟨areaIndex (0,1,9),false,(31821320149/40000000000)⟩, ⟨areaIndex (0,1,4),false,(166958402727/200000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(59681/500000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,4),true,(146404633/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(283607504679/1000000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(10071854373/100000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(347/500)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440319/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (86394327561/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (26673073461/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (440319/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (39429631/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (389569/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (336238321943/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440319/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (89928145627/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (31821320149/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (166958402727/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59681/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (146404633/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (283607504679/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (10071854373/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,1,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,2,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,4,5) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 2 1 3 4 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 1 2 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 4 1 2 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 4 1 5 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 4 2 5 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 9 2 4 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 3 0 2 5 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 3 0 2 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 4 0 2 3 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 4 0 2 3 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 4 0 2 5 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 4 0 3 5 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 4 0 3 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 4 2 5 7 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 5 1 3 4 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 8 0 1 4 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 8 1 4 5 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 7 0 1 4 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 5 7 0 2 4 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 8 0 1 2 4

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 8 0 1 4 5

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,3,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,3,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,4,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (1,3,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,4,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,3,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,4,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (3,5,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def terms40 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,4)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (0,1,9) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,2,3) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,3,9) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (2,3,8) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,8,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨0,1,3,4,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨0,1,5,8,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 0 8 2 3 4 5

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 9 2 3 7 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 1 4 0 2 7 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 7 8 1 2 4 5

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (2,4,5,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def terms60 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms61 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation62 : Relation := .fan (0,2,9) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨0,2,5,8,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 4 8 0 2 3 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 5 7 0 2 3 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,2,3,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,4,8,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (2,3,5) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 1 7 0 2 4 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (1,3,5,7)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (4,5,7,8)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (2,4,5) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (4,5,7) 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 0 3 2 5 7 8

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 7 8 0 2 3 5

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (1,4,5,7)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (1,3,5) 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 7 8 1 2 3 5

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (0,2,4,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 2 8 0 1 3 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (2,3,5,8)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (2,3,5) 8

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   clause60_holds S hs,
   clause61_holds S hs,
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 61, 52],⟨areaIndex (1,3,8),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 63, 35],⟨areaIndex (0,4,7),false,(648793/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 63, 50],⟨areaIndex (1,4,8),false,(648793/1000000)⟩⟩, .regular ⟨.polynomial 3,[10, 60, 51],⟨areaIndex (2,4,8),false,(347319/500000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 38, 36],⟨areaIndex (4,5,7),false,(347319/500000)⟩⟩, .regular ⟨.polynomial 5,[65, 47, 61, 57, 10],⟨areaIndex (0,2,8),true,(116139/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[72, 33, 66, 44, 12],⟨areaIndex (1,2,3),true,(108837/1000000)⟩⟩, .regular ⟨.polynomial 7,[73, 30, 66, 45, 13],⟨areaIndex (1,2,4),true,(108837/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[67, 35, 64, 37, 16],⟨areaIndex (2,4,9),true,(54401/500000)⟩⟩, .regular ⟨.polynomial 9,[68, 30, 3, 34, 5],⟨areaIndex (0,2,7),true,(108463/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[36, 31, 35, 32, 6],⟨areaIndex (2,5,7),true,(21073/200000)⟩⟩, .regular ⟨.polynomial 11,[48, 1, 29, 77, 45, 71, 18],⟨areaIndex (1,3,7),true,(101143/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(101143/1000000)⟩, ⟨areaIndex (2,5,7),true,(21073/200000)⟩, ⟨areaIndex (0,2,7),true,(108463/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(54401/500000)⟩, ⟨areaIndex (1,2,4),true,(108837/1000000)⟩, ⟨areaIndex (1,2,3),true,(108837/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(116139/1000000)⟩, ⟨areaIndex (4,5,7),false,(347319/500000)⟩, ⟨areaIndex (2,4,8),false,(347319/500000)⟩,
   ⟨areaIndex (1,4,8),false,(648793/1000000)⟩, ⟨areaIndex (0,4,7),false,(648793/1000000)⟩, ⟨areaIndex (1,3,8),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[4, 65, 46, 72, 52, 67, 23],⟨areaIndex (2,4,7),true,(118429/1000000)⟩⟩, .regular ⟨.polynomial 13,[54, 62, 2, 77, 53, 63, 20],⟨areaIndex (1,5,7),true,(122319/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 62, 27, 78, 45, 64, 12],⟨areaIndex (1,5,8),true,(16293/125000)⟩⟩, .regular ⟨.polynomial 15,[4, 63, 28, 74, 36, 65, 13],⟨areaIndex (2,5,8),true,(63957/500000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 58, 37, 63, 40, 59, 22],⟨areaIndex (4,7,8),true,(94183/1000000)⟩⟩, .regular ⟨.polynomial 17,[75, 53, 1, 82, 62, 10, 21],⟨areaIndex (0,2,8),true,(126647/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[39, 83, 62, 11, 0, 6, 17],⟨areaIndex (0,2,7),true,(25191/200000)⟩⟩, .regular ⟨.polynomial 19,[79, 53, 72, 11, 0, 56, 29],⟨areaIndex (2,3,7),true,(135779/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 84, 71, 12, 76, 57, 28],⟨areaIndex (1,4,9),true,(75479/500000)⟩⟩, .regular ⟨.polynomial 21,[79, 54, 5, 85, 66, 13, 24],⟨areaIndex (0,2,8),true,(70881/500000)⟩⟩,
   .regular ⟨.polynomial 22,[76, 55, 67, 59, 74, 57, 32],⟨areaIndex (3,5,8),true,(124707/1000000)⟩⟩, .regular ⟨.polynomial 23,[75, 2, 65, 60, 74, 56, 33],⟨areaIndex (3,8,9),true,(126373/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(126373/1000000)⟩, ⟨areaIndex (3,5,8),true,(124707/1000000)⟩, ⟨areaIndex (0,2,8),true,(70881/500000)⟩,
   ⟨areaIndex (1,4,9),true,(75479/500000)⟩, ⟨areaIndex (2,3,7),true,(135779/1000000)⟩, ⟨areaIndex (0,2,7),true,(25191/200000)⟩,
   ⟨areaIndex (0,2,8),true,(126647/1000000)⟩, ⟨areaIndex (4,7,8),true,(94183/1000000)⟩, ⟨areaIndex (2,5,8),true,(63957/500000)⟩,
   ⟨areaIndex (1,5,8),true,(16293/125000)⟩, ⟨areaIndex (1,5,7),true,(122319/1000000)⟩, ⟨areaIndex (2,4,7),true,(118429/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[37, 16, 45, 59, 8, 58, 21],⟨areaIndex (2,5,7),true,(16677/125000)⟩⟩, .regular ⟨.polynomial 25,[62, 0, 43, 66, 59, 53, 25],⟨areaIndex (1,3,7),true,(105291/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[90, 47, 60, 4, 75, 65, 22],⟨areaIndex (0,1,7),true,(149247/1000000)⟩⟩, .regular ⟨.polynomial 27,[62, 48, 41, 66, 61, 11, 23],⟨areaIndex (1,5,7),true,(147393/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[92, 41, 61, 74, 76, 0, 23],⟨areaIndex (0,1,8),true,(150001/1000000)⟩⟩, .regular ⟨.polynomial 29,[88, 42, 53, 75, 77, 4, 24],⟨areaIndex (0,2,8),true,(148129/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[96, 13, 22, 74, 94, 51, 37],⟨areaIndex (1,7,8),true,(9473/100000)⟩⟩, .regular ⟨.polynomial 31,[95, 44, 81, 0, 94, 14, 34],⟨areaIndex (0,7,8),true,(2331/25000)⟩⟩,
   .regular ⟨.polynomial 32,[84, 0, 47],⟨areaIndex (0,3,7),true,(6981/25000)⟩⟩, .regular ⟨.polynomial 33,[85, 75, 9],⟨areaIndex (0,3,9),true,(312373/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[82, 2, 17],⟨areaIndex (0,4,7),true,(280423/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 4, 50],⟨areaIndex (1,3,8),true,(293021/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(293021/1000000)⟩, ⟨areaIndex (0,4,7),true,(280423/1000000)⟩, ⟨areaIndex (0,3,9),true,(312373/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(6981/25000)⟩, ⟨areaIndex (0,7,8),true,(2331/25000)⟩, ⟨areaIndex (1,7,8),true,(9473/100000)⟩,
   ⟨areaIndex (0,2,8),true,(148129/1000000)⟩, ⟨areaIndex (0,1,8),true,(150001/1000000)⟩, ⟨areaIndex (1,5,7),true,(147393/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(149247/1000000)⟩, ⟨areaIndex (1,3,7),true,(105291/1000000)⟩, ⟨areaIndex (2,5,7),true,(16677/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[70, 5, 19],⟨areaIndex (1,4,8),true,(281913/1000000)⟩⟩, .regular ⟨.polynomial 37,[17, 58, 52],⟨areaIndex (2,3,8),true,(321779/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[25, 59, 21],⟨areaIndex (2,4,8),true,(76403/250000)⟩⟩, .regular ⟨.polynomial 39,[16, 54, 52],⟨areaIndex (3,5,7),true,(310707/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[33],⟨areaIndex (1,2,5),true,(108837/1000000)⟩⟩, .regular ⟨.polynomial 41,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 41,[70],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[54, 7, 95, 14, 93, 78, 62],⟨areaIndex (4,5,8),true,(489/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[54, 78, 9, 17, 104, 37, 73],⟨areaIndex (2,3,7),true,(43977/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[55, 8, 93, 16, 55],⟨areaIndex (0,1,8),false,(11497/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,4, true⟩,[54, 8, 98, 16, 56, 38, 83],⟨areaIndex (1,4,8),false,(17987/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[54, 8, 95, 17, 13, 74, 63],⟨areaIndex (3,8,9),true,(16913/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(16913/100000)⟩, ⟨areaIndex (1,4,8),false,(17987/31250)⟩, ⟨areaIndex (0,1,8),false,(11497/25000)⟩,
   ⟨areaIndex (2,3,7),true,(43977/250000)⟩, ⟨areaIndex (4,5,8),true,(489/3125)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(108837/1000000)⟩, ⟨areaIndex (3,5,7),true,(310707/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(76403/250000)⟩, ⟨areaIndex (2,3,8),true,(321779/1000000)⟩, ⟨areaIndex (1,4,8),true,(281913/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[1, 31, 17, 82, 86, 39, 68],⟨areaIndex (2,7,9),true,(125653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[51, 61, 79, 18, 86, 66, 65],⟨areaIndex (3,4,7),true,(3139/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[8, 10, 25, 5, 8],⟨areaIndex (3,5,7),false,(149419/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[9, 11, 26, 6, 51, 8],⟨areaIndex (4,5,7),false,(156329/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 29, 36, 14, 10],⟨areaIndex (2,3,8),false,(654379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[0, 68, 74, 8, 113, 23],⟨areaIndex (0,2,7),true,(2769/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[54, 10, 38, 15, 120, 118, 117],⟨areaIndex (0,1,8),true,(22537/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[55, 11, 39, 16, 55],⟨areaIndex (2,4,8),false,(149061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[0, 39, 77, 43, 122, 120, 1],⟨areaIndex (0,1,7),true,(2551/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[1, 40, 78, 44, 16, 92, 42],⟨areaIndex (1,5,7),true,(10219/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 41, 79, 45, 84, 42],⟨areaIndex (2,5,7),true,(66827/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[8, 72, 74, 36, 119, 117, 5],⟨areaIndex (0,2,8),true,(49/250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(49/250)⟩, ⟨areaIndex (2,5,7),true,(66827/500000)⟩, ⟨areaIndex (1,5,7),true,(10219/50000)⟩,
   ⟨areaIndex (0,1,7),true,(2551/12500)⟩, ⟨areaIndex (2,4,8),false,(149061/250000)⟩, ⟨areaIndex (0,1,8),true,(22537/125000)⟩,
   ⟨areaIndex (0,2,7),true,(2769/20000)⟩, ⟨areaIndex (2,3,8),false,(654379/1000000)⟩, ⟨areaIndex (4,5,7),false,(156329/250000)⟩,
   ⟨areaIndex (3,5,7),false,(149419/250000)⟩, ⟨areaIndex (3,4,7),true,(3139/31250)⟩, ⟨areaIndex (2,7,9),true,(125653/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[8, 73, 43, 16, 124, 123, 3],⟨areaIndex (0,1,8),true,(10509/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[9, 74, 44, 17, 87, 2],⟨areaIndex (2,5,8),true,(6833/50000)⟩⟩,
   .regular ⟨.polynomial 42,[30, 31],⟨areaIndex (0,1,3),true,(34741/50000)⟩⟩, .regular ⟨.polynomial 43,[31, 32],⟨areaIndex (0,1,4),true,(34741/50000)⟩⟩,
   .regular ⟨.polynomial 44,[33, 77],⟨areaIndex (1,4,5),true,(34729/50000)⟩⟩, .regular ⟨.polynomial 1,[75, 8, 99],⟨areaIndex (0,4,7),false,(537713/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[76, 5, 114],⟨areaIndex (1,4,8),false,(531613/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 110, 97],⟨areaIndex (0,1,9),true,(1219/3125)⟩⟩,
   .regular ⟨.polynomial 46,[76, 8, 120],⟨areaIndex (2,3,8),false,(305141/500000)⟩⟩, .regular ⟨.polynomial 47,[121, 111, 21],⟨areaIndex (0,3,9),true,(35513/100000)⟩⟩,
   .regular ⟨.polynomial 4,[73, 104, 12],⟨areaIndex (4,5,7),false,(291629/500000)⟩⟩, .regular ⟨.polynomial 48,[26, 92, 86],⟨areaIndex (2,3,8),true,(90477/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(90477/250000)⟩, ⟨areaIndex (4,5,7),false,(291629/500000)⟩, ⟨areaIndex (0,3,9),true,(35513/100000)⟩,
   ⟨areaIndex (2,3,8),false,(305141/500000)⟩, ⟨areaIndex (0,1,9),true,(1219/3125)⟩, ⟨areaIndex (1,4,8),false,(531613/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(537713/1000000)⟩, ⟨areaIndex (1,4,5),true,(34729/50000)⟩, ⟨areaIndex (0,1,4),true,(34741/50000)⟩,
   ⟨areaIndex (0,1,3),true,(34741/50000)⟩, ⟨areaIndex (2,5,8),true,(6833/50000)⟩, ⟨areaIndex (0,1,8),true,(10509/50000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[93, 23, 84],⟨areaIndex (2,8,9),true,(311653/1000000)⟩⟩, .regular ⟨.polynomial 50,[9, 125, 12, 128, 84],⟨areaIndex (0,4,8),true,(12179/125000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 4, 6, 129, 85],⟨areaIndex (0,4,9),true,(81217/250000)⟩⟩, .regular ⟨.polynomial 52,[138, 117, 7, 120, 29],⟨areaIndex (0,5,9),true,(97691/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[142, 67, 135, 114, 82],⟨areaIndex (1,2,4),true,(111023/1000000)⟩⟩, .regular ⟨.polynomial 53,[105, 98, 32, 15, 8],⟨areaIndex (2,5,7),true,(36287/250000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 105, 8, 71, 86],⟨areaIndex (1,3,9),true,(22967/200000)⟩⟩, .regular ⟨.polynomial 12,[2, 46, 113, 139, 119, 134, 90],⟨areaIndex (2,4,7),true,(7447/62500)⟩⟩,
   .regular ⟨.polynomial 14,[22, 6, 93, 16, 49, 130, 14],⟨areaIndex (1,5,8),true,(173589/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 7, 94, 140, 102, 131, 15],⟨areaIndex (2,5,8),true,(32483/200000)⟩⟩,
   .regular ⟨.polynomial 55,[111, 127, 101, 22, 108, 134, 40],⟨areaIndex (0,4,8),true,(20699/200000)⟩⟩, .regular ⟨.polynomial 56,[38, 125, 104, 13, 11, 126, 89],⟨areaIndex (3,7,8),true,(123489/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(123489/1000000)⟩, ⟨areaIndex (0,4,8),true,(20699/200000)⟩, ⟨areaIndex (2,5,8),true,(32483/200000)⟩,
   ⟨areaIndex (1,5,8),true,(173589/1000000)⟩, ⟨areaIndex (2,4,7),true,(7447/62500)⟩, ⟨areaIndex (1,3,9),true,(22967/200000)⟩,
   ⟨areaIndex (2,5,7),true,(36287/250000)⟩, ⟨areaIndex (1,2,4),true,(111023/1000000)⟩, ⟨areaIndex (0,5,9),true,(97691/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(81217/250000)⟩, ⟨areaIndex (0,4,8),true,(12179/125000)⟩, ⟨areaIndex (2,8,9),true,(311653/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[4, 126, 105, 9, 45, 127, 90],⟨areaIndex (4,7,8),true,(10367/100000)⟩⟩, .regular ⟨.polynomial 57,[106, 21, 53, 8, 25, 119, 18],⟨areaIndex (0,2,7),true,(175311/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[140, 49, 131, 123, 138, 21, 96],⟨areaIndex (3,5,8),true,(15637/125000)⟩⟩, .regular ⟨.polynomial 24,[100, 10, 108, 22, 5, 121, 20],⟨areaIndex (2,5,7),true,(2646/15625)⟩⟩,
   .regular ⟨.polynomial 25,[125, 0, 38, 47, 122, 116, 88],⟨areaIndex (1,3,7),true,(113857/1000000)⟩⟩, .regular ⟨.polynomial 30,[155, 4, 12, 57, 25, 110, 96],⟨areaIndex (1,7,8),true,(96079/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[26, 103, 140, 0, 153, 5, 93],⟨areaIndex (0,7,8),true,(94471/1000000)⟩⟩, .regular ⟨.polynomial 58,[14, 104, 26, 112, 50, 6, 91],⟨areaIndex (1,7,8),true,(3059/31250)⟩⟩,
   .regular ⟨.polynomial 32,[144, 1, 8],⟨areaIndex (0,3,7),true,(3887/12500)⟩⟩, .regular ⟨.polynomial 34,[10, 2, 8],⟨areaIndex (0,4,7),true,(75409/250000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 2, 10],⟨areaIndex (1,3,8),true,(167617/500000)⟩⟩, .regular ⟨.polynomial 36,[129, 3, 10],⟨areaIndex (1,4,8),true,(147279/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(147279/500000)⟩, ⟨areaIndex (1,3,8),true,(167617/500000)⟩, ⟨areaIndex (0,4,7),true,(75409/250000)⟩,
   ⟨areaIndex (0,3,7),true,(3887/12500)⟩, ⟨areaIndex (1,7,8),true,(3059/31250)⟩, ⟨areaIndex (0,7,8),true,(94471/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(96079/1000000)⟩, ⟨areaIndex (1,3,7),true,(113857/1000000)⟩, ⟨areaIndex (2,5,7),true,(2646/15625)⟩,
   ⟨areaIndex (3,5,8),true,(15637/125000)⟩, ⟨areaIndex (0,2,7),true,(175311/1000000)⟩, ⟨areaIndex (4,7,8),true,(10367/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 37,[51, 117, 12],⟨areaIndex (2,3,8),true,(392397/1000000)⟩⟩, .regular ⟨.polynomial 59,[97, 15, 53],⟨areaIndex (2,4,8),false,(561743/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 119, 13],⟨areaIndex (2,4,8),true,(157911/500000)⟩⟩, .regular ⟨.polynomial 39,[12, 15, 112],⟨areaIndex (3,5,7),true,(68317/200000)⟩⟩,
   .support 60 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [27, 2] ⟨areaIndex (2,4,9),true,(3513/25000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, true⟩,[112, 6, 153, 40, 111, 138],⟨areaIndex (1,4,8),false,(102479/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[113, 7, 154, 41, 152, 37, 121],⟨areaIndex (4,5,8),true,(156541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[113, 137, 9, 46, 163, 96, 132],⟨areaIndex (2,3,7),true,(883/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[114, 8, 21, 43, 34, 25, 120],⟨areaIndex (3,8,9),true,(941/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[113, 8, 157, 45, 113],⟨areaIndex (0,2,8),false,(82777/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[114, 9, 158, 46, 164, 64],⟨areaIndex (2,5,8),false,(376857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[115, 10, 159, 47, 113, 108],⟨areaIndex (2,8,9),false,(132921/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(132921/250000)⟩, ⟨areaIndex (2,5,8),false,(376857/1000000)⟩, ⟨areaIndex (0,2,8),false,(82777/200000)⟩,
   ⟨areaIndex (3,8,9),true,(941/5000)⟩, ⟨areaIndex (2,3,7),true,(883/5000)⟩, ⟨areaIndex (4,5,8),true,(156541/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(102479/200000)⟩, ⟨areaIndex (2,4,9),true,(3513/25000)⟩, ⟨areaIndex (3,5,7),true,(68317/200000)⟩,
   ⟨areaIndex (2,4,8),true,(157911/500000)⟩, ⟨areaIndex (2,4,8),false,(561743/1000000)⟩, ⟨areaIndex (2,3,8),true,(392397/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[6, 23, 16, 142, 146, 7, 35],⟨areaIndex (2,7,9),true,(141763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[67, 9, 21, 5, 67],⟨areaIndex (3,5,7),false,(17533/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[41, 26, 131, 6, 176, 47, 49],⟨areaIndex (0,1,7),true,(218619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[111, 8, 29, 12, 111],⟨areaIndex (2,4,8),false,(280841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[0, 27, 133, 32, 71, 47, 31],⟨areaIndex (1,5,7),true,(54889/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[5, 125, 4, 134, 171, 158, 37],⟨areaIndex (0,5,7),true,(4691/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 127, 30, 27, 174, 172, 28],⟨areaIndex (0,2,8),true,(210973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[44, 128, 30, 12, 51, 178, 4],⟨areaIndex (0,1,8),true,(111337/500000)⟩⟩,
   .regular ⟨.polynomial 42,[25, 24],⟨areaIndex (0,1,3),true,(699209/1000000)⟩⟩, .regular ⟨.polynomial 43,[26, 25],⟨areaIndex (0,1,4),true,(699209/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[27, 139],⟨areaIndex (0,2,4),true,(694321/1000000)⟩⟩, .regular ⟨.polynomial 44,[27, 132],⟨areaIndex (1,4,5),true,(348869/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(348869/500000)⟩, ⟨areaIndex (0,2,4),true,(694321/1000000)⟩, ⟨areaIndex (0,1,4),true,(699209/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(699209/1000000)⟩, ⟨areaIndex (0,1,8),true,(111337/500000)⟩, ⟨areaIndex (0,2,8),true,(210973/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(4691/50000)⟩, ⟨areaIndex (1,5,7),true,(54889/250000)⟩, ⟨areaIndex (2,4,8),false,(280841/500000)⟩,
   ⟨areaIndex (0,1,7),true,(218619/1000000)⟩, ⟨areaIndex (3,5,7),false,(17533/31250)⟩, ⟨areaIndex (2,7,9),true,(141763/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 1,[130, 9, 154],⟨areaIndex (0,4,7),false,(261587/500000)⟩⟩, .regular ⟨.polynomial 2,[131, 5, 38],⟨areaIndex (1,4,8),false,(31789/62500)⟩⟩,
   .regular ⟨.polynomial 46,[7, 174, 25],⟨areaIndex (0,2,3),true,(69637/100000)⟩⟩, .regular ⟨.polynomial 62,[37, 166, 14],⟨areaIndex (0,2,9),true,(205037/500000)⟩⟩,
   .regular ⟨.polynomial 47,[176, 166, 19],⟨areaIndex (0,3,9),true,(1871/5000)⟩⟩, .regular ⟨.polynomial 4,[128, 159, 12],⟨areaIndex (4,5,7),false,(284041/500000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 147, 42],⟨areaIndex (2,3,8),true,(393089/1000000)⟩⟩, .regular ⟨.polynomial 49,[148, 18, 139],⟨areaIndex (2,8,9),true,(327763/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[186, 170, 4, 173, 22],⟨areaIndex (0,5,9),true,(1413/12500)⟩⟩, .regular ⟨.polynomial 64,[12, 163, 18, 166, 139],⟨areaIndex (1,3,7),true,(29059/250000)⟩⟩,
   .regular ⟨.polynomial 6,[196, 157, 7, 168, 136],⟨areaIndex (1,2,3),true,(21833/200000)⟩⟩, .regular ⟨.polynomial 7,[197, 30, 12, 169, 137],⟨areaIndex (1,2,4),true,(57727/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(57727/500000)⟩, ⟨areaIndex (1,2,3),true,(21833/200000)⟩, ⟨areaIndex (1,3,7),true,(29059/250000)⟩,
   ⟨areaIndex (0,5,9),true,(1413/12500)⟩, ⟨areaIndex (2,8,9),true,(327763/1000000)⟩, ⟨areaIndex (2,3,8),true,(393089/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(284041/500000)⟩, ⟨areaIndex (0,3,9),true,(1871/5000)⟩, ⟨areaIndex (0,2,9),true,(205037/500000)⟩,
   ⟨areaIndex (0,2,3),true,(69637/100000)⟩, ⟨areaIndex (1,4,8),false,(31789/62500)⟩, ⟨areaIndex (0,4,7),false,(261587/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 54,[15, 159, 7, 1, 140],⟨areaIndex (1,3,9),true,(117733/1000000)⟩⟩, .regular ⟨.polynomial 65,[34, 146, 154, 30, 26],⟨areaIndex (4,7,8),true,(14571/125000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 41, 168, 11, 174, 189, 145],⟨areaIndex (2,4,7),true,(124967/1000000)⟩⟩, .regular ⟨.polynomial 14,[22, 52, 148, 17, 43, 185, 14],⟨areaIndex (1,5,8),true,(1481/8000)⟩⟩,
   .regular ⟨.polynomial 15,[48, 53, 149, 17, 157, 186, 15],⟨areaIndex (2,5,8),true,(86727/500000)⟩⟩, .regular ⟨.polynomial 55,[166, 182, 156, 22, 163, 189, 95],⟨areaIndex (0,4,8),true,(105031/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[34, 180, 159, 13, 11, 181, 144],⟨areaIndex (3,7,8),true,(65267/500000)⟩⟩, .regular ⟨.polynomial 57,[160, 21, 48, 7, 24, 173, 17],⟨areaIndex (0,2,7),true,(187867/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[194, 44, 185, 177, 192, 20, 150],⟨areaIndex (3,5,8),true,(15857/125000)⟩⟩, .regular ⟨.polynomial 24,[154, 9, 162, 21, 4, 175, 19],⟨areaIndex (2,5,7),true,(45101/250000)⟩⟩,
   .regular ⟨.polynomial 66,[169, 4, 17, 43, 18, 159, 150],⟨areaIndex (4,8,9),true,(92343/500000)⟩⟩, .regular ⟨.polynomial 67,[20, 156, 16, 29, 195, 1, 33],⟨areaIndex (0,2,8),true,(42213/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(42213/200000)⟩, ⟨areaIndex (4,8,9),true,(92343/500000)⟩, ⟨areaIndex (2,5,7),true,(45101/250000)⟩,
   ⟨areaIndex (3,5,8),true,(15857/125000)⟩, ⟨areaIndex (0,2,7),true,(187867/1000000)⟩, ⟨areaIndex (3,7,8),true,(65267/500000)⟩,
   ⟨areaIndex (0,4,8),true,(105031/1000000)⟩, ⟨areaIndex (2,5,8),true,(86727/500000)⟩, ⟨areaIndex (1,5,8),true,(1481/8000)⟩,
   ⟨areaIndex (2,4,7),true,(124967/1000000)⟩, ⟨areaIndex (4,7,8),true,(14571/125000)⟩, ⟨areaIndex (1,3,9),true,(117733/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 30,[210, 10, 12, 53, 26, 165, 151],⟨areaIndex (1,7,8),true,(19707/200000)⟩⟩, .regular ⟨.polynomial 31,[27, 158, 195, 0, 208, 11, 148],⟨areaIndex (0,7,8),true,(24139/250000)⟩⟩,
   .regular ⟨.polynomial 58,[14, 159, 26, 167, 105, 12, 146],⟨areaIndex (1,7,8),true,(100283/1000000)⟩⟩, .regular ⟨.polynomial 68,[3, 199, 20],⟨areaIndex (0,2,3),true,(348577/500000)⟩⟩,
   .regular ⟨.polynomial 68,[156, 4, 200],⟨areaIndex (2,3,8),false,(595217/1000000)⟩⟩, .regular ⟨.polynomial 32,[201, 3, 10],⟨areaIndex (0,3,7),true,(32009/100000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 4, 16],⟨areaIndex (0,4,7),true,(63631/200000)⟩⟩, .regular ⟨.polynomial 69,[13, 193, 8],⟨areaIndex (0,4,9),true,(382717/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[22, 5, 13],⟨areaIndex (1,3,8),true,(347053/1000000)⟩⟩, .regular ⟨.polynomial 36,[187, 6, 19],⟨areaIndex (1,4,8),true,(309851/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[50, 175, 15],⟨areaIndex (2,3,8),true,(200067/500000)⟩⟩, .regular ⟨.polynomial 59,[155, 18, 52],⟨areaIndex (2,4,8),false,(550643/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(550643/1000000)⟩, ⟨areaIndex (2,3,8),true,(200067/500000)⟩, ⟨areaIndex (1,4,8),true,(309851/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(347053/1000000)⟩, ⟨areaIndex (0,4,9),true,(382717/1000000)⟩, ⟨areaIndex (0,4,7),true,(63631/200000)⟩,
   ⟨areaIndex (0,3,7),true,(32009/100000)⟩, ⟨areaIndex (2,3,8),false,(595217/1000000)⟩, ⟨areaIndex (0,2,3),true,(348577/500000)⟩,
   ⟨areaIndex (1,7,8),true,(100283/1000000)⟩, ⟨areaIndex (0,7,8),true,(24139/250000)⟩, ⟨areaIndex (1,7,8),true,(19707/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 38,[21, 177, 22],⟨areaIndex (2,4,8),true,(66907/200000)⟩⟩, .regular ⟨.polynomial 39,[16, 18, 170],⟨areaIndex (3,5,7),true,(35039/100000)⟩⟩,
   .support 60 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [30, 2] ⟨areaIndex (2,4,9),true,(7567/50000)⟩, .regular ⟨.polynomial 40,[28],⟨areaIndex (1,2,5),true,(21833/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, true⟩,[171, 7, 212, 44, 170, 197],⟨areaIndex (1,4,8),false,(62309/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[172, 8, 213, 45, 211, 41, 180],⟨areaIndex (4,5,8),true,(251/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[172, 196, 11, 51, 14, 31, 191],⟨areaIndex (2,3,7),true,(8867/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[173, 9, 25, 47, 38, 30, 179],⟨areaIndex (3,8,9),true,(40097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[172, 9, 216, 20, 172],⟨areaIndex (0,2,8),false,(101537/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[173, 10, 217, 21, 223, 123],⟨areaIndex (2,5,8),false,(184127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[174, 11, 218, 22, 172, 167],⟨areaIndex (2,8,9),false,(8222/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[6, 33, 20, 201, 205, 8, 39],⟨areaIndex (2,7,9),true,(18567/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(18567/125000)⟩, ⟨areaIndex (2,8,9),false,(8222/15625)⟩, ⟨areaIndex (2,5,8),false,(184127/500000)⟩,
   ⟨areaIndex (0,2,8),false,(101537/250000)⟩, ⟨areaIndex (3,8,9),true,(40097/200000)⟩, ⟨areaIndex (2,3,7),true,(8867/50000)⟩,
   ⟨areaIndex (4,5,8),true,(251/1600)⟩, ⟨areaIndex (1,4,8),false,(62309/125000)⟩, ⟨areaIndex (1,2,5),true,(21833/200000)⟩,
   ⟨areaIndex (2,4,9),true,(7567/50000)⟩, ⟨areaIndex (3,5,7),true,(35039/100000)⟩, ⟨areaIndex (2,4,8),true,(66907/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[126, 10, 26, 5, 126],⟨areaIndex (3,5,7),false,(68657/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[20, 30, 190, 6, 235, 52, 53],⟨areaIndex (0,1,7),true,(14147/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[170, 8, 33, 13, 170],⟨areaIndex (2,4,8),false,(550309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[0, 37, 192, 36, 11, 51, 35],⟨areaIndex (1,5,7),true,(5647/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[5, 184, 4, 193, 230, 217, 43],⟨areaIndex (0,5,7),true,(96541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[47, 186, 39, 11, 55, 236, 3],⟨areaIndex (0,1,8),true,(114533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[48, 187, 40, 12, 55, 232, 34],⟨areaIndex (0,2,8),true,(108819/500000)⟩⟩, .regular ⟨.polynomial 42,[29, 28],⟨areaIndex (0,1,3),true,(703689/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[30, 29],⟨areaIndex (0,1,4),true,(703689/1000000)⟩⟩, .regular ⟨.polynomial 61,[31, 198],⟨areaIndex (0,2,4),true,(348203/500000)⟩⟩,
   .regular ⟨.polynomial 44,[31, 191],⟨areaIndex (1,4,5),true,(700133/1000000)⟩⟩, .regular ⟨.polynomial 1,[189, 9, 213],⟨areaIndex (0,4,7),false,(515441/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(515441/1000000)⟩, ⟨areaIndex (1,4,5),true,(700133/1000000)⟩, ⟨areaIndex (0,2,4),true,(348203/500000)⟩,
   ⟨areaIndex (0,1,4),true,(703689/1000000)⟩, ⟨areaIndex (0,1,3),true,(703689/1000000)⟩, ⟨areaIndex (0,2,8),true,(108819/500000)⟩,
   ⟨areaIndex (0,1,8),true,(114533/500000)⟩, ⟨areaIndex (0,5,7),true,(96541/1000000)⟩, ⟨areaIndex (1,5,7),true,(5647/25000)⟩,
   ⟨areaIndex (2,4,8),false,(550309/1000000)⟩, ⟨areaIndex (0,1,7),true,(14147/62500)⟩, ⟨areaIndex (3,5,7),false,(68657/125000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 46,[5, 232, 25],⟨areaIndex (0,2,3),true,(177693/250000)⟩⟩, .regular ⟨.polynomial 62,[41, 224, 13],⟨areaIndex (0,2,9),true,(429403/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[234, 224, 18],⟨areaIndex (0,3,9),true,(77297/200000)⟩⟩, .regular ⟨.polynomial 4,[186, 217, 11],⟨areaIndex (4,5,7),false,(280879/500000)⟩⟩,
   .regular ⟨.polynomial 70,[21, 42, 26],⟨areaIndex (2,3,5),true,(354067/500000)⟩⟩, .regular ⟨.polynomial 48,[22, 206, 46],⟨areaIndex (2,3,8),true,(200437/500000)⟩⟩,
   .regular ⟨.polynomial 49,[207, 18, 198],⟨areaIndex (2,8,9),true,(41817/125000)⟩⟩, .regular ⟨.polynomial 63,[245, 229, 5, 232, 22],⟨areaIndex (0,5,9),true,(5981/50000)⟩⟩,
   .regular ⟨.polynomial 6,[254, 215, 7, 226, 194],⟨areaIndex (1,2,3),true,(111157/1000000)⟩⟩, .regular ⟨.polynomial 7,[255, 30, 11, 227, 195],⟨areaIndex (1,2,4),true,(58619/500000)⟩⟩,
   .regular ⟨.polynomial 54,[14, 217, 7, 1, 198],⟨areaIndex (1,3,9),true,(3767/31250)⟩⟩, .regular ⟨.polynomial 71,[243, 54, 236, 5, 26],⟨areaIndex (3,5,8),true,(131509/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(131509/1000000)⟩, ⟨areaIndex (1,3,9),true,(3767/31250)⟩, ⟨areaIndex (1,2,4),true,(58619/500000)⟩,
   ⟨areaIndex (1,2,3),true,(111157/1000000)⟩, ⟨areaIndex (0,5,9),true,(5981/50000)⟩, ⟨areaIndex (2,8,9),true,(41817/125000)⟩,
   ⟨areaIndex (2,3,8),true,(200437/500000)⟩, ⟨areaIndex (2,3,5),true,(354067/500000)⟩, ⟨areaIndex (4,5,7),false,(280879/500000)⟩,
   ⟨areaIndex (0,3,9),true,(77297/200000)⟩, ⟨areaIndex (0,2,9),true,(429403/1000000)⟩, ⟨areaIndex (0,2,3),true,(177693/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 72,[6, 205, 213, 0, 26],⟨areaIndex (3,7,8),true,(134449/1000000)⟩⟩, .regular ⟨.polynomial 65,[36, 206, 214, 31, 27],⟨areaIndex (4,7,8),true,(62051/500000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 44, 228, 13, 234, 249, 205],⟨areaIndex (2,4,7),true,(64167/500000)⟩⟩, .regular ⟨.polynomial 14,[23, 57, 208, 18, 48, 245, 15],⟨areaIndex (1,5,8),true,(95543/500000)⟩⟩,
   .regular ⟨.polynomial 15,[54, 58, 209, 18, 217, 246, 16],⟨areaIndex (2,5,8),true,(179191/1000000)⟩⟩, .regular ⟨.polynomial 55,[226, 242, 216, 22, 223, 249, 155],⟨areaIndex (0,4,8),true,(52857/500000)⟩⟩,
   .regular ⟨.polynomial 57,[219, 21, 52, 8, 23, 232, 37],⟨areaIndex (0,2,7),true,(194601/1000000)⟩⟩, .regular ⟨.polynomial 24,[212, 9, 220, 20, 2, 233, 38],⟨areaIndex (2,5,7),true,(23241/125000)⟩⟩,
   .regular ⟨.polynomial 73,[41, 30, 48, 240, 18, 234, 207],⟨areaIndex (1,7,9),true,(124663/1000000)⟩⟩, .regular ⟨.polynomial 25,[238, 1, 151, 41, 235, 16, 201],⟨areaIndex (1,3,7),true,(1846/15625)⟩⟩,
   .regular ⟨.polynomial 66,[229, 4, 19, 45, 20, 219, 210],⟨areaIndex (4,8,9),true,(199113/1000000)⟩⟩, .regular ⟨.polynomial 67,[22, 216, 17, 30, 255, 3, 34],⟨areaIndex (0,2,8),true,(222289/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(222289/1000000)⟩, ⟨areaIndex (4,8,9),true,(199113/1000000)⟩, ⟨areaIndex (1,3,7),true,(1846/15625)⟩,
   ⟨areaIndex (1,7,9),true,(124663/1000000)⟩, ⟨areaIndex (2,5,7),true,(23241/125000)⟩, ⟨areaIndex (0,2,7),true,(194601/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(52857/500000)⟩, ⟨areaIndex (2,5,8),true,(179191/1000000)⟩, ⟨areaIndex (1,5,8),true,(95543/500000)⟩,
   ⟨areaIndex (2,4,7),true,(64167/500000)⟩, ⟨areaIndex (4,7,8),true,(62051/500000)⟩, ⟨areaIndex (3,7,8),true,(134449/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 31,[27, 217, 254, 57, 267, 10, 207],⟨areaIndex (0,7,8),true,(98009/1000000)⟩⟩, .regular ⟨.polynomial 58,[15, 218, 26, 226, 45, 11, 205],⟨areaIndex (1,7,8),true,(50851/500000)⟩⟩,
   .regular ⟨.polynomial 68,[2, 258, 20],⟨areaIndex (0,2,3),true,(716163/1000000)⟩⟩, .regular ⟨.polynomial 68,[215, 3, 259],⟨areaIndex (2,3,8),false,(583993/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[260, 3, 15],⟨areaIndex (0,3,7),true,(162729/500000)⟩⟩, .regular ⟨.polynomial 34,[11, 4, 15],⟨areaIndex (0,4,7),true,(13113/40000)⟩⟩,
   .regular ⟨.polynomial 69,[12, 252, 7],⟨areaIndex (0,4,9),true,(397827/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 5, 18],⟨areaIndex (1,3,8),true,(70859/200000)⟩⟩,
   .regular ⟨.polynomial 36,[246, 6, 18],⟨areaIndex (1,4,8),true,(79701/250000)⟩⟩, .regular ⟨.polynomial 37,[50, 234, 20],⟨areaIndex (2,3,8),true,(404789/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[214, 17, 52],⟨areaIndex (2,4,8),false,(136143/250000)⟩⟩, .regular ⟨.polynomial 38,[20, 236, 21],⟨areaIndex (2,4,8),true,(86359/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(86359/250000)⟩, ⟨areaIndex (2,4,8),false,(136143/250000)⟩, ⟨areaIndex (2,3,8),true,(404789/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(79701/250000)⟩, ⟨areaIndex (1,3,8),true,(70859/200000)⟩, ⟨areaIndex (0,4,9),true,(397827/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(13113/40000)⟩, ⟨areaIndex (0,3,7),true,(162729/500000)⟩, ⟨areaIndex (2,3,8),false,(583993/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(716163/1000000)⟩, ⟨areaIndex (1,7,8),true,(50851/500000)⟩, ⟨areaIndex (0,7,8),true,(98009/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 39,[24, 23, 229],⟨areaIndex (3,5,7),true,(179479/500000)⟩⟩, .support 60 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [30, 2] ⟨areaIndex (2,4,9),true,(39113/250000)⟩,
   .regular ⟨.polynomial 40,[29],⟨areaIndex (1,2,5),true,(111157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, true⟩,[230, 7, 271, 45, 229, 256],⟨areaIndex (1,4,8),false,(491349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[231, 8, 272, 46, 270, 41, 239],⟨areaIndex (4,5,8),true,(19641/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[231, 255, 11, 51, 14, 32, 250],⟨areaIndex (2,3,7),true,(90391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[232, 9, 24, 48, 39, 31, 238],⟨areaIndex (3,8,9),true,(26071/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[232, 22, 266, 53, 278, 260, 239],⟨areaIndex (3,4,7),true,(25113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[232, 10, 276, 20, 232],⟨areaIndex (0,2,8),false,(401493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[233, 11, 277, 21, 232, 254],⟨areaIndex (2,4,8),false,(542381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[234, 12, 278, 22, 284, 184],⟨areaIndex (2,5,8),false,(363077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[235, 13, 279, 23, 233, 228],⟨areaIndex (2,8,9),false,(32633/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(32633/62500)⟩, ⟨areaIndex (2,5,8),false,(363077/1000000)⟩, ⟨areaIndex (2,4,8),false,(542381/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(401493/1000000)⟩, ⟨areaIndex (3,4,7),true,(25113/250000)⟩, ⟨areaIndex (3,8,9),true,(26071/125000)⟩,
   ⟨areaIndex (2,3,7),true,(90391/500000)⟩, ⟨areaIndex (4,5,8),true,(19641/125000)⟩, ⟨areaIndex (1,4,8),false,(491349/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(111157/1000000)⟩, ⟨areaIndex (2,4,9),true,(39113/250000)⟩, ⟨areaIndex (3,5,7),true,(179479/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[8, 34, 22, 262, 266, 10, 41],⟨areaIndex (2,7,9),true,(3037/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[187, 12, 29, 7, 187],⟨areaIndex (3,5,7),false,(54029/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[22, 37, 251, 8, 296, 54, 56],⟨areaIndex (0,1,7),true,(58093/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[5, 37, 252, 36, 12, 52, 35],⟨areaIndex (1,5,7),true,(115529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[4, 244, 3, 253, 290, 277, 44],⟨areaIndex (0,5,7),true,(97741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 246, 40, 41, 26, 291, 34],⟨areaIndex (0,2,8),true,(44999/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[50, 247, 40, 13, 57, 297, 3],⟨areaIndex (0,1,8),true,(58271/250000)⟩⟩, .regular ⟨.polynomial 42,[30, 29],⟨areaIndex (0,1,3),true,(706561/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[31, 30],⟨areaIndex (0,1,4),true,(706561/1000000)⟩⟩, .regular ⟨.polynomial 61,[32, 258],⟨areaIndex (0,2,4),true,(697859/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[32, 251],⟨areaIndex (1,4,5),true,(43847/62500)⟩⟩, .regular ⟨.polynomial 1,[249, 8, 273],⟨areaIndex (0,4,7),false,(509421/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(509421/1000000)⟩, ⟨areaIndex (1,4,5),true,(43847/62500)⟩, ⟨areaIndex (0,2,4),true,(697859/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(706561/1000000)⟩, ⟨areaIndex (0,1,3),true,(706561/1000000)⟩, ⟨areaIndex (0,1,8),true,(58271/250000)⟩,
   ⟨areaIndex (0,2,8),true,(44999/200000)⟩, ⟨areaIndex (0,5,7),true,(97741/1000000)⟩, ⟨areaIndex (1,5,7),true,(115529/500000)⟩,
   ⟨areaIndex (0,1,7),true,(58093/250000)⟩, ⟨areaIndex (3,5,7),false,(54029/100000)⟩, ⟨areaIndex (2,7,9),true,(3037/20000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 46,[6, 292, 26],⟨areaIndex (0,2,3),true,(22587/31250)⟩⟩, .regular ⟨.polynomial 62,[42, 284, 12],⟨areaIndex (0,2,9),true,(439451/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[294, 284, 19],⟨areaIndex (0,3,9),true,(49321/125000)⟩⟩, .regular ⟨.polynomial 70,[21, 43, 26],⟨areaIndex (2,3,5),true,(181417/250000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 265, 51],⟨areaIndex (2,3,8),true,(408231/1000000)⟩⟩, .regular ⟨.polynomial 49,[266, 16, 257],⟨areaIndex (2,8,9),true,(6757/20000)⟩⟩,
   .regular ⟨.polynomial 63,[304, 288, 4, 291, 21],⟨areaIndex (0,5,9),true,(61667/500000)⟩⟩, .regular ⟨.polynomial 6,[313, 274, 6, 285, 253],⟨areaIndex (1,2,3),true,(56409/500000)⟩⟩,
   .regular ⟨.polynomial 7,[314, 30, 10, 286, 254],⟨areaIndex (1,2,4),true,(59073/500000)⟩⟩, .regular ⟨.polynomial 54,[13, 276, 6, 1, 257],⟨areaIndex (1,3,9),true,(122569/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[302, 53, 295, 5, 25],⟨areaIndex (3,5,8),true,(136067/1000000)⟩⟩, .regular ⟨.polynomial 72,[6, 264, 272, 0, 24],⟨areaIndex (3,7,8),true,(69709/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(69709/500000)⟩, ⟨areaIndex (3,5,8),true,(136067/1000000)⟩, ⟨areaIndex (1,3,9),true,(122569/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(59073/500000)⟩, ⟨areaIndex (1,2,3),true,(56409/500000)⟩, ⟨areaIndex (0,5,9),true,(61667/500000)⟩,
   ⟨areaIndex (2,8,9),true,(6757/20000)⟩, ⟨areaIndex (2,3,8),true,(408231/1000000)⟩, ⟨areaIndex (2,3,5),true,(181417/250000)⟩,
   ⟨areaIndex (0,3,9),true,(49321/125000)⟩, ⟨areaIndex (0,2,9),true,(439451/1000000)⟩, ⟨areaIndex (0,2,3),true,(22587/31250)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 65,[36, 265, 273, 31, 25],⟨areaIndex (4,7,8),true,(16091/125000)⟩⟩, .regular ⟨.polynomial 12,[4, 44, 287, 12, 293, 308, 264],⟨areaIndex (2,4,7),true,(130653/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[22, 56, 267, 17, 48, 304, 14],⟨areaIndex (1,5,8),true,(39101/200000)⟩⟩, .regular ⟨.polynomial 15,[55, 57, 268, 17, 276, 305, 15],⟨areaIndex (2,5,8),true,(91481/500000)⟩⟩,
   .regular ⟨.polynomial 55,[285, 301, 275, 22, 282, 308, 214],⟨areaIndex (0,4,8),true,(26617/250000)⟩⟩, .regular ⟨.polynomial 57,[278, 20, 52, 8, 23, 291, 37],⟨areaIndex (0,2,7),true,(99943/500000)⟩⟩,
   .regular ⟨.polynomial 24,[271, 9, 279, 19, 2, 292, 38],⟨areaIndex (2,5,7),true,(94889/500000)⟩⟩, .regular ⟨.polynomial 73,[41, 28, 48, 299, 17, 293, 266],⟨areaIndex (1,7,9),true,(129703/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[297, 1, 36, 41, 294, 16, 260],⟨areaIndex (1,3,7),true,(3777/31250)⟩⟩, .regular ⟨.polynomial 66,[288, 4, 18, 45, 19, 278, 269],⟨areaIndex (4,8,9),true,(208019/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[21, 275, 17, 29, 314, 3, 32],⟨areaIndex (0,2,8),true,(23093/100000)⟩⟩, .regular ⟨.polynomial 31,[26, 276, 313, 57, 326, 10, 266],⟨areaIndex (0,7,8),true,(98951/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(98951/1000000)⟩, ⟨areaIndex (0,2,8),true,(23093/100000)⟩, ⟨areaIndex (4,8,9),true,(208019/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(3777/31250)⟩, ⟨areaIndex (1,7,9),true,(129703/1000000)⟩, ⟨areaIndex (2,5,7),true,(94889/500000)⟩,
   ⟨areaIndex (0,2,7),true,(99943/500000)⟩, ⟨areaIndex (0,4,8),true,(26617/250000)⟩, ⟨areaIndex (2,5,8),true,(91481/500000)⟩,
   ⟨areaIndex (1,5,8),true,(39101/200000)⟩, ⟨areaIndex (2,4,7),true,(130653/1000000)⟩, ⟨areaIndex (4,7,8),true,(16091/125000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 58,[15, 277, 25, 285, 45, 11, 264],⟨areaIndex (1,7,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 68,[2, 317, 20],⟨areaIndex (0,2,3),true,(732161/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[274, 3, 318],⟨areaIndex (2,3,8),false,(71919/125000)⟩⟩, .regular ⟨.polynomial 32,[319, 3, 15],⟨areaIndex (0,3,7),true,(331369/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 4, 15],⟨areaIndex (0,4,7),true,(334147/1000000)⟩⟩, .regular ⟨.polynomial 69,[12, 311, 7],⟨areaIndex (0,4,9),true,(407487/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[9, 38, 53],⟨areaIndex (1,3,5),true,(4443/6250)⟩⟩, .regular ⟨.polynomial 35,[10, 6, 19],⟨areaIndex (1,3,8),true,(181547/500000)⟩⟩,
   .regular ⟨.polynomial 36,[306, 7, 19],⟨areaIndex (1,4,8),true,(16227/50000)⟩⟩, .regular ⟨.polynomial 37,[51, 294, 21],⟨areaIndex (2,3,8),true,(1033/2500)⟩⟩,
   .regular ⟨.polynomial 59,[274, 18, 53],⟨areaIndex (2,4,8),false,(135137/250000)⟩⟩, .regular ⟨.polynomial 38,[21, 296, 22],⟨areaIndex (2,4,8),true,(352381/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(352381/1000000)⟩, ⟨areaIndex (2,4,8),false,(135137/250000)⟩, ⟨areaIndex (2,3,8),true,(1033/2500)⟩,
   ⟨areaIndex (1,4,8),true,(16227/50000)⟩, ⟨areaIndex (1,3,8),true,(181547/500000)⟩, ⟨areaIndex (1,3,5),true,(4443/6250)⟩,
   ⟨areaIndex (0,4,9),true,(407487/1000000)⟩, ⟨areaIndex (0,4,7),true,(334147/1000000)⟩, ⟨areaIndex (0,3,7),true,(331369/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(71919/125000)⟩, ⟨areaIndex (0,2,3),true,(732161/1000000)⟩, ⟨areaIndex (1,7,8),true,(25703/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 39,[25, 24, 289],⟨areaIndex (3,5,7),true,(73697/200000)⟩⟩, .regular ⟨.polynomial 75,[56, 24, 290],⟨areaIndex (4,5,7),true,(47357/125000)⟩⟩,
   .support 60 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [32, 3] ⟨areaIndex (2,4,9),true,(159331/1000000)⟩, .regular ⟨.polynomial 40,[31],⟨areaIndex (1,2,5),true,(56409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[291, 8, 332, 45, 330, 41, 299],⟨areaIndex (4,5,8),true,(157277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,3, false⟩,[291, 315, 12, 50, 292, 336],⟨areaIndex (0,3,7),false,(31829/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[292, 316, 13, 51, 16, 34, 311],⟨areaIndex (2,3,7),true,(183637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[293, 10, 26, 48, 40, 33, 299],⟨areaIndex (3,8,9),true,(214011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[293, 24, 327, 53, 339, 321, 300],⟨areaIndex (3,4,7),true,(100501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[293, 11, 337, 22, 293],⟨areaIndex (0,2,8),false,(196541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,4, true⟩,[294, 12, 338, 23, 296, 37, 323],⟨areaIndex (1,4,8),false,(242139/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[295, 13, 339, 24, 294, 316],⟨areaIndex (2,4,8),false,(532773/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(532773/1000000)⟩, ⟨areaIndex (1,4,8),false,(242139/500000)⟩, ⟨areaIndex (0,2,8),false,(196541/500000)⟩,
   ⟨areaIndex (3,4,7),true,(100501/1000000)⟩, ⟨areaIndex (3,8,9),true,(214011/1000000)⟩, ⟨areaIndex (2,3,7),true,(183637/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(31829/62500)⟩, ⟨areaIndex (4,5,8),true,(157277/1000000)⟩, ⟨areaIndex (1,2,5),true,(56409/500000)⟩,
   ⟨areaIndex (2,4,9),true,(159331/1000000)⟩, ⟨areaIndex (4,5,7),true,(47357/125000)⟩, ⟨areaIndex (3,5,7),true,(73697/200000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[296, 14, 340, 25, 346, 246],⟨areaIndex (2,5,8),false,(88431/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[297, 15, 341, 26, 295, 290],⟨areaIndex (2,8,9),false,(518987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[3, 37, 25, 324, 328, 11, 44],⟨areaIndex (2,7,9),true,(77051/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[249, 14, 32, 8, 249],⟨areaIndex (3,5,7),false,(106717/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[25, 40, 313, 9, 358, 56, 57],⟨areaIndex (0,1,7),true,(236887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[26, 41, 314, 10, 13, 22, 38],⟨areaIndex (1,5,7),true,(5897/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[4, 306, 3, 315, 352, 339, 47],⟨areaIndex (0,5,7),true,(19687/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 308, 43, 44, 59, 358, 2],⟨areaIndex (0,1,8),true,(236631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 309, 44, 45, 30, 354, 38],⟨areaIndex (0,2,8),true,(231657/1000000)⟩⟩, .regular ⟨.polynomial 42,[33, 32],⟨areaIndex (0,1,3),true,(708613/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[34, 33],⟨areaIndex (0,1,4),true,(708613/1000000)⟩⟩, .regular ⟨.polynomial 61,[35, 320],⟨areaIndex (0,2,4),true,(698801/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(698801/1000000)⟩, ⟨areaIndex (0,1,4),true,(708613/1000000)⟩, ⟨areaIndex (0,1,3),true,(708613/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(231657/1000000)⟩, ⟨areaIndex (0,1,8),true,(236631/1000000)⟩, ⟨areaIndex (0,5,7),true,(19687/200000)⟩,
   ⟨areaIndex (1,5,7),true,(5897/25000)⟩, ⟨areaIndex (0,1,7),true,(236887/1000000)⟩, ⟨areaIndex (3,5,7),false,(106717/200000)⟩,
   ⟨areaIndex (2,7,9),true,(77051/500000)⟩, ⟨areaIndex (2,8,9),false,(518987/1000000)⟩, ⟨areaIndex (2,5,8),false,(88431/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 1,[310, 7, 334],⟨areaIndex (0,4,7),false,(252453/500000)⟩⟩, .regular ⟨.polynomial 46,[4, 353, 27],⟨areaIndex (0,2,3),true,(737857/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[44, 345, 11],⟨areaIndex (0,2,9),true,(111747/250000)⟩⟩, .regular ⟨.polynomial 47,[355, 345, 19],⟨areaIndex (0,3,9),true,(400011/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[338, 10, 26],⟨areaIndex (1,4,5),true,(88467/125000)⟩⟩, .regular ⟨.polynomial 70,[22, 46, 28],⟨areaIndex (2,3,5),true,(7419/10000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 327, 54],⟨areaIndex (2,3,8),true,(83211/200000)⟩⟩, .regular ⟨.polynomial 76,[53, 48, 29],⟨areaIndex (2,4,5),true,(699287/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[329, 17, 320],⟨areaIndex (2,8,9),true,(170051/500000)⟩⟩, .regular ⟨.polynomial 77,[28, 56, 322],⟨areaIndex (4,5,7),true,(75801/200000)⟩⟩,
   .regular ⟨.polynomial 63,[368, 352, 7, 355, 24],⟨areaIndex (0,5,9),true,(31939/250000)⟩⟩, .regular ⟨.polynomial 6,[377, 338, 9, 349, 317],⟨areaIndex (1,2,3),true,(114903/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(114903/1000000)⟩, ⟨areaIndex (0,5,9),true,(31939/250000)⟩, ⟨areaIndex (4,5,7),true,(75801/200000)⟩,
   ⟨areaIndex (2,8,9),true,(170051/500000)⟩, ⟨areaIndex (2,4,5),true,(699287/1000000)⟩, ⟨areaIndex (2,3,8),true,(83211/200000)⟩,
   ⟨areaIndex (2,3,5),true,(7419/10000)⟩, ⟨areaIndex (1,4,5),true,(88467/125000)⟩, ⟨areaIndex (0,3,9),true,(400011/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(111747/250000)⟩, ⟨areaIndex (0,2,3),true,(737857/1000000)⟩, ⟨areaIndex (0,4,7),false,(252453/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 7,[378, 33, 12, 350, 318],⟨areaIndex (1,2,4),true,(4747/40000)⟩⟩, .regular ⟨.polynomial 71,[365, 57, 358, 6, 27],⟨areaIndex (3,5,8),true,(70861/500000)⟩⟩,
   .regular ⟨.polynomial 72,[7, 327, 335, 0, 25],⟨areaIndex (3,7,8),true,(18331/125000)⟩⟩, .regular ⟨.polynomial 65,[39, 328, 336, 34, 26],⟨areaIndex (4,7,8),true,(133997/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 48, 350, 14, 356, 371, 327],⟨areaIndex (2,4,7),true,(133237/1000000)⟩⟩, .regular ⟨.polynomial 78,[58, 369, 330, 15, 338, 371, 35],⟨areaIndex (2,5,8),true,(11649/62500)⟩⟩,
   .regular ⟨.polynomial 14,[24, 61, 331, 19, 53, 368, 17],⟨areaIndex (1,5,8),true,(199197/1000000)⟩⟩, .regular ⟨.polynomial 55,[348, 364, 338, 22, 11, 371, 277],⟨areaIndex (0,4,8),true,(53847/500000)⟩⟩,
   .regular ⟨.polynomial 57,[341, 21, 56, 7, 23, 354, 33],⟨areaIndex (0,2,7),true,(12801/62500)⟩⟩, .regular ⟨.polynomial 24,[334, 8, 342, 16, 3, 355, 34],⟨areaIndex (2,5,7),true,(38899/200000)⟩⟩,
   .regular ⟨.polynomial 73,[43, 29, 52, 362, 19, 356, 329],⟨areaIndex (1,7,9),true,(16637/125000)⟩⟩, .regular ⟨.polynomial 25,[360, 1, 38, 43, 357, 17, 323],⟨areaIndex (1,3,7),true,(61779/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(61779/500000)⟩, ⟨areaIndex (1,7,9),true,(16637/125000)⟩, ⟨areaIndex (2,5,7),true,(38899/200000)⟩,
   ⟨areaIndex (0,2,7),true,(12801/62500)⟩, ⟨areaIndex (0,4,8),true,(53847/500000)⟩, ⟨areaIndex (1,5,8),true,(199197/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(11649/62500)⟩, ⟨areaIndex (2,4,7),true,(133237/1000000)⟩, ⟨areaIndex (4,7,8),true,(133997/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(18331/125000)⟩, ⟨areaIndex (3,5,8),true,(70861/500000)⟩, ⟨areaIndex (1,2,4),true,(4747/40000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 66,[351, 4, 20, 48, 21, 341, 332],⟨areaIndex (4,8,9),true,(107053/500000)⟩⟩, .regular ⟨.polynomial 67,[23, 338, 18, 30, 377, 3, 33],⟨areaIndex (0,2,8),true,(47851/200000)⟩⟩,
   .regular ⟨.polynomial 79,[24, 339, 380, 347, 384, 11, 284],⟨areaIndex (0,7,8),true,(100229/1000000)⟩⟩, .regular ⟨.polynomial 58,[14, 340, 22, 348, 47, 11, 327],⟨areaIndex (1,7,8),true,(104439/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[2, 380, 21],⟨areaIndex (0,2,3),true,(74831/100000)⟩⟩, .regular ⟨.polynomial 68,[337, 3, 381],⟨areaIndex (2,3,8),false,(567027/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[382, 3, 15],⟨areaIndex (0,3,7),true,(339877/1000000)⟩⟩, .regular ⟨.polynomial 34,[11, 4, 15],⟨areaIndex (0,4,7),true,(2137/6250)⟩⟩,
   .regular ⟨.polynomial 69,[12, 374, 7],⟨areaIndex (0,4,9),true,(1037/2500)⟩⟩, .regular ⟨.polynomial 74,[9, 39, 56],⟨areaIndex (1,3,5),true,(727923/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 6, 19],⟨areaIndex (1,3,8),true,(74929/200000)⟩⟩, .regular ⟨.polynomial 80,[369, 41, 25],⟨areaIndex (1,4,5),true,(141577/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(141577/200000)⟩, ⟨areaIndex (1,3,8),true,(74929/200000)⟩, ⟨areaIndex (1,3,5),true,(727923/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(1037/2500)⟩, ⟨areaIndex (0,4,7),true,(2137/6250)⟩, ⟨areaIndex (0,3,7),true,(339877/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(567027/1000000)⟩, ⟨areaIndex (0,2,3),true,(74831/100000)⟩, ⟨areaIndex (1,7,8),true,(104439/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(100229/1000000)⟩, ⟨areaIndex (0,2,8),true,(47851/200000)⟩, ⟨areaIndex (4,8,9),true,(107053/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 37,[53, 357, 21],⟨areaIndex (2,3,8),true,(84657/200000)⟩⟩, .regular ⟨.polynomial 38,[20, 358, 21],⟨areaIndex (2,4,8),true,(180117/500000)⟩⟩,
   .regular ⟨.polynomial 39,[24, 23, 351],⟨areaIndex (3,5,7),true,(38137/100000)⟩⟩, .regular ⟨.polynomial 75,[58, 23, 352],⟨areaIndex (4,5,7),true,(192137/500000)⟩⟩,
   .support 60 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [31, 52] ⟨areaIndex (2,4,9),true,(81489/500000)⟩, .regular ⟨.polynomial 40,[29],⟨areaIndex (1,2,5),true,(114903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[353, 7, 394, 46, 392, 6, 361],⟨areaIndex (4,5,8),true,(78973/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[353, 377, 11, 50, 14, 31, 372],⟨areaIndex (2,3,7),true,(186733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[353, 21, 387, 51, 399, 381, 360],⟨areaIndex (3,4,7),true,(50267/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[353, 8, 397, 19, 353],⟨areaIndex (0,2,8),false,(382997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,4, true⟩,[354, 9, 398, 20, 356, 33, 383],⟨areaIndex (1,4,8),false,(23757/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[355, 10, 399, 21, 353, 348],⟨areaIndex (2,8,9),false,(12899/25000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(12899/25000)⟩, ⟨areaIndex (1,4,8),false,(23757/50000)⟩, ⟨areaIndex (0,2,8),false,(382997/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(50267/500000)⟩, ⟨areaIndex (2,3,7),true,(186733/1000000)⟩, ⟨areaIndex (4,5,8),true,(78973/500000)⟩,
   ⟨areaIndex (1,2,5),true,(114903/1000000)⟩, ⟨areaIndex (2,4,9),true,(81489/500000)⟩, ⟨areaIndex (4,5,7),true,(192137/500000)⟩,
   ⟨areaIndex (3,5,7),true,(38137/100000)⟩, ⟨areaIndex (2,4,8),true,(180117/500000)⟩, ⟨areaIndex (2,3,8),true,(84657/200000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[351, 8, 54, 382, 351],⟨areaIndex (1,5,7),false,(100841/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[2, 33, 21, 383, 387, 8, 40],⟨areaIndex (2,7,9),true,(156747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[308, 11, 28, 6, 358, 404],⟨areaIndex (0,3,7),false,(502151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[309, 12, 29, 7, 309],⟨areaIndex (2,5,7),false,(338897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[310, 13, 30, 8, 310],⟨areaIndex (3,5,7),false,(131443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[311, 39, 35, 16, 311],⟨areaIndex (2,5,8),false,(341993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[24, 39, 375, 10, 420, 56, 58],⟨areaIndex (0,1,7),true,(241269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[25, 40, 376, 11, 13, 21, 36],⟨areaIndex (1,5,7),true,(121603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[8, 368, 6, 377, 414, 401, 45],⟨areaIndex (0,5,7),true,(1551/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 370, 42, 43, 59, 420, 2],⟨areaIndex (0,1,8),true,(241857/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[31, 30],⟨areaIndex (0,1,3),true,(355759/500000)⟩⟩, .regular ⟨.polynomial 43,[32, 31],⟨areaIndex (0,1,4),true,(355759/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(355759/500000)⟩, ⟨areaIndex (0,1,3),true,(355759/500000)⟩, ⟨areaIndex (0,1,8),true,(241857/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(1551/15625)⟩, ⟨areaIndex (1,5,7),true,(121603/500000)⟩, ⟨areaIndex (0,1,7),true,(241269/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(341993/1000000)⟩, ⟨areaIndex (3,5,7),false,(131443/250000)⟩, ⟨areaIndex (2,5,7),false,(338897/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(502151/1000000)⟩, ⟨areaIndex (2,7,9),true,(156747/1000000)⟩, ⟨areaIndex (1,5,7),false,(100841/250000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 1,[370, 5, 394],⟨areaIndex (0,4,7),false,(125131/250000)⟩⟩, .regular ⟨.polynomial 46,[35, 413, 24],⟨areaIndex (0,2,3),true,(37777/50000)⟩⟩,
   .regular ⟨.polynomial 3,[36, 42, 24],⟨areaIndex (0,2,4),true,(707183/1000000)⟩⟩, .regular ⟨.polynomial 62,[42, 406, 13],⟨areaIndex (0,2,9),true,(454563/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[40, 8, 25],⟨areaIndex (1,3,5),true,(374067/500000)⟩⟩, .regular ⟨.polynomial 4,[399, 9, 25],⟨areaIndex (1,4,5),true,(4503/6250)⟩⟩,
   .regular ⟨.polynomial 70,[22, 44, 27],⟨areaIndex (2,3,5),true,(381299/500000)⟩⟩, .regular ⟨.polynomial 48,[23, 388, 52],⟨areaIndex (2,3,8),true,(426381/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[51, 46, 28],⟨areaIndex (2,4,5),true,(356003/500000)⟩⟩, .regular ⟨.polynomial 49,[390, 19, 381],⟨areaIndex (2,8,9),true,(342747/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[27, 54, 383],⟨areaIndex (4,5,7),true,(384943/1000000)⟩⟩, .regular ⟨.polynomial 63,[429, 413, 7, 416, 25],⟨areaIndex (0,5,9),true,(831/6250)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(831/6250)⟩, ⟨areaIndex (4,5,7),true,(384943/1000000)⟩, ⟨areaIndex (2,8,9),true,(342747/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(356003/500000)⟩, ⟨areaIndex (2,3,8),true,(426381/1000000)⟩, ⟨areaIndex (2,3,5),true,(381299/500000)⟩,
   ⟨areaIndex (1,4,5),true,(4503/6250)⟩, ⟨areaIndex (1,3,5),true,(374067/500000)⟩, ⟨areaIndex (0,2,9),true,(454563/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(707183/1000000)⟩, ⟨areaIndex (0,2,3),true,(37777/50000)⟩, ⟨areaIndex (0,4,7),false,(125131/250000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 6,[438, 399, 10, 410, 378],⟨areaIndex (1,2,3),true,(29337/250000)⟩⟩, .regular ⟨.polynomial 7,[439, 32, 10, 411, 379],⟨areaIndex (1,2,4),true,(60169/500000)⟩⟩,
   .regular ⟨.polynomial 82,[7, 387, 52, 60, 21],⟨areaIndex (2,5,8),true,(46829/250000)⟩⟩, .regular ⟨.polynomial 83,[415, 4, 409, 53, 26],⟨areaIndex (2,4,7),true,(26719/200000)⟩⟩,
   .regular ⟨.polynomial 84,[0, 389, 397, 5, 24],⟨areaIndex (4,7,8),true,(142297/1000000)⟩⟩, .regular ⟨.polynomial 71,[429, 2, 422, 9, 31],⟨areaIndex (3,5,8),true,(74509/500000)⟩⟩,
   .regular ⟨.polynomial 72,[10, 391, 399, 0, 24],⟨areaIndex (3,7,8),true,(156471/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 48, 413, 17, 419, 434, 390],⟨areaIndex (2,4,7),true,(136893/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[58, 432, 393, 18, 401, 434, 29],⟨areaIndex (2,5,8),true,(193173/1000000)⟩⟩, .regular ⟨.polynomial 14,[25, 61, 394, 21, 53, 431, 20],⟨areaIndex (1,5,8),true,(203937/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[411, 427, 401, 56, 13, 434, 340],⟨areaIndex (0,4,8),true,(109777/1000000)⟩⟩, .regular ⟨.polynomial 24,[396, 9, 404, 17, 2, 417, 36],⟨areaIndex (2,5,7),true,(12649/62500)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(12649/62500)⟩, ⟨areaIndex (0,4,8),true,(109777/1000000)⟩, ⟨areaIndex (1,5,8),true,(203937/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(193173/1000000)⟩, ⟨areaIndex (2,4,7),true,(136893/1000000)⟩, ⟨areaIndex (3,7,8),true,(156471/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(74509/500000)⟩, ⟨areaIndex (4,7,8),true,(142297/1000000)⟩, ⟨areaIndex (2,4,7),true,(26719/200000)⟩,
   ⟨areaIndex (2,5,8),true,(46829/250000)⟩, ⟨areaIndex (1,2,4),true,(60169/500000)⟩, ⟨areaIndex (1,2,3),true,(29337/250000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 73,[43, 29, 51, 424, 20, 418, 391],⟨areaIndex (1,7,9),true,(6823/50000)⟩⟩, .regular ⟨.polynomial 25,[422, 1, 40, 43, 419, 18, 385],⟨areaIndex (1,3,7),true,(127297/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[24, 399, 18, 29, 438, 2, 33],⟨areaIndex (0,2,8),true,(249939/1000000)⟩⟩, .regular ⟨.polynomial 79,[25, 400, 441, 408, 445, 8, 345],⟨areaIndex (0,7,8),true,(103049/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[15, 401, 23, 409, 46, 9, 346],⟨areaIndex (1,7,8),true,(21713/200000)⟩⟩, .regular ⟨.polynomial 68,[2, 441, 21],⟨areaIndex (0,2,3),true,(19233/25000)⟩⟩,
   .regular ⟨.polynomial 68,[398, 3, 442],⟨areaIndex (2,3,8),false,(556343/1000000)⟩⟩, .regular ⟨.polynomial 86,[398, 4, 8],⟨areaIndex (2,4,8),false,(260461/500000)⟩⟩,
   .regular ⟨.polynomial 32,[444, 4, 13],⟨areaIndex (0,3,7),true,(8813/25000)⟩⟩, .regular ⟨.polynomial 34,[10, 5, 16],⟨areaIndex (0,4,7),true,(355123/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[8, 38, 55],⟨areaIndex (1,3,5),true,(751873/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 6, 16],⟨areaIndex (1,3,8),true,(392333/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(392333/1000000)⟩, ⟨areaIndex (1,3,5),true,(751873/1000000)⟩, ⟨areaIndex (0,4,7),true,(355123/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(8813/25000)⟩, ⟨areaIndex (2,4,8),false,(260461/500000)⟩, ⟨areaIndex (2,3,8),false,(556343/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(19233/25000)⟩, ⟨areaIndex (1,7,8),true,(21713/200000)⟩, ⟨areaIndex (0,7,8),true,(103049/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(249939/1000000)⟩, ⟨areaIndex (1,3,7),true,(127297/1000000)⟩, ⟨areaIndex (1,7,9),true,(6823/50000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 80,[430, 40, 25],⟨areaIndex (1,4,5),true,(721149/1000000)⟩⟩, .regular ⟨.polynomial 37,[53, 418, 18],⟨areaIndex (2,3,8),true,(109051/250000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 419, 21],⟨areaIndex (2,4,8),true,(37219/100000)⟩⟩, .regular ⟨.polynomial 39,[21, 20, 412],⟨areaIndex (3,5,7),true,(398489/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[57, 23, 413],⟨areaIndex (4,5,7),true,(393243/1000000)⟩⟩, .support 60 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [31, 9] ⟨areaIndex (2,4,9),true,(21027/125000)⟩,
   .regular ⟨.polynomial 40,[29],⟨areaIndex (1,2,5),true,(29337/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[414, 7, 455, 45, 453, 6, 422],⟨areaIndex (4,5,8),true,(159347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[414, 438, 10, 49, 14, 31, 433],⟨areaIndex (2,3,7),true,(190563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[414, 20, 448, 50, 460, 442, 421],⟨areaIndex (3,4,7),true,(100567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[414, 8, 458, 19, 414],⟨areaIndex (0,2,8),false,(185039/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,4, true⟩,[415, 9, 459, 20, 417, 33, 444],⟨areaIndex (1,4,8),false,(463311/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(463311/1000000)⟩, ⟨areaIndex (0,2,8),false,(185039/500000)⟩, ⟨areaIndex (3,4,7),true,(100567/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(190563/1000000)⟩, ⟨areaIndex (4,5,8),true,(159347/1000000)⟩, ⟨areaIndex (1,2,5),true,(29337/250000)⟩,
   ⟨areaIndex (2,4,9),true,(21027/125000)⟩, ⟨areaIndex (4,5,7),true,(393243/1000000)⟩, ⟨areaIndex (3,5,7),true,(398489/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(37219/100000)⟩, ⟨areaIndex (2,3,8),true,(109051/250000)⟩, ⟨areaIndex (1,4,5),true,(721149/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[416, 10, 460, 21, 414, 409],⟨areaIndex (2,8,9),false,(512077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[412, 8, 53, 443, 412],⟨areaIndex (1,5,7),false,(78879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[2, 33, 21, 444, 448, 8, 40],⟨areaIndex (2,7,9),true,(40189/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[369, 11, 27, 6, 369],⟨areaIndex (2,5,7),false,(79487/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[370, 12, 28, 7, 370],⟨areaIndex (3,5,7),false,(514053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[371, 35, 32, 15, 371],⟨areaIndex (2,5,8),false,(160889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[23, 35, 435, 9, 480, 55, 56],⟨areaIndex (0,1,7),true,(247381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[24, 36, 436, 10, 25, 28],⟨areaIndex (0,2,7),true,(53553/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[25, 37, 437, 11, 13, 21, 34],⟨areaIndex (1,5,7),true,(63269/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[8, 429, 6, 438, 475, 462, 45],⟨areaIndex (0,5,7),true,(100257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 431, 39, 40, 59, 481, 3],⟨areaIndex (0,1,8),true,(62413/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[6, 432, 40, 41, 29, 477, 3],⟨areaIndex (0,2,8),true,(125247/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(125247/500000)⟩, ⟨areaIndex (0,1,8),true,(62413/250000)⟩, ⟨areaIndex (0,5,7),true,(100257/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(63269/250000)⟩, ⟨areaIndex (0,2,7),true,(53553/250000)⟩, ⟨areaIndex (0,1,7),true,(247381/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(160889/500000)⟩, ⟨areaIndex (3,5,7),false,(514053/1000000)⟩, ⟨areaIndex (2,5,7),false,(79487/250000)⟩,
   ⟨areaIndex (2,7,9),true,(40189/250000)⟩, ⟨areaIndex (1,5,7),false,(78879/200000)⟩, ⟨areaIndex (2,8,9),false,(512077/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[7, 433, 41, 42, 47, 17, 460],⟨areaIndex (1,2,8),true,(6551/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,7, false⟩,[8, 434, 42, 43, 8],⟨areaIndex (3,7,8),false,(54407/200000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 474, 26],⟨areaIndex (0,1,3),true,(146997/200000)⟩⟩, .regular ⟨.polynomial 46,[3, 475, 25],⟨areaIndex (0,2,3),true,(389849/500000)⟩⟩,
   .regular ⟨.polynomial 46,[432, 4, 476],⟨areaIndex (2,3,8),false,(138947/250000)⟩⟩, .regular ⟨.polynomial 3,[5, 42, 26],⟨areaIndex (0,2,4),true,(732461/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[460, 9, 25],⟨areaIndex (1,4,5),true,(739319/1000000)⟩⟩, .regular ⟨.polynomial 70,[22, 43, 27],⟨areaIndex (2,3,5),true,(197859/250000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 449, 49],⟨areaIndex (2,3,8),true,(220017/500000)⟩⟩, .regular ⟨.polynomial 76,[49, 45, 28],⟨areaIndex (2,4,5),true,(18313/25000)⟩⟩,
   .regular ⟨.polynomial 77,[26, 53, 443],⟨areaIndex (4,5,7),true,(98661/250000)⟩⟩, .regular ⟨.polynomial 6,[497, 458, 7, 469, 437],⟨areaIndex (1,2,3),true,(120689/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(120689/1000000)⟩, ⟨areaIndex (4,5,7),true,(98661/250000)⟩, ⟨areaIndex (2,4,5),true,(18313/25000)⟩,
   ⟨areaIndex (2,3,8),true,(220017/500000)⟩, ⟨areaIndex (2,3,5),true,(197859/250000)⟩, ⟨areaIndex (1,4,5),true,(739319/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(732461/1000000)⟩, ⟨areaIndex (2,3,8),false,(138947/250000)⟩, ⟨areaIndex (0,2,3),true,(389849/500000)⟩,
   ⟨areaIndex (0,1,3),true,(146997/200000)⟩, ⟨areaIndex (3,7,8),false,(54407/200000)⟩, ⟨areaIndex (1,2,8),true,(6551/62500)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 7,[498, 30, 6, 470, 438],⟨areaIndex (1,2,4),true,(62279/500000)⟩⟩, .regular ⟨.polynomial 87,[491, 452, 483, 5, 433],⟨areaIndex (0,3,5),true,(93401/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[6, 447, 50, 56, 21],⟨areaIndex (2,5,8),true,(201851/1000000)⟩⟩, .regular ⟨.polynomial 83,[475, 4, 469, 51, 25],⟨areaIndex (2,4,7),true,(140781/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[0, 449, 457, 5, 24],⟨areaIndex (4,7,8),true,(39153/250000)⟩⟩, .regular ⟨.polynomial 71,[489, 2, 482, 8, 30],⟨areaIndex (3,5,8),true,(20163/125000)⟩⟩,
   .regular ⟨.polynomial 72,[9, 451, 459, 0, 16],⟨areaIndex (2,5,8),true,(102789/500000)⟩⟩, .regular ⟨.polynomial 72,[10, 452, 460, 1, 25],⟨areaIndex (3,7,8),true,(86899/500000)⟩⟩,
   .regular ⟨.polynomial 55,[469, 485, 459, 20, 10, 492, 398],⟨areaIndex (0,4,8),true,(113033/1000000)⟩⟩, .regular ⟨.polynomial 24,[454, 8, 462, 14, 2, 475, 33],⟨areaIndex (2,5,7),true,(21467/100000)⟩⟩,
   .regular ⟨.polynomial 25,[479, 0, 36, 39, 476, 14, 442],⟨areaIndex (1,3,7),true,(132669/1000000)⟩⟩, .regular ⟨.polynomial 88,[20, 464, 0, 23, 50, 22, 18],⟨areaIndex (0,1,7),true,(12463/50000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(12463/50000)⟩, ⟨areaIndex (1,3,7),true,(132669/1000000)⟩, ⟨areaIndex (2,5,7),true,(21467/100000)⟩,
   ⟨areaIndex (0,4,8),true,(113033/1000000)⟩, ⟨areaIndex (3,7,8),true,(86899/500000)⟩, ⟨areaIndex (2,5,8),true,(102789/500000)⟩,
   ⟨areaIndex (3,5,8),true,(20163/125000)⟩, ⟨areaIndex (4,7,8),true,(39153/250000)⟩, ⟨areaIndex (2,4,7),true,(140781/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(201851/1000000)⟩, ⟨areaIndex (0,3,5),true,(93401/1000000)⟩, ⟨areaIndex (1,2,4),true,(62279/500000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 67,[20, 457, 15, 26, 496, 2, 31],⟨areaIndex (0,2,8),true,(265717/1000000)⟩⟩, .regular ⟨.polynomial 79,[21, 458, 11, 466, 503, 5, 403],⟨areaIndex (0,7,8),true,(6709/62500)⟩⟩,
   .regular ⟨.polynomial 68,[1, 498, 17],⟨areaIndex (0,2,3),true,(798751/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 1, 10],⟨areaIndex (0,4,7),true,(376989/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[19, 9, 10],⟨areaIndex (2,3,5),true,(201729/250000)⟩⟩, .regular ⟨.polynomial 89,[407, 10, 11],⟨areaIndex (2,3,8),false,(270059/500000)⟩⟩,
   .regular ⟨.polynomial 37,[45, 471, 10],⟨areaIndex (2,3,8),true,(457361/1000000)⟩⟩, .regular ⟨.polynomial 39,[13, 11, 464],⟨areaIndex (3,5,7),true,(214051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[462, 486, 4, 8, 5, 20, 481],⟨areaIndex (2,3,7),true,(3057/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[461, 2, 505, 8, 461],⟨areaIndex (0,2,8),false,(348921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[412, 2, 12, 1, 412],⟨areaIndex (2,5,7),false,(1133/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[413, 3, 13, 2, 413],⟨areaIndex (3,5,7),false,(248341/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(248341/500000)⟩, ⟨areaIndex (2,5,7),false,(1133/4000)⟩, ⟨areaIndex (0,2,8),false,(348921/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(3057/15625)⟩, ⟨areaIndex (3,5,7),true,(214051/500000)⟩, ⟨areaIndex (2,3,8),true,(457361/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(270059/500000)⟩, ⟨areaIndex (2,3,5),true,(201729/250000)⟩, ⟨areaIndex (0,4,7),true,(376989/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(798751/1000000)⟩, ⟨areaIndex (0,7,8),true,(6709/62500)⟩, ⟨areaIndex (0,2,8),true,(265717/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,8, false⟩,[6, 16, 477, 3, 2, 508],⟨areaIndex (0,7,8),false,(146439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 470, 17, 19, 8, 15],⟨areaIndex (2,5,8),true,(44161/200000)⟩⟩,
   .regular ⟨.polynomial 90,[416, 0, 20],⟨areaIndex (2,3,8),false,(524891/1000000)⟩⟩, .regular ⟨.polynomial 48,[6, 480, 19],⟨areaIndex (2,3,8),true,(231223/500000)⟩⟩,
   .regular ⟨.polynomial 48,[1, 7, 481],⟨areaIndex (3,7,8),false,(236243/1000000)⟩⟩, .regular ⟨.polynomial 91,[8, 474, 482, 9, 6],⟨areaIndex (3,7,8),true,(51199/250000)⟩⟩,
   .regular ⟨.polynomial 92,[514, 475, 507, 0, 5],⟨areaIndex (3,5,8),true,(189123/1000000)⟩⟩, .regular ⟨.polynomial 72,[3, 476, 484, 0, 2],⟨areaIndex (2,5,8),true,(128249/500000)⟩⟩,
   .regular ⟨.polynomial 89,[4, 0, 1],⟨areaIndex (2,3,5),true,(908067/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(908067/1000000)⟩, ⟨areaIndex (2,5,8),true,(128249/500000)⟩, ⟨areaIndex (3,5,8),true,(189123/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(51199/250000)⟩, ⟨areaIndex (3,7,8),false,(236243/1000000)⟩, ⟨areaIndex (2,3,8),true,(231223/500000)⟩,
   ⟨areaIndex (2,3,8),false,(524891/1000000)⟩, ⟨areaIndex (2,5,8),true,(44161/200000)⟩, ⟨areaIndex (0,7,8),false,(146439/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 423)
    (index := areaIndex (2,3,5)) (low := (908067/1000000))
    (high := (907/1000)) hb39
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmppppStage0
