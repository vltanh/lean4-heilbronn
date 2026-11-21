module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmpppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpppmmStage0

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
   Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (3,5,8) true, Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(409339730211/500000000000)⟩, ⟨areaIndex (3,5,9),false,(805042127/1000000000)⟩, ⟨areaIndex (2,4,5),false,(440319/500000)⟩,
   ⟨areaIndex (2,3,9),false,(86394327561/250000000000)⟩, ⟨areaIndex (2,3,5),false,(474124517/500000000)⟩, ⟨areaIndex (1,8,9),false,(26673073461/40000000000)⟩,
   ⟨areaIndex (1,4,5),false,(440319/500000)⟩, ⟨areaIndex (1,3,9),false,(13193533323/20000000000)⟩, ⟨areaIndex (1,3,5),false,(39429631/40000000)⟩,
   ⟨areaIndex (1,3,4),false,(614576531853/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(389569/500000)⟩, ⟨areaIndex (0,2,9),false,(336238321943/500000000000)⟩,
   ⟨areaIndex (0,2,4),false,(440319/500000)⟩, ⟨areaIndex (0,2,3),false,(89928145627/100000000000)⟩, ⟨areaIndex (0,1,9),false,(31821320149/40000000000)⟩,
   ⟨areaIndex (0,1,8),false,(24490293501/50000000000)⟩, ⟨areaIndex (0,1,4),false,(166958402727/200000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(59681/500000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(10071854373/100000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(311938043239/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (409339730211/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (805042127/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (474124517/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (13193533323/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (614576531853/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (24490293501/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59681/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (311938043239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 3 2 4 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 3 2 4 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 3 2 5 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 0 2 5 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 3 0 2 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 3 2 5 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 4 0 3 5 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 0 5 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 5 0 3 4 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 9 2 4 5 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 4 5 0 2 3 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 7 0 2 4 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 8 9 0 2 4 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,3,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,3,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (4,5,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,7) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (0,3,9) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,4,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,3,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,3,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,5,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,8,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (3,5,7) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (3,5,9) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (4,5,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨0,1,5,8,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 0 4 2 3 5 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 0 8 1 3 4 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 0 8 2 3 4 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 0 9 2 3 7 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 9 2 4 7 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 1 7 2 3 5 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 4 7 2 3 5 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 4 8 2 3 5 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 5 8 1 3 4 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 7 8 0 1 2 3

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 7 9 0 2 4 5

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,1,3,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,1,3,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,1,7,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,3,7,8)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,4,8,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (1,3,7,8)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (2,4,7,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .fan (0,2,9) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 0 3 2 5 7 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 0 9 1 3 4 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 1 7 0 2 3 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 3 8 0 2 4 5

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 4 8 0 2 3 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (2,4,5,7)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (2,4,5,8)

def clause77 : Clause := [(relation77.index facts true).getD []]

def terms78 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause78 : Clause := [(terms78.index facts).getD []]

theorem clause78_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause78).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms78 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms78,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation79 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 2 4 0 5 8 9

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (1,3,5,7)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (3,5,7,8)

def clause82 : Clause := [(relation82.index facts true).getD []]

def terms83 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause83 : Clause := [(terms83.index facts).getD []]

theorem clause83_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause83).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms83 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms83,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation84 : Relation := .fan (1,3,5) 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 1 3 0 5 7 9

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 7 8 1 2 3 5

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (1,2,4,7)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .affine (1,4,5,7)

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (2,3,5,7)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (2,3,5,9)

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .fan (2,3,5) 7

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 0 8 1 3 4 5

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 0 8 3 4 5 7

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 1 7 2 3 4 5

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 5 7 0 2 3 8

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .fan (0,2,3) 8

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .six 7 9 0 1 5 8

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .affine (0,1,4,7)

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .affine (0,2,3,8)

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .affine (1,4,7,9)

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .affine (1,5,7,9)

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .affine (2,5,7,9)

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .affine (3,5,8,9)

def clause113 : Clause := [(relation113.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113]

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
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   clause78_holds S hs,
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   clause83_holds S hs,
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[17, 57, 43],⟨areaIndex (0,1,7),false,(508479/1000000)⟩⟩, .regular ⟨.polynomial 1,[18, 65, 57],⟨areaIndex (1,3,8),false,(694479/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 35, 33],⟨areaIndex (4,5,7),false,(347319/500000)⟩⟩, .regular ⟨.polynomial 3,[70, 44, 69, 46, 12],⟨areaIndex (0,1,7),true,(76111/500000)⟩⟩,
   .regular ⟨.polynomial 4,[72, 39, 67, 49, 15],⟨areaIndex (1,2,3),true,(108837/1000000)⟩⟩, .regular ⟨.polynomial 5,[67, 40, 65, 43, 18],⟨areaIndex (2,4,9),true,(54401/500000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 49, 63, 1, 23],⟨areaIndex (2,3,7),true,(10779/100000)⟩⟩, .regular ⟨.polynomial 7,[74, 42, 62, 2, 20],⟨areaIndex (1,3,9),true,(105537/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[66, 50, 64, 52, 25],⟨areaIndex (3,5,8),true,(25693/250000)⟩⟩, .regular ⟨.polynomial 9,[46, 28, 39, 0, 10],⟨areaIndex (2,5,8),true,(115789/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[67, 51, 63, 53, 9],⟨areaIndex (3,4,7),true,(102057/1000000)⟩⟩, .regular ⟨.polynomial 11,[45, 67, 1, 70, 43, 69, 24],⟨areaIndex (4,5,8),true,(113591/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(113591/1000000)⟩, ⟨areaIndex (3,4,7),true,(102057/1000000)⟩, ⟨areaIndex (2,5,8),true,(115789/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(25693/250000)⟩, ⟨areaIndex (1,3,9),true,(105537/1000000)⟩, ⟨areaIndex (2,3,7),true,(10779/100000)⟩,
   ⟨areaIndex (2,4,9),true,(54401/500000)⟩, ⟨areaIndex (1,2,3),true,(108837/1000000)⟩, ⟨areaIndex (0,1,7),true,(76111/500000)⟩,
   ⟨areaIndex (4,5,7),false,(347319/500000)⟩, ⟨areaIndex (1,3,8),false,(694479/1000000)⟩, ⟨areaIndex (0,1,7),false,(508479/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 67, 39, 71, 6, 68, 25],⟨areaIndex (4,8,9),true,(64529/500000)⟩⟩, .regular ⟨.polynomial 13,[32, 76, 40, 71, 43, 69, 23],⟨areaIndex (2,5,8),true,(74721/500000)⟩⟩,
   .regular ⟨.polynomial 14,[75, 56, 0, 81, 65, 9, 22],⟨areaIndex (0,2,8),true,(141803/1000000)⟩⟩, .regular ⟨.polynomial 15,[44, 82, 64, 10, 0, 58, 13],⟨areaIndex (0,2,7),true,(126499/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[36, 11, 45, 60, 2, 59, 14],⟨areaIndex (2,5,7),true,(63761/500000)⟩⟩, .regular ⟨.polynomial 17,[75, 49, 68, 55, 73, 51, 29],⟨areaIndex (3,5,8),true,(115359/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[70, 12, 66, 52, 68, 51, 30],⟨areaIndex (5,7,9),true,(94601/1000000)⟩⟩, .regular ⟨.polynomial 19,[78, 5, 44, 80, 75, 53, 23],⟨areaIndex (0,4,8),true,(46529/500000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 55, 6, 44, 52, 43, 22],⟨areaIndex (3,8,9),true,(116169/1000000)⟩⟩, .regular ⟨.polynomial 21,[57, 75, 77, 55, 6, 47, 34],⟨areaIndex (4,5,8),true,(14411/125000)⟩⟩,
   .regular ⟨.polynomial 22,[84, 42, 54, 74, 2, 5, 19],⟨areaIndex (0,2,8),true,(147351/1000000)⟩⟩, .regular ⟨.polynomial 23,[85, 42, 77, 50, 84, 10, 25],⟨areaIndex (0,8,9),true,(116383/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(116383/1000000)⟩, ⟨areaIndex (0,2,8),true,(147351/1000000)⟩, ⟨areaIndex (4,5,8),true,(14411/125000)⟩,
   ⟨areaIndex (3,8,9),true,(116169/1000000)⟩, ⟨areaIndex (0,4,8),true,(46529/500000)⟩, ⟨areaIndex (5,7,9),true,(94601/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(115359/1000000)⟩, ⟨areaIndex (2,5,7),true,(63761/500000)⟩, ⟨areaIndex (0,2,7),true,(126499/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(141803/1000000)⟩, ⟨areaIndex (2,5,8),true,(74721/500000)⟩, ⟨areaIndex (4,8,9),true,(64529/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[8, 72, 52],⟨areaIndex (0,2,9),true,(312499/1000000)⟩⟩, .regular ⟨.polynomial 25,[81, 1, 4],⟨areaIndex (0,3,9),true,(20347/62500)⟩⟩,
   .regular ⟨.polynomial 26,[69, 67, 15],⟨areaIndex (1,3,4),true,(288057/1000000)⟩⟩, .regular ⟨.polynomial 27,[20, 56, 49],⟨areaIndex (2,3,8),true,(29379/100000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 49, 48],⟨areaIndex (4,5,7),true,(37661/125000)⟩⟩, .support 29 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [76, 38] ⟨areaIndex (1,2,3),true,(27847/250000)⟩,
   .regular ⟨.polynomial 30,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 30,[68],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 31,[66],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[50, 76, 90, 29, 96, 3],⟨areaIndex (2,3,7),true,(108599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[51, 77, 91, 30, 9, 79, 69],⟨areaIndex (2,7,9),true,(14523/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[48, 7, 91, 12, 89, 69, 61],⟨areaIndex (4,5,8),true,(9697/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(9697/62500)⟩, ⟨areaIndex (2,7,9),true,(14523/125000)⟩, ⟨areaIndex (2,3,7),true,(108599/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,3),true,(27847/250000)⟩, ⟨areaIndex (4,5,7),true,(37661/125000)⟩, ⟨areaIndex (2,3,8),true,(29379/100000)⟩,
   ⟨areaIndex (1,3,4),true,(288057/1000000)⟩, ⟨areaIndex (0,3,9),true,(20347/62500)⟩, ⟨areaIndex (0,2,9),true,(312499/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[48, 68, 16, 13, 10, 71, 60],⟨areaIndex (3,8,9),true,(41669/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[48, 2, 85, 21, 88, 23, 56],⟨areaIndex (5,7,8),true,(20161/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[48, 1, 14, 94, 55, 30],⟨areaIndex (1,3,8),false,(126253/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[0, 61, 79, 82, 84, 74, 66],⟨areaIndex (2,7,9),true,(60201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[45, 58, 79, 80, 13, 65, 64],⟨areaIndex (3,4,7),true,(120203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 23, 27, 13, 109, 108, 106],⟨areaIndex (0,1,8),true,(192023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[11, 24, 28, 14, 11],⟨areaIndex (2,3,8),false,(642199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[0, 65, 72, 9, 111, 110, 1],⟨areaIndex (0,1,7),true,(196779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[46, 15, 27, 77, 13, 70],⟨areaIndex (3,5,7),false,(66641/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[47, 9, 31, 77, 47],⟨areaIndex (2,4,8),false,(144011/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[48, 10, 32, 78, 13, 14],⟨areaIndex (3,4,8),false,(254073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[1, 68, 76, 80, 81, 33],⟨areaIndex (2,5,7),true,(13617/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(13617/100000)⟩, ⟨areaIndex (3,4,8),false,(254073/1000000)⟩, ⟨areaIndex (2,4,8),false,(144011/250000)⟩,
   ⟨areaIndex (3,5,7),false,(66641/100000)⟩, ⟨areaIndex (0,1,7),true,(196779/1000000)⟩, ⟨areaIndex (2,3,8),false,(642199/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(192023/1000000)⟩, ⟨areaIndex (3,4,7),true,(120203/1000000)⟩, ⟨areaIndex (2,7,9),true,(60201/500000)⟩,
   ⟨areaIndex (1,3,8),false,(126253/200000)⟩, ⟨areaIndex (5,7,8),true,(20161/200000)⟩, ⟨areaIndex (3,8,9),true,(41669/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[2, 69, 77, 81, 15, 1],⟨areaIndex (3,4,7),false,(49643/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 11, 71, 31, 116, 114, 5],⟨areaIndex (0,1,8),true,(323/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[51, 69, 13, 32, 107, 102, 98],⟨areaIndex (0,7,8),true,(114487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[51, 70, 38, 15, 113, 112, 26],⟨areaIndex (0,2,8),true,(20287/100000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 92],⟨areaIndex (0,1,3),true,(714337/1000000)⟩⟩, .regular ⟨.polynomial 33,[2, 82],⟨areaIndex (0,2,3),true,(714337/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 83],⟨areaIndex (0,2,4),true,(714337/1000000)⟩⟩, .regular ⟨.polynomial 35,[95, 17],⟨areaIndex (1,3,5),true,(140131/200000)⟩⟩,
   .regular ⟨.polynomial 36,[85, 18],⟨areaIndex (2,3,5),true,(140131/200000)⟩⟩, .regular ⟨.polynomial 37,[86, 19],⟨areaIndex (2,4,5),true,(140131/200000)⟩⟩,
   .regular ⟨.polynomial 1,[75, 8, 114],⟨areaIndex (1,3,8),false,(146401/250000)⟩⟩, .regular ⟨.polynomial 38,[15, 107, 98],⟨areaIndex (0,1,9),true,(382779/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(382779/1000000)⟩, ⟨areaIndex (1,3,8),false,(146401/250000)⟩, ⟨areaIndex (2,4,5),true,(140131/200000)⟩,
   ⟨areaIndex (2,3,5),true,(140131/200000)⟩, ⟨areaIndex (1,3,5),true,(140131/200000)⟩, ⟨areaIndex (0,2,4),true,(714337/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(714337/1000000)⟩, ⟨areaIndex (0,1,3),true,(714337/1000000)⟩, ⟨areaIndex (0,2,8),true,(20287/100000)⟩,
   ⟨areaIndex (0,7,8),true,(114487/1000000)⟩, ⟨areaIndex (0,1,8),true,(323/1600)⟩, ⟨areaIndex (3,4,7),false,(49643/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[116, 9, 82],⟨areaIndex (0,3,7),true,(300487/1000000)⟩⟩, .regular ⟨.polynomial 40,[117, 37, 24],⟨areaIndex (0,3,9),true,(376059/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[42, 11, 83],⟨areaIndex (0,4,7),true,(60109/200000)⟩⟩, .regular ⟨.polynomial 42,[106, 104, 22],⟨areaIndex (1,3,4),true,(306203/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[30, 93, 86],⟨areaIndex (2,3,8),true,(294599/1000000)⟩⟩, .regular ⟨.polynomial 44,[17, 25, 46],⟨areaIndex (2,5,9),true,(351173/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[95, 26, 84],⟨areaIndex (2,8,9),true,(153201/500000)⟩⟩, .regular ⟨.polynomial 46,[49, 89, 29],⟨areaIndex (3,5,7),true,(77291/250000)⟩⟩,
   .regular ⟨.polynomial 47,[50, 31, 87],⟨areaIndex (3,5,9),true,(75007/200000)⟩⟩, .regular ⟨.polynomial 48,[33, 90, 31],⟨areaIndex (4,5,7),true,(348957/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[135, 46, 10, 121, 85],⟨areaIndex (0,5,9),true,(11847/125000)⟩⟩, .regular ⟨.polynomial 50,[16, 127, 19, 130, 84],⟨areaIndex (0,4,8),true,(19319/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(19319/200000)⟩, ⟨areaIndex (0,5,9),true,(11847/125000)⟩, ⟨areaIndex (4,5,7),true,(348957/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(75007/200000)⟩, ⟨areaIndex (3,5,7),true,(77291/250000)⟩, ⟨areaIndex (2,8,9),true,(153201/500000)⟩,
   ⟨areaIndex (2,5,9),true,(351173/1000000)⟩, ⟨areaIndex (2,3,8),true,(294599/1000000)⟩, ⟨areaIndex (1,3,4),true,(306203/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(60109/200000)⟩, ⟨areaIndex (0,3,9),true,(376059/1000000)⟩, ⟨areaIndex (0,3,7),true,(300487/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 4,[140, 107, 18, 117, 83],⟨areaIndex (1,2,3),true,(2233/20000)⟩⟩, .regular ⟨.polynomial 6,[19, 116, 12, 0, 90],⟨areaIndex (2,3,7),true,(22711/200000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 115, 11, 117, 25],⟨areaIndex (0,1,7),true,(225191/1000000)⟩⟩, .regular ⟨.polynomial 51,[118, 5, 116, 7, 26],⟨areaIndex (1,5,7),true,(246581/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[95, 22, 9, 134, 10, 132, 86],⟨areaIndex (2,5,8),true,(32751/200000)⟩⟩, .regular ⟨.polynomial 52,[8, 22, 11, 136, 112, 131, 46],⟨areaIndex (0,4,9),true,(171951/500000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 27, 119, 134, 121, 6, 29],⟨areaIndex (0,1,8),true,(212269/1000000)⟩⟩, .regular ⟨.polynomial 54,[117, 130, 105, 27, 21, 135, 48],⟨areaIndex (0,4,8),true,(52441/500000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 56, 109, 18, 15, 128, 91],⟨areaIndex (3,7,8),true,(112401/1000000)⟩⟩, .regular ⟨.polynomial 56,[114, 57, 110, 3, 113, 129, 92],⟨areaIndex (4,7,8),true,(102239/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[111, 29, 31, 9, 30, 125, 23],⟨areaIndex (0,2,7),true,(167489/1000000)⟩⟩, .regular ⟨.polynomial 16,[45, 10, 112, 27, 6, 126, 24],⟨areaIndex (2,5,7),true,(9781/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(9781/62500)⟩, ⟨areaIndex (0,2,7),true,(167489/1000000)⟩, ⟨areaIndex (4,7,8),true,(102239/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(112401/1000000)⟩, ⟨areaIndex (0,4,8),true,(52441/500000)⟩, ⟨areaIndex (0,1,8),true,(212269/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(171951/500000)⟩, ⟨areaIndex (2,5,8),true,(32751/200000)⟩, ⟨areaIndex (1,5,7),true,(246581/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(225191/1000000)⟩, ⟨areaIndex (2,3,7),true,(22711/200000)⟩, ⟨areaIndex (1,2,3),true,(2233/20000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 57,[15, 130, 18, 127, 119, 8, 53],⟨areaIndex (1,7,9),true,(19949/200000)⟩⟩, .regular ⟨.polynomial 17,[143, 117, 136, 123, 141, 27, 97],⟨areaIndex (3,5,8),true,(116061/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 119, 20, 45, 121, 16, 55],⟨areaIndex (4,7,9),true,(4831/40000)⟩⟩, .regular ⟨.polynomial 59,[18, 119, 21, 112, 122, 51, 56],⟨areaIndex (4,8,9),true,(2091/12500)⟩⟩,
   .regular ⟨.polynomial 60,[24, 50, 129, 2, 131, 52, 39],⟨areaIndex (1,5,8),true,(225971/1000000)⟩⟩, .regular ⟨.polynomial 61,[157, 8, 16, 38, 36, 118, 102],⟨areaIndex (1,7,8),true,(99711/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[32, 138, 144, 50, 151, 3, 102],⟨areaIndex (5,7,9),true,(49731/500000)⟩⟩, .regular ⟨.polynomial 23,[36, 110, 145, 24, 152, 3, 93],⟨areaIndex (0,8,9),true,(125461/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[109, 17, 135],⟨areaIndex (0,3,7),false,(35143/62500)⟩⟩, .regular ⟨.polynomial 64,[110, 14, 149],⟨areaIndex (1,3,8),false,(57521/100000)⟩⟩,
   .regular ⟨.polynomial 65,[19, 142, 9],⟨areaIndex (0,1,9),true,(26121/62500)⟩⟩, .regular ⟨.polynomial 24,[12, 143, 55],⟨areaIndex (0,2,9),true,(380891/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(380891/1000000)⟩, ⟨areaIndex (0,1,9),true,(26121/62500)⟩, ⟨areaIndex (1,3,8),false,(57521/100000)⟩,
   ⟨areaIndex (0,3,7),false,(35143/62500)⟩, ⟨areaIndex (0,8,9),true,(125461/1000000)⟩, ⟨areaIndex (5,7,9),true,(49731/500000)⟩,
   ⟨areaIndex (1,7,8),true,(99711/1000000)⟩, ⟨areaIndex (1,5,8),true,(225971/1000000)⟩, ⟨areaIndex (4,8,9),true,(2091/12500)⟩,
   ⟨areaIndex (4,7,9),true,(4831/40000)⟩, ⟨areaIndex (3,5,8),true,(116061/1000000)⟩, ⟨areaIndex (1,7,9),true,(19949/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 66,[152, 45, 15],⟨areaIndex (0,3,7),true,(19993/62500)⟩⟩, .regular ⟨.polynomial 25,[153, 5, 60],⟨areaIndex (0,3,9),true,(385137/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[18, 6, 10],⟨areaIndex (0,4,9),true,(397623/1000000)⟩⟩, .regular ⟨.polynomial 68,[142, 9, 18],⟨areaIndex (1,3,8),true,(38139/125000)⟩⟩,
   .regular ⟨.polynomial 27,[26, 129, 19],⟨areaIndex (2,3,8),true,(79739/250000)⟩⟩, .regular ⟨.polynomial 69,[134, 130, 19],⟨areaIndex (2,4,8),true,(288239/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[66, 20, 64],⟨areaIndex (4,5,7),true,(89549/250000)⟩⟩, .regular ⟨.polynomial 30,[46],⟨areaIndex (3,4,5),false,(59869/200000)⟩⟩,
   .regular ⟨.polynomial 31,[46],⟨areaIndex (2,3,4),false,(59869/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[122, 148, 8, 30, 51, 32],⟨areaIndex (2,3,7),true,(23203/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[123, 6, 162, 27, 123],⟨areaIndex (0,1,8),false,(482367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[121, 22, 155, 32, 158, 18, 126],⟨areaIndex (5,7,8),true,(1696/15625)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(1696/15625)⟩, ⟨areaIndex (0,1,8),false,(482367/1000000)⟩, ⟨areaIndex (2,3,7),true,(23203/200000)⟩,
   ⟨areaIndex (2,3,4),false,(59869/200000)⟩, ⟨areaIndex (3,4,5),false,(59869/200000)⟩, ⟨areaIndex (4,5,7),true,(89549/250000)⟩,
   ⟨areaIndex (2,4,8),true,(288239/1000000)⟩, ⟨areaIndex (2,3,8),true,(79739/250000)⟩, ⟨areaIndex (1,3,8),true,(38139/125000)⟩,
   ⟨areaIndex (0,4,9),true,(397623/1000000)⟩, ⟨areaIndex (0,3,9),true,(385137/1000000)⟩, ⟨areaIndex (0,3,7),true,(19993/62500)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[121, 7, 164, 56, 119, 111],⟨areaIndex (2,8,9),false,(529187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[122, 8, 165, 57, 163, 51, 135],⟨areaIndex (4,5,8),true,(155841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[122, 8, 30, 58, 12, 145, 134],⟨areaIndex (3,8,9),true,(94309/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[17, 30, 21, 154, 156, 146, 44],⟨areaIndex (2,7,9),true,(63751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[117, 130, 27, 22, 48, 137, 136],⟨areaIndex (3,4,7),true,(61367/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[115, 10, 29, 146, 82, 139],⟨areaIndex (3,5,7),false,(633509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[116, 4, 37, 12, 116],⟨areaIndex (2,4,8),false,(280521/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[117, 5, 38, 13, 10, 11],⟨areaIndex (3,4,8),false,(121841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[1, 34, 145, 149, 11, 0],⟨areaIndex (3,4,7),false,(120249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[8, 135, 5, 146, 178, 168, 46],⟨areaIndex (0,5,7),true,(1458/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 10, 37, 32, 65, 183, 43],⟨areaIndex (0,1,8),true,(55919/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[120, 138, 8, 33, 22, 1, 167],⟨areaIndex (0,7,8),true,(119283/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(119283/1000000)⟩, ⟨areaIndex (0,1,8),true,(55919/250000)⟩, ⟨areaIndex (0,5,7),true,(1458/15625)⟩,
   ⟨areaIndex (3,4,7),false,(120249/500000)⟩, ⟨areaIndex (3,4,8),false,(121841/500000)⟩, ⟨areaIndex (2,4,8),false,(280521/500000)⟩,
   ⟨areaIndex (3,5,7),false,(633509/1000000)⟩, ⟨areaIndex (3,4,7),true,(61367/500000)⟩, ⟨areaIndex (2,7,9),true,(63751/500000)⟩,
   ⟨areaIndex (3,8,9),true,(94309/500000)⟩, ⟨areaIndex (4,5,8),true,(155841/1000000)⟩, ⟨areaIndex (2,8,9),false,(529187/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[120, 139, 32, 10, 65, 181, 24],⟨areaIndex (0,2,8),true,(13649/62500)⟩⟩, .regular ⟨.polynomial 32,[1, 31],⟨areaIndex (0,1,3),true,(181461/250000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 151],⟨areaIndex (0,2,3),true,(719133/1000000)⟩⟩, .regular ⟨.polynomial 34,[3, 152],⟨areaIndex (0,2,4),true,(719133/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[34, 16],⟨areaIndex (1,3,5),true,(143021/200000)⟩⟩, .regular ⟨.polynomial 36,[154, 17],⟨areaIndex (2,3,5),true,(354197/500000)⟩⟩,
   .regular ⟨.polynomial 37,[155, 18],⟨areaIndex (2,4,5),true,(354197/500000)⟩⟩, .regular ⟨.polynomial 1,[144, 8, 183],⟨areaIndex (1,3,8),false,(563803/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[45, 176, 16],⟨areaIndex (0,2,9),true,(387991/1000000)⟩⟩, .regular ⟨.polynomial 39,[185, 9, 48],⟨areaIndex (0,3,7),true,(81171/250000)⟩⟩,
   .regular ⟨.polynomial 40,[186, 38, 19],⟨areaIndex (0,3,9),true,(407079/1000000)⟩⟩, .regular ⟨.polynomial 41,[51, 11, 49],⟨areaIndex (0,4,7),true,(81601/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(81601/250000)⟩, ⟨areaIndex (0,3,9),true,(407079/1000000)⟩, ⟨areaIndex (0,3,7),true,(81171/250000)⟩,
   ⟨areaIndex (0,2,9),true,(387991/1000000)⟩, ⟨areaIndex (1,3,8),false,(563803/1000000)⟩, ⟨areaIndex (2,4,5),true,(354197/500000)⟩,
   ⟨areaIndex (2,3,5),true,(354197/500000)⟩, ⟨areaIndex (1,3,5),true,(143021/200000)⟩, ⟨areaIndex (0,2,4),true,(719133/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(719133/1000000)⟩, ⟨areaIndex (0,1,3),true,(181461/250000)⟩, ⟨areaIndex (0,2,8),true,(13649/62500)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[175, 173, 19],⟨areaIndex (1,3,4),true,(154367/500000)⟩⟩, .regular ⟨.polynomial 43,[27, 162, 52],⟨areaIndex (2,3,8),true,(40177/125000)⟩⟩,
   .regular ⟨.polynomial 44,[50, 22, 43],⟨areaIndex (2,5,9),true,(19173/50000)⟩⟩, .regular ⟨.polynomial 45,[164, 23, 153],⟨areaIndex (2,8,9),true,(156751/500000)⟩⟩,
   .regular ⟨.polynomial 47,[50, 25, 155],⟨areaIndex (3,5,9),true,(397679/1000000)⟩⟩, .regular ⟨.polynomial 48,[27, 55, 29],⟨areaIndex (4,5,7),true,(11457/31250)⟩⟩,
   .regular ⟨.polynomial 49,[203, 46, 43, 189, 31],⟨areaIndex (0,5,9),true,(52383/500000)⟩⟩, .regular ⟨.polynomial 4,[207, 174, 16, 184, 150],⟨areaIndex (1,2,3),true,(112313/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[17, 183, 10, 0, 157],⟨areaIndex (2,3,7),true,(58687/500000)⟩⟩, .regular ⟨.polynomial 10,[11, 182, 9, 184, 24],⟨areaIndex (0,1,7),true,(125887/500000)⟩⟩,
   .regular ⟨.polynomial 71,[58, 198, 34, 19, 171, 200, 49],⟨areaIndex (2,5,8),true,(90043/500000)⟩⟩, .regular ⟨.polynomial 53,[10, 23, 184, 199, 186, 63, 26],⟨areaIndex (0,1,8),true,(229647/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(229647/1000000)⟩, ⟨areaIndex (2,5,8),true,(90043/500000)⟩, ⟨areaIndex (0,1,7),true,(125887/500000)⟩,
   ⟨areaIndex (2,3,7),true,(58687/500000)⟩, ⟨areaIndex (1,2,3),true,(112313/1000000)⟩, ⟨areaIndex (0,5,9),true,(52383/500000)⟩,
   ⟨areaIndex (4,5,7),true,(11457/31250)⟩, ⟨areaIndex (3,5,9),true,(397679/1000000)⟩, ⟨areaIndex (2,8,9),true,(156751/500000)⟩,
   ⟨areaIndex (2,5,9),true,(19173/50000)⟩, ⟨areaIndex (2,3,8),true,(40177/125000)⟩, ⟨areaIndex (1,3,4),true,(154367/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 54,[182, 195, 170, 23, 17, 200, 113],⟨areaIndex (0,4,8),true,(53633/500000)⟩⟩, .regular ⟨.polynomial 72,[12, 193, 186, 14, 188, 46, 159],⟨areaIndex (3,4,7),true,(130163/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 54, 175, 15, 12, 194, 157],⟨areaIndex (3,7,8),true,(30661/250000)⟩⟩, .regular ⟨.polynomial 56,[180, 55, 176, 48, 45, 195, 158],⟨areaIndex (4,7,8),true,(112201/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[177, 26, 28, 8, 27, 191, 20],⟨areaIndex (0,2,7),true,(179513/1000000)⟩⟩, .regular ⟨.polynomial 16,[41, 9, 178, 24, 6, 192, 21],⟨areaIndex (2,5,7),true,(33857/200000)⟩⟩,
   .regular ⟨.polynomial 73,[185, 8, 19, 196, 21, 193, 163],⟨areaIndex (1,7,9),true,(5413/50000)⟩⟩, .regular ⟨.polynomial 74,[24, 207, 205, 17, 212, 176, 163],⟨areaIndex (3,5,8),true,(59287/500000)⟩⟩,
   .regular ⟨.polynomial 58,[15, 185, 17, 6, 187, 14, 121],⟨areaIndex (4,7,9),true,(66699/500000)⟩⟩, .regular ⟨.polynomial 75,[188, 8, 22, 51, 24, 178, 166],⟨areaIndex (4,8,9),true,(36339/200000)⟩⟩,
   .regular ⟨.polynomial 60,[21, 46, 195, 2, 197, 44, 37],⟨areaIndex (1,5,8),true,(15341/62500)⟩⟩, .regular ⟨.polynomial 61,[223, 8, 15, 35, 33, 184, 168],⟨areaIndex (1,7,8),true,(25661/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(25661/250000)⟩, ⟨areaIndex (1,5,8),true,(15341/62500)⟩, ⟨areaIndex (4,8,9),true,(36339/200000)⟩,
   ⟨areaIndex (4,7,9),true,(66699/500000)⟩, ⟨areaIndex (3,5,8),true,(59287/500000)⟩, ⟨areaIndex (1,7,9),true,(5413/50000)⟩,
   ⟨areaIndex (2,5,7),true,(33857/200000)⟩, ⟨areaIndex (0,2,7),true,(179513/1000000)⟩, ⟨areaIndex (4,7,8),true,(112201/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(30661/250000)⟩, ⟨areaIndex (3,4,7),true,(130163/1000000)⟩, ⟨areaIndex (0,4,8),true,(53633/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 62,[29, 204, 210, 44, 217, 3, 168],⟨areaIndex (5,7,9),true,(51181/500000)⟩⟩, .regular ⟨.polynomial 23,[33, 176, 211, 21, 218, 3, 159],⟨areaIndex (0,8,9),true,(128239/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[175, 16, 201],⟨areaIndex (0,3,7),false,(107141/200000)⟩⟩, .regular ⟨.polynomial 64,[176, 15, 215],⟨areaIndex (1,3,8),false,(69729/125000)⟩⟩,
   .regular ⟨.polynomial 65,[18, 208, 9],⟨areaIndex (0,1,9),true,(226517/500000)⟩⟩, .regular ⟨.polynomial 66,[217, 41, 14],⟨areaIndex (0,3,7),true,(334927/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[218, 4, 51],⟨areaIndex (0,3,9),true,(409857/1000000)⟩⟩, .regular ⟨.polynomial 67,[18, 5, 9],⟨areaIndex (0,4,9),true,(1043/2500)⟩⟩,
   .regular ⟨.polynomial 26,[207, 205, 18],⟨areaIndex (1,3,4),true,(316163/1000000)⟩⟩, .regular ⟨.polynomial 68,[208, 9, 18],⟨areaIndex (1,3,8),true,(19893/62500)⟩⟩,
   .regular ⟨.polynomial 27,[25, 195, 19],⟨areaIndex (2,3,8),true,(166509/500000)⟩⟩, .regular ⟨.polynomial 76,[169, 200, 17],⟨areaIndex (4,5,7),false,(618353/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(618353/1000000)⟩, ⟨areaIndex (2,3,8),true,(166509/500000)⟩, ⟨areaIndex (1,3,8),true,(19893/62500)⟩,
   ⟨areaIndex (1,3,4),true,(316163/1000000)⟩, ⟨areaIndex (0,4,9),true,(1043/2500)⟩, ⟨areaIndex (0,3,9),true,(409857/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(334927/1000000)⟩, ⟨areaIndex (0,1,9),true,(226517/500000)⟩, ⟨areaIndex (1,3,8),false,(69729/125000)⟩,
   ⟨areaIndex (0,3,7),false,(107141/200000)⟩, ⟨areaIndex (0,8,9),true,(128239/1000000)⟩, ⟨areaIndex (5,7,9),true,(51181/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 77,[170, 25, 58],⟨areaIndex (2,4,8),false,(544711/1000000)⟩⟩, .regular ⟨.polynomial 69,[202, 198, 21],⟨areaIndex (2,4,8),true,(298201/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[60, 22, 62],⟨areaIndex (4,5,7),true,(188293/500000)⟩⟩, .support 78 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [35, 2] ⟨areaIndex (2,4,9),true,(146573/1000000)⟩,
   .regular ⟨.polynomial 30,[46],⟨areaIndex (3,4,5),false,(145803/500000)⟩⟩, .regular ⟨.polynomial 31,[46],⟨areaIndex (2,3,4),false,(145803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[191, 217, 12, 32, 191],⟨areaIndex (0,1,7),false,(56569/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[192, 218, 13, 33, 52, 35],⟨areaIndex (2,3,7),true,(118681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[193, 219, 14, 34, 235, 11],⟨areaIndex (3,4,7),true,(16363/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[194, 11, 233, 33, 194],⟨areaIndex (0,1,8),false,(469191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[192, 27, 226, 36, 229, 23, 197],⟨areaIndex (5,7,8),true,(55411/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[192, 12, 235, 58, 190, 182],⟨areaIndex (2,8,9),false,(523547/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(523547/1000000)⟩, ⟨areaIndex (5,7,8),true,(55411/500000)⟩, ⟨areaIndex (0,1,8),false,(469191/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(16363/125000)⟩, ⟨areaIndex (2,3,7),true,(118681/1000000)⟩, ⟨areaIndex (0,1,7),false,(56569/125000)⟩,
   ⟨areaIndex (2,3,4),false,(145803/500000)⟩, ⟨areaIndex (3,4,5),false,(145803/500000)⟩, ⟨areaIndex (2,4,9),true,(146573/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(188293/500000)⟩, ⟨areaIndex (2,4,8),true,(298201/1000000)⟩, ⟨areaIndex (2,4,8),false,(544711/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[193, 13, 236, 59, 234, 53, 206],⟨areaIndex (4,5,8),true,(156641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[193, 11, 36, 60, 18, 216, 205],⟨areaIndex (3,8,9),true,(200293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[22, 35, 26, 225, 227, 217, 46],⟨areaIndex (2,7,9),true,(129761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[185, 12, 33, 216, 152, 209],⟨areaIndex (3,5,7),false,(618987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[186, 3, 41, 14, 186],⟨areaIndex (2,4,8),false,(543911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[187, 4, 42, 15, 11, 12],⟨areaIndex (3,4,8),false,(9279/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[1, 38, 215, 219, 12, 0],⟨areaIndex (3,4,7),false,(231551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[7, 205, 4, 216, 248, 238, 48],⟨areaIndex (0,5,7),true,(9509/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 9, 41, 36, 66, 253, 46],⟨areaIndex (0,1,8),true,(236717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[190, 208, 7, 37, 27, 1, 237],⟨areaIndex (0,7,8),true,(121467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[22, 11, 42, 9, 66, 251, 41],⟨areaIndex (0,2,8),true,(227131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[23, 12, 43, 10, 18, 4],⟨areaIndex (3,4,8),false,(224131/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(224131/1000000)⟩, ⟨areaIndex (0,2,8),true,(227131/1000000)⟩, ⟨areaIndex (0,7,8),true,(121467/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(236717/1000000)⟩, ⟨areaIndex (0,5,7),true,(9509/100000)⟩, ⟨areaIndex (3,4,7),false,(231551/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(9279/40000)⟩, ⟨areaIndex (2,4,8),false,(543911/1000000)⟩, ⟨areaIndex (3,5,7),false,(618987/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(129761/1000000)⟩, ⟨areaIndex (3,8,9),true,(200293/1000000)⟩, ⟨areaIndex (4,5,8),true,(156641/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 32,[2, 36],⟨areaIndex (0,1,3),true,(730961/1000000)⟩⟩, .regular ⟨.polynomial 33,[3, 222],⟨areaIndex (0,2,3),true,(721317/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 223],⟨areaIndex (0,2,4),true,(721317/1000000)⟩⟩, .regular ⟨.polynomial 35,[39, 16],⟨areaIndex (1,3,5),true,(180079/250000)⟩⟩,
   .regular ⟨.polynomial 37,[225, 17],⟨areaIndex (2,4,5),true,(44417/62500)⟩⟩, .regular ⟨.polynomial 1,[214, 8, 253],⟨areaIndex (1,3,8),false,(275381/500000)⟩⟩,
   .regular ⟨.polynomial 39,[254, 8, 51],⟨areaIndex (0,3,7),true,(337111/1000000)⟩⟩, .regular ⟨.polynomial 40,[255, 41, 17],⟨areaIndex (0,3,9),true,(105383/250000)⟩⟩,
   .regular ⟨.polynomial 41,[55, 10, 52],⟨areaIndex (0,4,7),true,(170467/500000)⟩⟩, .regular ⟨.polynomial 42,[244, 242, 24],⟨areaIndex (1,3,4),true,(39613/125000)⟩⟩,
   .regular ⟨.polynomial 43,[26, 231, 55],⟨areaIndex (2,3,8),true,(13373/40000)⟩⟩, .regular ⟨.polynomial 44,[53, 20, 46],⟨areaIndex (2,5,9),true,(6272/15625)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(6272/15625)⟩, ⟨areaIndex (2,3,8),true,(13373/40000)⟩, ⟨areaIndex (1,3,4),true,(39613/125000)⟩,
   ⟨areaIndex (0,4,7),true,(170467/500000)⟩, ⟨areaIndex (0,3,9),true,(105383/250000)⟩, ⟨areaIndex (0,3,7),true,(337111/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(275381/500000)⟩, ⟨areaIndex (2,4,5),true,(44417/62500)⟩, ⟨areaIndex (1,3,5),true,(180079/250000)⟩,
   ⟨areaIndex (0,2,4),true,(721317/1000000)⟩, ⟨areaIndex (0,2,3),true,(721317/1000000)⟩, ⟨areaIndex (0,1,3),true,(730961/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 45,[233, 21, 222],⟨areaIndex (2,8,9),true,(315761/1000000)⟩⟩, .regular ⟨.polynomial 46,[53, 58, 26],⟨areaIndex (3,5,7),true,(8801/25000)⟩⟩,
   .regular ⟨.polynomial 47,[54, 24, 225],⟨areaIndex (3,5,9),true,(411867/1000000)⟩⟩, .regular ⟨.polynomial 48,[26, 59, 28],⟨areaIndex (4,5,7),true,(23729/62500)⟩⟩,
   .regular ⟨.polynomial 49,[273, 50, 47, 259, 30],⟨areaIndex (0,5,9),true,(7201/62500)⟩⟩, .regular ⟨.polynomial 4,[277, 244, 15, 254, 220],⟨areaIndex (1,2,3),true,(22523/200000)⟩⟩,
   .regular ⟨.polynomial 6,[16, 253, 11, 0, 227],⟨areaIndex (2,3,7),true,(23861/200000)⟩⟩, .regular ⟨.polynomial 79,[228, 24, 270, 254, 12],⟨areaIndex (1,3,4),false,(144247/250000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 253, 11, 255, 25],⟨areaIndex (0,1,7),true,(272329/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 254, 12, 256, 38],⟨areaIndex (3,4,7),true,(139339/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[257, 6, 255, 8, 27],⟨areaIndex (1,5,7),true,(293881/1000000)⟩⟩, .regular ⟨.polynomial 71,[65, 271, 36, 21, 244, 273, 56],⟨areaIndex (2,5,8),true,(194753/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(194753/1000000)⟩, ⟨areaIndex (1,5,7),true,(293881/1000000)⟩, ⟨areaIndex (3,4,7),true,(139339/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(272329/1000000)⟩, ⟨areaIndex (1,3,4),false,(144247/250000)⟩, ⟨areaIndex (2,3,7),true,(23861/200000)⟩,
   ⟨areaIndex (1,2,3),true,(22523/200000)⟩, ⟨areaIndex (0,5,9),true,(7201/62500)⟩, ⟨areaIndex (4,5,7),true,(23729/62500)⟩,
   ⟨areaIndex (3,5,9),true,(411867/1000000)⟩, ⟨areaIndex (3,5,7),true,(8801/25000)⟩, ⟨areaIndex (2,8,9),true,(315761/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 53,[14, 26, 257, 272, 259, 71, 29],⟨areaIndex (0,1,8),true,(61669/250000)⟩⟩, .regular ⟨.polynomial 54,[255, 268, 243, 26, 20, 273, 186],⟨areaIndex (0,4,8),true,(108397/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 60, 247, 18, 15, 266, 229],⟨areaIndex (3,7,8),true,(63641/500000)⟩⟩, .regular ⟨.polynomial 56,[252, 61, 248, 55, 49, 267, 230],⟨areaIndex (4,7,8),true,(11667/100000)⟩⟩,
   .regular ⟨.polynomial 15,[249, 27, 30, 10, 29, 263, 22],⟨areaIndex (0,2,7),true,(186617/1000000)⟩⟩, .regular ⟨.polynomial 16,[42, 11, 250, 25, 5, 264, 23],⟨areaIndex (2,5,7),true,(7087/40000)⟩⟩,
   .regular ⟨.polynomial 57,[15, 268, 18, 265, 257, 7, 191],⟨areaIndex (1,7,9),true,(113523/1000000)⟩⟩, .regular ⟨.polynomial 80,[274, 51, 242, 28, 14, 53, 225],⟨areaIndex (0,8,9),true,(32667/250000)⟩⟩,
   .regular ⟨.polynomial 74,[27, 280, 278, 21, 285, 249, 236],⟨areaIndex (3,5,8),true,(60089/500000)⟩⟩, .regular ⟨.polynomial 58,[18, 258, 21, 11, 260, 17, 194],⟨areaIndex (4,7,9),true,(142827/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[19, 56, 22, 251, 261, 45, 195],⟨areaIndex (4,8,9),true,(24079/125000)⟩⟩, .regular ⟨.polynomial 60,[25, 48, 268, 2, 270, 46, 40],⟨areaIndex (1,5,8),true,(262853/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(262853/1000000)⟩, ⟨areaIndex (4,8,9),true,(24079/125000)⟩, ⟨areaIndex (4,7,9),true,(142827/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(60089/500000)⟩, ⟨areaIndex (0,8,9),true,(32667/250000)⟩, ⟨areaIndex (1,7,9),true,(113523/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(7087/40000)⟩, ⟨areaIndex (0,2,7),true,(186617/1000000)⟩, ⟨areaIndex (4,7,8),true,(11667/100000)⟩,
   ⟨areaIndex (3,7,8),true,(63641/500000)⟩, ⟨areaIndex (0,4,8),true,(108397/1000000)⟩, ⟨areaIndex (0,1,8),true,(61669/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 61,[296, 9, 18, 38, 35, 257, 241],⟨areaIndex (1,7,8),true,(103967/1000000)⟩⟩, .regular ⟨.polynomial 62,[32, 277, 283, 46, 290, 3, 241],⟨areaIndex (5,7,9),true,(103837/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[247, 17, 273],⟨areaIndex (0,3,7),false,(10303/20000)⟩⟩, .regular ⟨.polynomial 64,[248, 14, 287],⟨areaIndex (1,3,8),false,(540803/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[19, 280, 9],⟨areaIndex (0,1,9),true,(119713/250000)⟩⟩, .regular ⟨.polynomial 66,[289, 43, 14],⟨areaIndex (0,3,7),true,(341749/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[290, 10, 52],⟨areaIndex (0,3,9),true,(423961/1000000)⟩⟩, .regular ⟨.polynomial 67,[17, 11, 8],⟨areaIndex (0,4,9),true,(431697/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[279, 277, 22],⟨areaIndex (1,3,4),true,(325339/1000000)⟩⟩, .regular ⟨.polynomial 81,[245, 280, 22],⟨areaIndex (3,5,7),false,(29943/50000)⟩⟩,
   .regular ⟨.polynomial 68,[281, 9, 19],⟨areaIndex (1,3,8),true,(324249/1000000)⟩⟩, .regular ⟨.polynomial 27,[28, 268, 20],⟨areaIndex (2,3,8),true,(339587/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(339587/1000000)⟩, ⟨areaIndex (1,3,8),true,(324249/1000000)⟩, ⟨areaIndex (3,5,7),false,(29943/50000)⟩,
   ⟨areaIndex (1,3,4),true,(325339/1000000)⟩, ⟨areaIndex (0,4,9),true,(431697/1000000)⟩, ⟨areaIndex (0,3,9),true,(423961/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(341749/1000000)⟩, ⟨areaIndex (0,1,9),true,(119713/250000)⟩, ⟨areaIndex (1,3,8),false,(540803/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(10303/20000)⟩, ⟨areaIndex (5,7,9),true,(103837/1000000)⟩, ⟨areaIndex (1,7,8),true,(103967/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 76,[242, 273, 18],⟨areaIndex (4,5,7),false,(610463/1000000)⟩⟩, .regular ⟨.polynomial 77,[243, 25, 60],⟨areaIndex (2,4,8),false,(132311/250000)⟩⟩,
   .regular ⟨.polynomial 69,[275, 271, 22],⟨areaIndex (2,4,8),true,(30267/100000)⟩⟩, .regular ⟨.polynomial 82,[18, 24, 64],⟨areaIndex (3,5,7),true,(179141/500000)⟩⟩,
   .support 29 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [291, 32] ⟨areaIndex (1,2,3),true,(121639/1000000)⟩, .support 78 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [40, 3] ⟨areaIndex (2,4,9),true,(152403/1000000)⟩,
   .regular ⟨.polynomial 83,[1],⟨areaIndex (1,2,5),true,(121639/1000000)⟩⟩, .regular ⟨.polynomial 31,[50],⟨areaIndex (2,3,4),false,(18083/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[265, 291, 14, 35, 265],⟨areaIndex (0,1,7),false,(44573/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[266, 292, 15, 36, 55, 4],⟨areaIndex (2,3,7),true,(123401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[267, 11, 306, 33, 267],⟨areaIndex (0,1,8),false,(46323/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[265, 28, 299, 38, 302, 23, 270],⟨areaIndex (5,7,8),true,(14107/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(14107/125000)⟩, ⟨areaIndex (0,1,8),false,(46323/100000)⟩, ⟨areaIndex (2,3,7),true,(123401/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(44573/100000)⟩, ⟨areaIndex (2,3,4),false,(18083/62500)⟩, ⟨areaIndex (1,2,5),true,(121639/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(152403/1000000)⟩, ⟨areaIndex (1,2,3),true,(121639/1000000)⟩, ⟨areaIndex (3,5,7),true,(179141/500000)⟩,
   ⟨areaIndex (2,4,8),true,(30267/100000)⟩, ⟨areaIndex (2,4,8),false,(132311/250000)⟩, ⟨areaIndex (4,5,7),false,(610463/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[265, 12, 308, 61, 263, 255],⟨areaIndex (2,8,9),false,(32523/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[266, 13, 309, 62, 307, 56, 279],⟨areaIndex (4,5,8),true,(156877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[266, 11, 36, 63, 19, 289, 278],⟨areaIndex (3,8,9),true,(206749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[23, 36, 26, 298, 300, 290, 50],⟨areaIndex (2,7,9),true,(131307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[258, 2, 40, 13, 258],⟨areaIndex (2,4,8),false,(33063/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[0, 37, 286, 290, 9, 65],⟨areaIndex (3,4,7),false,(227003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[5, 276, 2, 287, 319, 309, 49],⟨areaIndex (0,5,7),true,(9697/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[21, 7, 40, 34, 66, 324, 46],⟨areaIndex (0,1,8),true,(62303/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[261, 279, 5, 35, 26, 1, 308],⟨areaIndex (0,7,8),true,(24551/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[20, 9, 41, 7, 66, 322, 40],⟨areaIndex (0,2,8),true,(116607/500000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 33],⟨areaIndex (0,1,3),true,(183393/250000)⟩⟩, .regular ⟨.polynomial 33,[2, 292],⟨areaIndex (0,2,3),true,(144521/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(144521/200000)⟩, ⟨areaIndex (0,1,3),true,(183393/250000)⟩, ⟨areaIndex (0,2,8),true,(116607/500000)⟩,
   ⟨areaIndex (0,7,8),true,(24551/200000)⟩, ⟨areaIndex (0,1,8),true,(62303/250000)⟩, ⟨areaIndex (0,5,7),true,(9697/100000)⟩,
   ⟨areaIndex (3,4,7),false,(227003/1000000)⟩, ⟨areaIndex (2,4,8),false,(33063/62500)⟩, ⟨areaIndex (2,7,9),true,(131307/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(206749/1000000)⟩, ⟨areaIndex (4,5,8),true,(156877/1000000)⟩, ⟨areaIndex (2,8,9),false,(32523/62500)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 34,[3, 293],⟨areaIndex (0,2,4),true,(144521/200000)⟩⟩, .regular ⟨.polynomial 36,[294, 13],⟨areaIndex (2,3,5),true,(356353/500000)⟩⟩,
   .regular ⟨.polynomial 37,[295, 14],⟨areaIndex (2,4,5),true,(356353/500000)⟩⟩, .regular ⟨.polynomial 1,[284, 7, 323],⟨areaIndex (1,3,8),false,(538267/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[47, 316, 12],⟨areaIndex (0,2,9),true,(102731/250000)⟩⟩, .regular ⟨.polynomial 39,[325, 8, 50],⟨areaIndex (0,3,7),true,(343037/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[326, 46, 15],⟨areaIndex (0,3,9),true,(430417/1000000)⟩⟩, .regular ⟨.polynomial 41,[53, 10, 51],⟨areaIndex (0,4,7),true,(173911/500000)⟩⟩,
   .regular ⟨.polynomial 84,[315, 57, 28],⟨areaIndex (1,3,5),true,(745163/1000000)⟩⟩, .regular ⟨.polynomial 43,[23, 302, 54],⟨areaIndex (2,3,8),true,(343683/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[52, 18, 44],⟨areaIndex (2,5,9),true,(412319/1000000)⟩⟩, .regular ⟨.polynomial 45,[304, 19, 293],⟨areaIndex (2,8,9),true,(317307/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(317307/1000000)⟩, ⟨areaIndex (2,5,9),true,(412319/1000000)⟩, ⟨areaIndex (2,3,8),true,(343683/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(745163/1000000)⟩, ⟨areaIndex (0,4,7),true,(173911/500000)⟩, ⟨areaIndex (0,3,9),true,(430417/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(343037/1000000)⟩, ⟨areaIndex (0,2,9),true,(102731/250000)⟩, ⟨areaIndex (1,3,8),false,(538267/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(356353/500000)⟩, ⟨areaIndex (2,3,5),true,(356353/500000)⟩, ⟨areaIndex (0,2,4),true,(144521/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 46,[51, 57, 24],⟨areaIndex (3,5,7),true,(90079/250000)⟩⟩, .regular ⟨.polynomial 47,[52, 22, 296],⟨areaIndex (3,5,9),true,(419927/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 58, 26],⟨areaIndex (4,5,7),true,(386403/1000000)⟩⟩, .regular ⟨.polynomial 49,[344, 55, 46, 330, 28],⟨areaIndex (0,5,9),true,(122369/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[16, 323, 10, 35, 297],⟨areaIndex (2,3,7),true,(24743/200000)⟩⟩, .regular ⟨.polynomial 79,[298, 23, 340, 324, 11],⟨areaIndex (1,3,4),false,(555347/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[37, 306, 45, 317, 34],⟨areaIndex (1,3,9),true,(71837/500000)⟩⟩, .regular ⟨.polynomial 10,[13, 324, 11, 326, 25],⟨areaIndex (0,1,7),true,(56607/200000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 325, 12, 327, 35],⟨areaIndex (3,4,7),true,(28829/200000)⟩⟩, .regular ⟨.polynomial 51,[328, 6, 326, 8, 27],⟨areaIndex (1,5,7),true,(956/3125)⟩⟩,
   .regular ⟨.polynomial 71,[64, 342, 34, 22, 315, 344, 55],⟨areaIndex (2,5,8),true,(103539/500000)⟩⟩, .regular ⟨.polynomial 53,[50, 26, 328, 343, 330, 69, 29],⟨areaIndex (0,1,8),true,(258441/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(258441/1000000)⟩, ⟨areaIndex (2,5,8),true,(103539/500000)⟩, ⟨areaIndex (1,5,7),true,(956/3125)⟩,
   ⟨areaIndex (3,4,7),true,(28829/200000)⟩, ⟨areaIndex (0,1,7),true,(56607/200000)⟩, ⟨areaIndex (1,3,9),true,(71837/500000)⟩,
   ⟨areaIndex (1,3,4),false,(555347/1000000)⟩, ⟨areaIndex (2,3,7),true,(24743/200000)⟩, ⟨areaIndex (0,5,9),true,(122369/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(386403/1000000)⟩, ⟨areaIndex (3,5,9),true,(419927/1000000)⟩, ⟨areaIndex (3,5,7),true,(90079/250000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 54,[326, 339, 314, 26, 21, 344, 257],⟨areaIndex (0,4,8),true,(109229/1000000)⟩⟩, .regular ⟨.polynomial 55,[8, 65, 318, 18, 15, 337, 300],⟨areaIndex (3,7,8),true,(32773/250000)⟩⟩,
   .regular ⟨.polynomial 56,[323, 66, 319, 54, 47, 338, 301],⟨areaIndex (4,7,8),true,(119629/1000000)⟩⟩, .regular ⟨.polynomial 15,[320, 28, 30, 46, 29, 334, 23],⟨areaIndex (0,2,7),true,(97389/500000)⟩⟩,
   .regular ⟨.polynomial 86,[33, 9, 340, 19, 12, 335, 309],⟨areaIndex (5,7,9),true,(21491/200000)⟩⟩, .regular ⟨.polynomial 16,[41, 48, 322, 20, 6, 336, 25],⟨areaIndex (2,5,7),true,(47507/250000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 340, 19, 337, 329, 8, 263],⟨areaIndex (1,7,9),true,(58351/500000)⟩⟩, .regular ⟨.polynomial 80,[346, 49, 314, 30, 15, 52, 297],⟨areaIndex (0,8,9),true,(67231/500000)⟩⟩,
   .regular ⟨.polynomial 74,[29, 352, 350, 22, 357, 321, 308],⟨areaIndex (3,5,8),true,(121381/1000000)⟩⟩, .regular ⟨.polynomial 75,[332, 8, 26, 54, 28, 322, 310],⟨areaIndex (4,8,9),true,(3104/15625)⟩⟩,
   .regular ⟨.polynomial 60,[61, 46, 339, 1, 341, 44, 40],⟨areaIndex (1,5,8),true,(137871/500000)⟩⟩, .regular ⟨.polynomial 87,[54, 47, 26, 328, 52, 9, 268],⟨areaIndex (1,7,8),true,(54561/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(54561/500000)⟩, ⟨areaIndex (1,5,8),true,(137871/500000)⟩, ⟨areaIndex (4,8,9),true,(3104/15625)⟩,
   ⟨areaIndex (3,5,8),true,(121381/1000000)⟩, ⟨areaIndex (0,8,9),true,(67231/500000)⟩, ⟨areaIndex (1,7,9),true,(58351/500000)⟩,
   ⟨areaIndex (2,5,7),true,(47507/250000)⟩, ⟨areaIndex (5,7,9),true,(21491/200000)⟩, ⟨areaIndex (0,2,7),true,(97389/500000)⟩,
   ⟨areaIndex (4,7,8),true,(119629/1000000)⟩, ⟨areaIndex (3,7,8),true,(32773/250000)⟩, ⟨areaIndex (0,4,8),true,(109229/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 63,[317, 16, 343],⟨areaIndex (0,3,7),false,(126111/250000)⟩⟩, .regular ⟨.polynomial 64,[318, 13, 357],⟨areaIndex (1,3,8),false,(264519/500000)⟩⟩,
   .regular ⟨.polynomial 65,[18, 350, 7],⟨areaIndex (0,1,9),true,(492737/1000000)⟩⟩, .regular ⟨.polynomial 66,[359, 42, 13],⟨areaIndex (0,3,7),true,(346847/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[360, 8, 49],⟨areaIndex (0,3,9),true,(434211/1000000)⟩⟩, .regular ⟨.polynomial 67,[16, 9, 7],⟨areaIndex (0,4,9),true,(442347/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[349, 347, 21],⟨areaIndex (1,3,4),true,(66029/200000)⟩⟩, .regular ⟨.polynomial 68,[350, 7, 17],⟨areaIndex (1,3,8),true,(166607/500000)⟩⟩,
   .regular ⟨.polynomial 27,[27, 337, 18],⟨areaIndex (2,3,8),true,(347807/1000000)⟩⟩, .regular ⟨.polynomial 76,[311, 342, 15],⟨areaIndex (4,5,7),false,(59761/100000)⟩⟩,
   .regular ⟨.polynomial 77,[312, 23, 56],⟨areaIndex (2,4,8),false,(516683/1000000)⟩⟩, .regular ⟨.polynomial 69,[344, 340, 20],⟨areaIndex (2,4,8),true,(305629/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(305629/1000000)⟩, ⟨areaIndex (2,4,8),false,(516683/1000000)⟩, ⟨areaIndex (4,5,7),false,(59761/100000)⟩,
   ⟨areaIndex (2,3,8),true,(347807/1000000)⟩, ⟨areaIndex (1,3,8),true,(166607/500000)⟩, ⟨areaIndex (1,3,4),true,(66029/200000)⟩,
   ⟨areaIndex (0,4,9),true,(442347/1000000)⟩, ⟨areaIndex (0,3,9),true,(434211/1000000)⟩, ⟨areaIndex (0,3,7),true,(346847/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(492737/1000000)⟩, ⟨areaIndex (1,3,8),false,(264519/500000)⟩, ⟨areaIndex (0,3,7),false,(126111/250000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 82,[15, 22, 60],⟨areaIndex (3,5,7),true,(365329/1000000)⟩⟩, .support 29 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [360, 31] ⟨areaIndex (1,2,3),true,(127541/1000000)⟩,
   .support 78 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [38, 3] ⟨areaIndex (2,4,9),true,(31409/200000)⟩, .regular ⟨.polynomial 83,[1],⟨areaIndex (1,2,5),true,(127541/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[50],⟨areaIndex (3,4,5),false,(143647/500000)⟩⟩, .regular ⟨.polynomial 31,[50],⟨areaIndex (2,3,4),false,(143647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[335, 361, 14, 34, 335],⟨areaIndex (0,1,7),false,(55079/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[336, 362, 15, 35, 55, 5],⟨areaIndex (2,3,7),true,(126567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[337, 12, 376, 32, 337],⟨areaIndex (0,1,8),false,(90853/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[335, 26, 369, 37, 372, 22, 340],⟨areaIndex (5,7,8),true,(114363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[335, 13, 378, 60, 333, 325],⟨areaIndex (2,8,9),false,(129539/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[336, 14, 379, 61, 377, 56, 349],⟨areaIndex (4,5,8),true,(157087/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(157087/1000000)⟩, ⟨areaIndex (2,8,9),false,(129539/250000)⟩, ⟨areaIndex (5,7,8),true,(114363/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(90853/200000)⟩, ⟨areaIndex (2,3,7),true,(126567/1000000)⟩, ⟨areaIndex (0,1,7),false,(55079/125000)⟩,
   ⟨areaIndex (2,3,4),false,(143647/500000)⟩, ⟨areaIndex (3,4,5),false,(143647/500000)⟩, ⟨areaIndex (1,2,5),true,(127541/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(31409/200000)⟩, ⟨areaIndex (1,2,3),true,(127541/1000000)⟩, ⟨areaIndex (3,5,7),true,(365329/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[336, 12, 35, 62, 19, 359, 348],⟨areaIndex (3,8,9),true,(105709/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[23, 35, 25, 368, 370, 360, 49],⟨areaIndex (2,7,9),true,(132431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[328, 2, 39, 14, 328],⟨areaIndex (2,4,8),false,(516473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[329, 3, 40, 15, 9, 10],⟨areaIndex (3,4,8),false,(219739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[1, 37, 357, 361, 10, 0],⟨areaIndex (3,4,7),false,(111699/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[6, 347, 3, 358, 390, 380, 49],⟨areaIndex (0,5,7),true,(98271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[331, 349, 5, 33, 26, 0, 378],⟨areaIndex (0,7,8),true,(123709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[21, 9, 40, 7, 66, 392, 39],⟨areaIndex (0,2,8),true,(240239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[22, 10, 41, 8, 15, 3],⟨areaIndex (3,4,8),false,(1347/6250)⟩⟩, .regular ⟨.polynomial 32,[2, 33],⟨areaIndex (0,1,3),true,(739681/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 363],⟨areaIndex (0,2,3),true,(723559/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 364],⟨areaIndex (0,2,4),true,(723559/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(723559/1000000)⟩, ⟨areaIndex (0,2,3),true,(723559/1000000)⟩, ⟨areaIndex (0,1,3),true,(739681/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(1347/6250)⟩, ⟨areaIndex (0,2,8),true,(240239/1000000)⟩, ⟨areaIndex (0,7,8),true,(123709/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(98271/1000000)⟩, ⟨areaIndex (3,4,7),false,(111699/500000)⟩, ⟨areaIndex (3,4,8),false,(219739/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(516473/1000000)⟩, ⟨areaIndex (2,7,9),true,(132431/1000000)⟩, ⟨areaIndex (3,8,9),true,(105709/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 37,[365, 14],⟨areaIndex (2,4,5),true,(714213/1000000)⟩⟩, .regular ⟨.polynomial 70,[45, 385, 11],⟨areaIndex (0,2,9),true,(420209/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[394, 7, 48],⟨areaIndex (0,3,7),true,(347801/1000000)⟩⟩, .regular ⟨.polynomial 40,[395, 43, 14],⟨areaIndex (0,3,9),true,(2743/6250)⟩⟩,
   .regular ⟨.polynomial 41,[51, 9, 49],⟨areaIndex (0,4,7),true,(352567/1000000)⟩⟩, .regular ⟨.polynomial 84,[384, 55, 28],⟨areaIndex (1,3,5),true,(764249/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[22, 371, 52],⟨areaIndex (2,3,8),true,(350659/1000000)⟩⟩, .regular ⟨.polynomial 44,[49, 17, 50],⟨areaIndex (2,5,9),true,(214957/500000)⟩⟩,
   .regular ⟨.polynomial 45,[373, 18, 362],⟨areaIndex (2,8,9),true,(318431/1000000)⟩⟩, .regular ⟨.polynomial 46,[48, 55, 23],⟨areaIndex (3,5,7),true,(91709/250000)⟩⟩,
   .regular ⟨.polynomial 47,[49, 21, 365],⟨areaIndex (3,5,9),true,(425799/1000000)⟩⟩, .regular ⟨.polynomial 48,[23, 56, 25],⟨areaIndex (4,5,7),true,(391079/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(391079/1000000)⟩, ⟨areaIndex (3,5,9),true,(425799/1000000)⟩, ⟨areaIndex (3,5,7),true,(91709/250000)⟩,
   ⟨areaIndex (2,8,9),true,(318431/1000000)⟩, ⟨areaIndex (2,5,9),true,(214957/500000)⟩, ⟨areaIndex (2,3,8),true,(350659/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(764249/1000000)⟩, ⟨areaIndex (0,4,7),true,(352567/1000000)⟩, ⟨areaIndex (0,3,9),true,(2743/6250)⟩,
   ⟨areaIndex (0,3,7),true,(347801/1000000)⟩, ⟨areaIndex (0,2,9),true,(420209/1000000)⟩, ⟨areaIndex (2,4,5),true,(714213/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 88,[14, 402, 413, 407, 364],⟨areaIndex (0,3,5),true,(11703/125000)⟩⟩, .regular ⟨.polynomial 49,[414, 53, 46, 400, 28],⟨areaIndex (0,5,9),true,(32101/250000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 393, 11, 36, 367],⟨areaIndex (2,3,7),true,(25361/200000)⟩⟩, .regular ⟨.polynomial 89,[17, 377, 2, 44, 359],⟨areaIndex (0,3,4),true,(50571/500000)⟩⟩,
   .regular ⟨.polynomial 79,[369, 23, 0, 395, 13],⟨areaIndex (1,3,4),false,(538501/1000000)⟩⟩, .regular ⟨.polynomial 85,[39, 377, 46, 388, 35],⟨areaIndex (1,3,9),true,(148157/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 395, 13, 397, 25],⟨areaIndex (0,1,7),true,(291561/1000000)⟩⟩, .regular ⟨.polynomial 10,[16, 396, 14, 398, 36],⟨areaIndex (3,4,7),true,(7391/50000)⟩⟩,
   .regular ⟨.polynomial 51,[399, 8, 397, 10, 27],⟨areaIndex (1,5,7),true,(157759/500000)⟩⟩, .regular ⟨.polynomial 90,[413, 58, 408, 49, 36],⟨areaIndex (3,5,8),true,(124669/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[64, 414, 36, 23, 387, 9, 57],⟨areaIndex (2,5,8),true,(216333/1000000)⟩⟩, .regular ⟨.polynomial 53,[52, 28, 400, 415, 402, 70, 30],⟨areaIndex (0,1,8),true,(4172/15625)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(4172/15625)⟩, ⟨areaIndex (2,5,8),true,(216333/1000000)⟩, ⟨areaIndex (3,5,8),true,(124669/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(157759/500000)⟩, ⟨areaIndex (3,4,7),true,(7391/50000)⟩, ⟨areaIndex (0,1,7),true,(291561/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(148157/1000000)⟩, ⟨areaIndex (1,3,4),false,(538501/1000000)⟩, ⟨areaIndex (0,3,4),true,(50571/500000)⟩,
   ⟨areaIndex (2,3,7),true,(25361/200000)⟩, ⟨areaIndex (0,5,9),true,(32101/250000)⟩, ⟨areaIndex (0,3,5),true,(11703/125000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 54,[398, 411, 386, 28, 23, 416, 329],⟨areaIndex (0,4,8),true,(13763/125000)⟩⟩, .regular ⟨.polynomial 55,[10, 65, 390, 21, 18, 409, 372],⟨areaIndex (3,7,8),true,(134543/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[395, 66, 391, 56, 50, 410, 373],⟨areaIndex (4,7,8),true,(30509/250000)⟩⟩, .regular ⟨.polynomial 15,[392, 29, 32, 49, 31, 406, 61],⟨areaIndex (0,2,7),true,(50521/250000)⟩⟩,
   .regular ⟨.polynomial 86,[34, 10, 412, 22, 14, 407, 381],⟨areaIndex (5,7,9),true,(110821/1000000)⟩⟩, .regular ⟨.polynomial 16,[43, 51, 394, 23, 6, 408, 63],⟨areaIndex (2,5,7),true,(49987/250000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 412, 22, 409, 401, 9, 335],⟨areaIndex (1,7,9),true,(120093/1000000)⟩⟩, .regular ⟨.polynomial 80,[418, 52, 386, 31, 17, 55, 369],⟨areaIndex (0,8,9),true,(137559/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[403, 7, 28, 56, 30, 393, 381],⟨areaIndex (4,8,9),true,(51/250)⟩⟩, .regular ⟨.polynomial 60,[62, 47, 410, 11, 412, 45, 40],⟨areaIndex (1,5,8),true,(286303/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[56, 48, 28, 399, 54, 8, 339],⟨areaIndex (1,7,8),true,(113363/1000000)⟩⟩, .regular ⟨.polynomial 63,[388, 16, 414],⟨areaIndex (0,3,7),false,(247959/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(247959/500000)⟩, ⟨areaIndex (1,7,8),true,(113363/1000000)⟩, ⟨areaIndex (1,5,8),true,(286303/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(51/250)⟩, ⟨areaIndex (0,8,9),true,(137559/1000000)⟩, ⟨areaIndex (1,7,9),true,(120093/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(49987/250000)⟩, ⟨areaIndex (5,7,9),true,(110821/1000000)⟩, ⟨areaIndex (0,2,7),true,(50521/250000)⟩,
   ⟨areaIndex (4,7,8),true,(30509/250000)⟩, ⟨areaIndex (3,7,8),true,(134543/1000000)⟩, ⟨areaIndex (0,4,8),true,(13763/125000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 64,[389, 12, 428],⟨areaIndex (1,3,8),false,(520471/1000000)⟩⟩, .regular ⟨.polynomial 65,[18, 421, 6],⟨areaIndex (0,1,9),true,(252327/500000)⟩⟩,
   .regular ⟨.polynomial 66,[430, 43, 12],⟨areaIndex (0,3,7),true,(87813/250000)⟩⟩, .regular ⟨.polynomial 25,[431, 7, 50],⟨areaIndex (0,3,9),true,(441977/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[15, 8, 7],⟨areaIndex (0,4,9),true,(451663/1000000)⟩⟩, .regular ⟨.polynomial 26,[420, 418, 21],⟨areaIndex (1,3,4),true,(16691/50000)⟩⟩,
   .regular ⟨.polynomial 68,[421, 7, 16],⟨areaIndex (1,3,8),true,(170453/500000)⟩⟩, .regular ⟨.polynomial 27,[28, 408, 17],⟨areaIndex (2,3,8),true,(88587/250000)⟩⟩,
   .regular ⟨.polynomial 76,[382, 413, 14],⟨areaIndex (4,5,7),false,(58769/100000)⟩⟩, .regular ⟨.polynomial 77,[383, 22, 57],⟨areaIndex (2,4,8),false,(253609/500000)⟩⟩,
   .regular ⟨.polynomial 69,[415, 411, 19],⟨areaIndex (2,4,8),true,(77009/250000)⟩⟩, .regular ⟨.polynomial 82,[25, 21, 61],⟨areaIndex (3,5,7),true,(14943/40000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(14943/40000)⟩, ⟨areaIndex (2,4,8),true,(77009/250000)⟩, ⟨areaIndex (2,4,8),false,(253609/500000)⟩,
   ⟨areaIndex (4,5,7),false,(58769/100000)⟩, ⟨areaIndex (2,3,8),true,(88587/250000)⟩, ⟨areaIndex (1,3,8),true,(170453/500000)⟩,
   ⟨areaIndex (1,3,4),true,(16691/50000)⟩, ⟨areaIndex (0,4,9),true,(451663/1000000)⟩, ⟨areaIndex (0,3,9),true,(441977/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(87813/250000)⟩, ⟨areaIndex (0,1,9),true,(252327/500000)⟩, ⟨areaIndex (1,3,8),false,(520471/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.support 29 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [431, 31] ⟨areaIndex (1,2,3),true,(16517/125000)⟩, .support 78 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [40, 3] ⟨areaIndex (2,4,9),true,(40137/250000)⟩,
   .regular ⟨.polynomial 83,[1],⟨areaIndex (1,2,5),true,(16517/125000)⟩⟩, .regular ⟨.polynomial 31,[50],⟨areaIndex (2,3,4),false,(285787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[405, 431, 13, 33, 405],⟨areaIndex (0,1,7),false,(436227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[406, 432, 14, 34, 54, 4],⟨areaIndex (2,3,7),true,(64569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[407, 11, 446, 30, 407],⟨areaIndex (0,1,8),false,(446573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[405, 24, 439, 36, 442, 21, 410],⟨areaIndex (5,7,8),true,(115597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[405, 12, 448, 60, 403, 395],⟨areaIndex (2,8,9),false,(515603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[406, 13, 449, 61, 447, 56, 419],⟨areaIndex (4,5,8),true,(157243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[406, 11, 33, 62, 18, 429, 418],⟨areaIndex (3,8,9),true,(215067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[22, 33, 24, 438, 440, 430, 50],⟨areaIndex (2,7,9),true,(833/6250)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(833/6250)⟩, ⟨areaIndex (3,8,9),true,(215067/1000000)⟩, ⟨areaIndex (4,5,8),true,(157243/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(515603/1000000)⟩, ⟨areaIndex (5,7,8),true,(115597/1000000)⟩, ⟨areaIndex (0,1,8),false,(446573/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(64569/500000)⟩, ⟨areaIndex (0,1,7),false,(436227/1000000)⟩, ⟨areaIndex (2,3,4),false,(285787/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(16517/125000)⟩, ⟨areaIndex (2,4,9),true,(40137/250000)⟩, ⟨areaIndex (1,2,3),true,(16517/125000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[398, 2, 37, 13, 398],⟨areaIndex (2,4,8),false,(253531/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[0, 34, 426, 430, 9, 64],⟨areaIndex (3,4,7),false,(55121/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[5, 416, 2, 427, 459, 449, 48],⟨areaIndex (0,5,7),true,(19877/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[400, 418, 4, 41, 24, 0, 447],⟨areaIndex (0,7,8),true,(124539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[19, 8, 37, 6, 64, 461, 36],⟨areaIndex (0,2,8),true,(49243/200000)⟩⟩, .regular ⟨.polynomial 32,[1, 30],⟨areaIndex (0,1,3),true,(46547/62500)⟩⟩,
   .regular ⟨.polynomial 33,[2, 431],⟨areaIndex (0,2,3),true,(724389/1000000)⟩⟩, .regular ⟨.polynomial 34,[3, 432],⟨areaIndex (0,2,4),true,(724389/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[433, 12],⟨areaIndex (2,3,5),true,(715447/1000000)⟩⟩, .regular ⟨.polynomial 37,[434, 13],⟨areaIndex (2,4,5),true,(715447/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[462, 6, 44],⟨areaIndex (0,3,7),true,(176041/500000)⟩⟩, .regular ⟨.polynomial 40,[463, 39, 12],⟨areaIndex (0,3,9),true,(222813/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(222813/500000)⟩, ⟨areaIndex (0,3,7),true,(176041/500000)⟩, ⟨areaIndex (2,4,5),true,(715447/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(715447/1000000)⟩, ⟨areaIndex (0,2,4),true,(724389/1000000)⟩, ⟨areaIndex (0,2,3),true,(724389/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(46547/62500)⟩, ⟨areaIndex (0,2,8),true,(49243/200000)⟩, ⟨areaIndex (0,7,8),true,(124539/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(19877/200000)⟩, ⟨areaIndex (3,4,7),false,(55121/250000)⟩, ⟨areaIndex (2,4,8),false,(253531/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 41,[47, 8, 45],⟨areaIndex (0,4,7),true,(356679/1000000)⟩⟩, .regular ⟨.polynomial 84,[452, 52, 25],⟨areaIndex (1,3,5),true,(782093/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 439, 48],⟨areaIndex (2,3,8),true,(356681/1000000)⟩⟩, .regular ⟨.polynomial 44,[45, 15, 46],⟨areaIndex (2,5,9),true,(444049/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[441, 16, 430],⟨areaIndex (2,8,9),true,(3991/12500)⟩⟩, .regular ⟨.polynomial 46,[55, 51, 21],⟨areaIndex (3,5,7),true,(374809/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[56, 19, 433],⟨areaIndex (3,5,9),true,(13523/31250)⟩⟩, .regular ⟨.polynomial 48,[21, 52, 23],⟨areaIndex (4,5,7),true,(98719/250000)⟩⟩,
   .regular ⟨.polynomial 88,[14, 470, 481, 64, 432],⟨areaIndex (0,3,5),true,(23559/250000)⟩⟩, .regular ⟨.polynomial 49,[482, 49, 43, 468, 26],⟨areaIndex (0,5,9),true,(66871/500000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 461, 11, 33, 435],⟨areaIndex (2,3,7),true,(129351/1000000)⟩⟩, .regular ⟨.polynomial 89,[17, 445, 2, 41, 427],⟨areaIndex (0,3,4),true,(3193/31250)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(3193/31250)⟩, ⟨areaIndex (2,3,7),true,(129351/1000000)⟩, ⟨areaIndex (0,5,9),true,(66871/500000)⟩,
   ⟨areaIndex (0,3,5),true,(23559/250000)⟩, ⟨areaIndex (4,5,7),true,(98719/250000)⟩, ⟨areaIndex (3,5,9),true,(13523/31250)⟩,
   ⟨areaIndex (3,5,7),true,(374809/1000000)⟩, ⟨areaIndex (2,8,9),true,(3991/12500)⟩, ⟨areaIndex (2,5,9),true,(444049/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(356681/1000000)⟩, ⟨areaIndex (1,3,5),true,(782093/1000000)⟩, ⟨areaIndex (0,4,7),true,(356679/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 79,[437, 22, 0, 463, 13],⟨areaIndex (1,3,4),false,(65549/125000)⟩⟩, .regular ⟨.polynomial 85,[36, 445, 43, 456, 33],⟨areaIndex (1,3,9),true,(15163/100000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 463, 13, 465, 24],⟨areaIndex (0,1,7),true,(149477/500000)⟩⟩, .regular ⟨.polynomial 10,[16, 464, 14, 466, 34],⟨areaIndex (3,4,7),true,(75551/500000)⟩⟩,
   .regular ⟨.polynomial 91,[467, 457, 465, 5, 26],⟨areaIndex (1,2,7),true,(93787/1000000)⟩⟩, .regular ⟨.polynomial 51,[468, 9, 466, 11, 27],⟨areaIndex (1,5,7),true,(81163/250000)⟩⟩,
   .regular ⟨.polynomial 90,[482, 56, 477, 47, 35],⟨areaIndex (3,5,8),true,(130617/1000000)⟩⟩, .regular ⟨.polynomial 71,[61, 483, 35, 24, 456, 10, 55],⟨areaIndex (2,5,8),true,(224021/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[50, 28, 469, 484, 471, 67, 30],⟨areaIndex (0,1,8),true,(10969/40000)⟩⟩, .regular ⟨.polynomial 54,[467, 480, 455, 28, 23, 485, 398],⟨areaIndex (0,4,8),true,(110843/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[52, 478, 471, 22, 473, 53, 32],⟨areaIndex (0,1,9),true,(6491/12500)⟩⟩, .regular ⟨.polynomial 55,[12, 63, 460, 23, 20, 479, 442],⟨areaIndex (3,7,8),true,(68707/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(68707/500000)⟩, ⟨areaIndex (0,1,9),true,(6491/12500)⟩, ⟨areaIndex (0,4,8),true,(110843/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(10969/40000)⟩, ⟨areaIndex (2,5,8),true,(224021/1000000)⟩, ⟨areaIndex (3,5,8),true,(130617/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(81163/250000)⟩, ⟨areaIndex (1,2,7),true,(93787/1000000)⟩, ⟨areaIndex (3,4,7),true,(75551/500000)⟩,
   ⟨areaIndex (0,1,7),true,(149477/500000)⟩, ⟨areaIndex (1,3,9),true,(15163/100000)⟩, ⟨areaIndex (1,3,4),false,(65549/125000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 56,[465, 64, 461, 55, 49, 480, 443],⟨areaIndex (4,7,8),true,(62043/500000)⟩⟩, .regular ⟨.polynomial 15,[462, 31, 33, 48, 32, 476, 60],⟨areaIndex (0,2,7),true,(208687/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[35, 12, 482, 24, 16, 477, 451],⟨areaIndex (5,7,9),true,(113849/1000000)⟩⟩, .regular ⟨.polynomial 16,[43, 50, 464, 25, 7, 478, 62],⟨areaIndex (2,5,7),true,(52281/250000)⟩⟩,
   .regular ⟨.polynomial 57,[21, 11, 24, 479, 471, 10, 405],⟨areaIndex (1,7,9),true,(24713/200000)⟩⟩, .regular ⟨.polynomial 80,[488, 51, 456, 33, 19, 54, 439],⟨areaIndex (0,8,9),true,(28047/200000)⟩⟩,
   .regular ⟨.polynomial 59,[23, 55, 26, 463, 473, 44, 407],⟨areaIndex (4,8,9),true,(10431/50000)⟩⟩, .regular ⟨.polynomial 60,[61, 47, 480, 12, 482, 45, 41],⟨areaIndex (1,5,8),true,(74109/250000)⟩⟩,
   .regular ⟨.polynomial 87,[55, 48, 30, 469, 53, 8, 409],⟨areaIndex (1,7,8),true,(29263/250000)⟩⟩, .regular ⟨.polynomial 63,[458, 18, 484],⟨areaIndex (0,3,7),false,(19541/40000)⟩⟩,
   .regular ⟨.polynomial 64,[459, 13, 498],⟨areaIndex (1,3,8),false,(256627/500000)⟩⟩, .regular ⟨.polynomial 66,[499, 43, 11],⟨areaIndex (0,3,7),true,(354953/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(354953/1000000)⟩, ⟨areaIndex (1,3,8),false,(256627/500000)⟩, ⟨areaIndex (0,3,7),false,(19541/40000)⟩,
   ⟨areaIndex (1,7,8),true,(29263/250000)⟩, ⟨areaIndex (1,5,8),true,(74109/250000)⟩, ⟨areaIndex (4,8,9),true,(10431/50000)⟩,
   ⟨areaIndex (0,8,9),true,(28047/200000)⟩, ⟨areaIndex (1,7,9),true,(24713/200000)⟩, ⟨areaIndex (2,5,7),true,(52281/250000)⟩,
   ⟨areaIndex (5,7,9),true,(113849/1000000)⟩, ⟨areaIndex (0,2,7),true,(208687/1000000)⟩, ⟨areaIndex (4,7,8),true,(62043/500000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 25,[500, 6, 49],⟨areaIndex (0,3,9),true,(224151/500000)⟩⟩, .regular ⟨.polynomial 67,[15, 7, 6],⟨areaIndex (0,4,9),true,(229849/500000)⟩⟩,
   .regular ⟨.polynomial 92,[21, 487, 479],⟨areaIndex (1,2,4),true,(279787/1000000)⟩⟩, .regular ⟨.polynomial 26,[490, 488, 23],⟨areaIndex (1,3,4),true,(168551/500000)⟩⟩,
   .regular ⟨.polynomial 68,[491, 7, 16],⟨areaIndex (1,3,8),true,(173733/500000)⟩⟩, .regular ⟨.polynomial 27,[30, 478, 17],⟨areaIndex (2,3,8),true,(71953/200000)⟩⟩,
   .regular ⟨.polynomial 76,[452, 483, 14],⟨areaIndex (4,5,7),false,(289257/500000)⟩⟩, .regular ⟨.polynomial 77,[453, 23, 57],⟨areaIndex (2,4,8),false,(249687/500000)⟩⟩,
   .regular ⟨.polynomial 69,[485, 481, 19],⟨areaIndex (2,4,8),true,(155043/500000)⟩⟩, .regular ⟨.polynomial 82,[26, 21, 61],⟨areaIndex (3,5,7),true,(95907/250000)⟩⟩,
   .regular ⟨.polynomial 28,[60, 21, 62],⟨areaIndex (4,5,7),true,(198463/500000)⟩⟩, .support 29 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [8, 34] ⟨areaIndex (1,2,3),true,(136367/1000000)⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(136367/1000000)⟩, ⟨areaIndex (4,5,7),true,(198463/500000)⟩, ⟨areaIndex (3,5,7),true,(95907/250000)⟩,
   ⟨areaIndex (2,4,8),true,(155043/500000)⟩, ⟨areaIndex (2,4,8),false,(249687/500000)⟩, ⟨areaIndex (4,5,7),false,(289257/500000)⟩,
   ⟨areaIndex (2,3,8),true,(71953/200000)⟩, ⟨areaIndex (1,3,8),true,(173733/500000)⟩, ⟨areaIndex (1,3,4),true,(168551/500000)⟩,
   ⟨areaIndex (1,2,4),true,(279787/1000000)⟩, ⟨areaIndex (0,4,9),true,(229849/500000)⟩, ⟨areaIndex (0,3,9),true,(224151/500000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.support 78 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [43, 4] ⟨areaIndex (2,4,9),true,(5107/31250)⟩, .regular ⟨.polynomial 83,[1],⟨areaIndex (1,2,5),true,(136367/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[53],⟨areaIndex (3,4,5),false,(284553/1000000)⟩⟩, .regular ⟨.polynomial 31,[53],⟨areaIndex (2,3,4),false,(284553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[477, 503, 16, 37, 477],⟨areaIndex (0,1,7),false,(216263/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[478, 504, 17, 38, 58, 5],⟨areaIndex (2,3,7),true,(131487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[479, 13, 518, 33, 479],⟨areaIndex (0,1,8),false,(440013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[480, 14, 519, 34, 524, 5, 432],⟨areaIndex (2,5,8),false,(201081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[478, 27, 512, 41, 515, 24, 483],⟨areaIndex (5,7,8),true,(58391/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[478, 15, 521, 64, 476, 468],⟨areaIndex (2,8,9),false,(51343/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[479, 16, 522, 65, 520, 60, 492],⟨areaIndex (4,5,8),true,(15737/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[479, 14, 37, 66, 22, 502, 491],⟨areaIndex (3,8,9),true,(218107/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(218107/1000000)⟩, ⟨areaIndex (4,5,8),true,(15737/100000)⟩, ⟨areaIndex (2,8,9),false,(51343/100000)⟩,
   ⟨areaIndex (5,7,8),true,(58391/500000)⟩, ⟨areaIndex (2,5,8),false,(201081/500000)⟩, ⟨areaIndex (0,1,8),false,(440013/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(131487/1000000)⟩, ⟨areaIndex (0,1,7),false,(216263/500000)⟩, ⟨areaIndex (2,3,4),false,(284553/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(284553/1000000)⟩, ⟨areaIndex (1,2,5),true,(136367/1000000)⟩, ⟨areaIndex (2,4,9),true,(5107/31250)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[25, 36, 27, 511, 513, 503, 55],⟨areaIndex (2,7,9),true,(134001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[438, 15, 33, 7, 438],⟨areaIndex (3,5,7),false,(566389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[472, 15, 34, 503, 10, 11],⟨areaIndex (3,4,7),false,(216981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[5, 489, 2, 500, 532, 522, 53],⟨areaIndex (0,5,7),true,(100379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 7, 40, 45, 70, 537, 49],⟨areaIndex (0,1,8),true,(137439/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[474, 492, 5, 46, 29, 1, 521],⟨areaIndex (0,7,8),true,(6263/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[23, 9, 41, 7, 70, 535, 40],⟨areaIndex (0,2,8),true,(10077/40000)⟩⟩, .regular ⟨.polynomial 32,[1, 34],⟨areaIndex (0,1,3),true,(374581/500000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 505],⟨areaIndex (0,2,3),true,(72511/100000)⟩⟩, .regular ⟨.polynomial 34,[3, 506],⟨areaIndex (0,2,4),true,(72511/100000)⟩⟩,
   .regular ⟨.polynomial 37,[507, 13],⟨areaIndex (2,4,5),true,(89579/125000)⟩⟩, .regular ⟨.polynomial 1,[496, 6, 535],⟨areaIndex (1,3,8),false,(512601/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(512601/1000000)⟩, ⟨areaIndex (2,4,5),true,(89579/125000)⟩, ⟨areaIndex (0,2,4),true,(72511/100000)⟩,
   ⟨areaIndex (0,2,3),true,(72511/100000)⟩, ⟨areaIndex (0,1,3),true,(374581/500000)⟩, ⟨areaIndex (0,2,8),true,(10077/40000)⟩,
   ⟨areaIndex (0,7,8),true,(6263/50000)⟩, ⟨areaIndex (0,1,8),true,(137439/500000)⟩, ⟨areaIndex (0,5,7),true,(100379/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(216981/1000000)⟩, ⟨areaIndex (3,5,7),false,(566389/1000000)⟩, ⟨areaIndex (2,7,9),true,(134001/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 39,[536, 6, 48],⟨areaIndex (0,3,7),true,(177837/500000)⟩⟩, .regular ⟨.polynomial 40,[537, 43, 13],⟨areaIndex (0,3,9),true,(225671/500000)⟩⟩,
   .regular ⟨.polynomial 41,[52, 8, 49],⟨areaIndex (0,4,7),true,(360189/1000000)⟩⟩, .regular ⟨.polynomial 84,[526, 57, 29],⟨areaIndex (1,3,5),true,(2504/3125)⟩⟩,
   .regular ⟨.polynomial 43,[22, 513, 52],⟨areaIndex (2,3,8),true,(361901/1000000)⟩⟩, .regular ⟨.polynomial 44,[49, 16, 50],⟨areaIndex (2,5,9),true,(228487/500000)⟩⟩,
   .regular ⟨.polynomial 45,[515, 17, 504],⟨areaIndex (2,8,9),true,(320001/1000000)⟩⟩, .regular ⟨.polynomial 46,[60, 55, 22],⟨areaIndex (3,5,7),true,(384813/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[61, 20, 507],⟨areaIndex (3,5,9),true,(110431/250000)⟩⟩, .regular ⟨.polynomial 48,[22, 56, 24],⟨areaIndex (4,5,7),true,(199119/500000)⟩⟩,
   .regular ⟨.polynomial 88,[14, 544, 555, 70, 506],⟨areaIndex (0,3,5),true,(94843/1000000)⟩⟩, .regular ⟨.polynomial 49,[556, 53, 60, 542, 28],⟨areaIndex (0,5,9),true,(139393/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(139393/1000000)⟩, ⟨areaIndex (0,3,5),true,(94843/1000000)⟩, ⟨areaIndex (4,5,7),true,(199119/500000)⟩,
   ⟨areaIndex (3,5,9),true,(110431/250000)⟩, ⟨areaIndex (3,5,7),true,(384813/1000000)⟩, ⟨areaIndex (2,8,9),true,(320001/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(228487/500000)⟩, ⟨areaIndex (2,3,8),true,(361901/1000000)⟩, ⟨areaIndex (1,3,5),true,(2504/3125)⟩,
   ⟨areaIndex (0,4,7),true,(360189/1000000)⟩, ⟨areaIndex (0,3,9),true,(225671/500000)⟩, ⟨areaIndex (0,3,7),true,(177837/500000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 6,[15, 535, 11, 36, 509],⟨areaIndex (2,3,7),true,(5267/40000)⟩⟩, .regular ⟨.polynomial 89,[17, 519, 2, 45, 501],⟨areaIndex (0,3,4),true,(51557/500000)⟩⟩,
   .regular ⟨.polynomial 79,[511, 23, 0, 537, 13],⟨areaIndex (1,3,4),false,(25509/50000)⟩⟩, .regular ⟨.polynomial 85,[39, 519, 47, 530, 35],⟨areaIndex (1,3,9),true,(154743/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 537, 13, 539, 25],⟨areaIndex (0,1,7),true,(12273/40000)⟩⟩, .regular ⟨.polynomial 10,[16, 538, 14, 540, 36],⟨areaIndex (3,4,7),true,(153921/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 27, 15, 541, 17],⟨areaIndex (1,4,7),false,(33937/200000)⟩⟩, .regular ⟨.polynomial 91,[542, 532, 540, 6, 28],⟨areaIndex (1,2,7),true,(96297/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[543, 10, 541, 12, 29],⟨areaIndex (1,5,7),true,(167811/500000)⟩⟩, .regular ⟨.polynomial 90,[557, 61, 552, 52, 38],⟨areaIndex (3,5,8),true,(136093/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[49, 37, 531, 35, 38],⟨areaIndex (4,7,8),true,(31609/250000)⟩⟩, .regular ⟨.polynomial 71,[67, 559, 38, 26, 532, 12, 61],⟨areaIndex (2,5,8),true,(231203/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(231203/1000000)⟩, ⟨areaIndex (4,7,8),true,(31609/250000)⟩, ⟨areaIndex (3,5,8),true,(136093/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(167811/500000)⟩, ⟨areaIndex (1,2,7),true,(96297/1000000)⟩, ⟨areaIndex (1,4,7),false,(33937/200000)⟩,
   ⟨areaIndex (3,4,7),true,(153921/1000000)⟩, ⟨areaIndex (0,1,7),true,(12273/40000)⟩, ⟨areaIndex (1,3,9),true,(154743/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(25509/50000)⟩, ⟨areaIndex (0,3,4),true,(51557/500000)⟩, ⟨areaIndex (2,3,7),true,(5267/40000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 53,[56, 30, 545, 560, 547, 74, 33],⟨areaIndex (0,1,8),true,(281973/1000000)⟩⟩, .regular ⟨.polynomial 54,[543, 556, 531, 30, 26, 561, 474],⟨areaIndex (0,4,8),true,(2231/20000)⟩⟩,
   .regular ⟨.polynomial 72,[58, 554, 547, 24, 549, 60, 35],⟨areaIndex (0,1,9),true,(133741/250000)⟩⟩, .regular ⟨.polynomial 55,[14, 69, 536, 25, 22, 555, 518],⟨areaIndex (3,7,8),true,(69963/500000)⟩⟩,
   .regular ⟨.polynomial 15,[537, 32, 34, 52, 33, 551, 28],⟨areaIndex (0,2,7),true,(214947/1000000)⟩⟩, .regular ⟨.polynomial 86,[37, 13, 557, 25, 17, 552, 526],⟨areaIndex (5,7,9),true,(116999/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[45, 54, 539, 26, 6, 553, 30],⟨areaIndex (2,5,7),true,(54597/250000)⟩⟩, .regular ⟨.polynomial 57,[22, 11, 25, 554, 546, 10, 480],⟨areaIndex (1,7,9),true,(128167/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[563, 55, 531, 34, 20, 59, 514],⟨areaIndex (0,8,9),true,(35729/250000)⟩⟩, .regular ⟨.polynomial 59,[24, 60, 27, 538, 548, 46, 482],⟨areaIndex (4,8,9),true,(214009/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[66, 49, 555, 12, 557, 47, 43],⟨areaIndex (1,5,8),true,(307213/1000000)⟩⟩, .regular ⟨.polynomial 87,[59, 50, 31, 544, 57, 7, 484],⟨areaIndex (1,7,8),true,(24151/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(24151/200000)⟩, ⟨areaIndex (1,5,8),true,(307213/1000000)⟩, ⟨areaIndex (4,8,9),true,(214009/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(35729/250000)⟩, ⟨areaIndex (1,7,9),true,(128167/1000000)⟩, ⟨areaIndex (2,5,7),true,(54597/250000)⟩,
   ⟨areaIndex (5,7,9),true,(116999/1000000)⟩, ⟨areaIndex (0,2,7),true,(214947/1000000)⟩, ⟨areaIndex (3,7,8),true,(69963/500000)⟩,
   ⟨areaIndex (0,1,9),true,(133741/250000)⟩, ⟨areaIndex (0,4,8),true,(2231/20000)⟩, ⟨areaIndex (0,1,8),true,(281973/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 63,[19, 35, 559],⟨areaIndex (0,1,3),true,(755499/1000000)⟩⟩, .regular ⟨.polynomial 63,[534, 20, 560],⟨areaIndex (0,3,7),false,(240327/500000)⟩⟩,
   .regular ⟨.polynomial 64,[535, 13, 574],⟨areaIndex (1,3,8),false,(252753/500000)⟩⟩, .regular ⟨.polynomial 66,[575, 45, 11],⟨areaIndex (0,3,7),true,(179093/500000)⟩⟩,
   .regular ⟨.polynomial 25,[576, 7, 52],⟨areaIndex (0,3,9),true,(454023/1000000)⟩⟩, .regular ⟨.polynomial 67,[15, 8, 7],⟨areaIndex (0,4,9),true,(18739/40000)⟩⟩,
   .regular ⟨.polynomial 92,[22, 563, 555],⟨areaIndex (1,2,4),true,(282297/1000000)⟩⟩, .regular ⟨.polynomial 26,[566, 564, 25],⟨areaIndex (1,3,4),true,(339921/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[567, 8, 16],⟨areaIndex (1,3,8),true,(353681/1000000)⟩⟩, .regular ⟨.polynomial 94,[26, 24, 35],⟨areaIndex (1,4,5),true,(22567/40000)⟩⟩,
   .regular ⟨.polynomial 95,[33, 15, 38],⟨areaIndex (2,3,5),true,(183719/250000)⟩⟩, .regular ⟨.polynomial 96,[496, 530, 41],⟨areaIndex (3,5,9),false,(198901/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(198901/250000)⟩, ⟨areaIndex (2,3,5),true,(183719/250000)⟩, ⟨areaIndex (1,4,5),true,(22567/40000)⟩,
   ⟨areaIndex (1,3,8),true,(353681/1000000)⟩, ⟨areaIndex (1,3,4),true,(339921/1000000)⟩, ⟨areaIndex (1,2,4),true,(282297/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(18739/40000)⟩, ⟨areaIndex (0,3,9),true,(454023/1000000)⟩, ⟨areaIndex (0,3,7),true,(179093/500000)⟩,
   ⟨areaIndex (1,3,8),false,(252753/500000)⟩, ⟨areaIndex (0,3,7),false,(240327/500000)⟩, ⟨areaIndex (0,1,3),true,(755499/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 27,[35, 557, 20],⟨areaIndex (2,3,8),true,(364601/1000000)⟩⟩, .regular ⟨.polynomial 76,[531, 562, 18],⟨areaIndex (4,5,7),false,(2277/4000)⟩⟩,
   .regular ⟨.polynomial 77,[532, 26, 63],⟨areaIndex (2,4,8),false,(98413/200000)⟩⟩, .regular ⟨.polynomial 69,[564, 560, 28],⟨areaIndex (2,4,8),true,(78109/250000)⟩⟩,
   .regular ⟨.polynomial 82,[30, 24, 67],⟨areaIndex (3,5,7),true,(392801/1000000)⟩⟩, .regular ⟨.polynomial 28,[66, 30, 68],⟨areaIndex (4,5,7),true,(100147/250000)⟩⟩,
   .support 29 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [11, 39] ⟨areaIndex (1,2,3),true,(17689/125000)⟩, .support 78 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [48, 4] ⟨areaIndex (2,4,9),true,(166079/1000000)⟩,
   .regular ⟨.polynomial 83,[1],⟨areaIndex (1,2,5),true,(17689/125000)⟩⟩, .regular ⟨.polynomial 30,[10],⟨areaIndex (3,4,5),false,(66281/250000)⟩⟩,
   .regular ⟨.polynomial 31,[59],⟨areaIndex (2,3,4),false,(35421/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[556, 582, 19, 42, 556],⟨areaIndex (0,1,7),false,(429293/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(429293/1000000)⟩, ⟨areaIndex (2,3,4),false,(35421/125000)⟩, ⟨areaIndex (3,4,5),false,(66281/250000)⟩,
   ⟨areaIndex (1,2,5),true,(17689/125000)⟩, ⟨areaIndex (2,4,9),true,(166079/1000000)⟩, ⟨areaIndex (1,2,3),true,(17689/125000)⟩,
   ⟨areaIndex (4,5,7),true,(100147/250000)⟩, ⟨areaIndex (3,5,7),true,(392801/1000000)⟩, ⟨areaIndex (2,4,8),true,(78109/250000)⟩,
   ⟨areaIndex (2,4,8),false,(98413/200000)⟩, ⟨areaIndex (4,5,7),false,(2277/4000)⟩, ⟨areaIndex (2,3,8),true,(364601/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[557, 583, 20, 43, 605, 548],⟨areaIndex (1,5,7),false,(58849/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[558, 584, 21, 44, 64, 6],⟨areaIndex (2,3,7),true,(134157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[559, 17, 598, 37, 559],⟨areaIndex (0,1,8),false,(216899/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[560, 18, 599, 38, 604, 6, 512],⟨areaIndex (2,5,8),false,(1233/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[558, 32, 592, 47, 595, 29, 563],⟨areaIndex (5,7,8),true,(59021/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[558, 16, 601, 70, 556, 548],⟨areaIndex (2,8,9),false,(102271/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[559, 17, 602, 71, 600, 67, 572],⟨areaIndex (4,5,8),true,(157493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[559, 15, 41, 72, 26, 582, 571],⟨areaIndex (3,8,9),true,(44217/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[29, 40, 32, 591, 593, 583, 61],⟨areaIndex (2,7,9),true,(67381/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[518, 16, 38, 7, 518],⟨areaIndex (2,3,7),false,(295811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[519, 17, 39, 8, 519],⟨areaIndex (3,5,7),false,(110891/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[553, 17, 40, 584, 12, 13],⟨areaIndex (3,4,7),false,(21117/100000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(21117/100000)⟩, ⟨areaIndex (3,5,7),false,(110891/200000)⟩, ⟨areaIndex (2,3,7),false,(295811/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(67381/500000)⟩, ⟨areaIndex (3,8,9),true,(44217/200000)⟩, ⟨areaIndex (4,5,8),true,(157493/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(102271/200000)⟩, ⟨areaIndex (5,7,8),true,(59021/500000)⟩, ⟨areaIndex (2,5,8),false,(1233/3125)⟩,
   ⟨areaIndex (0,1,8),false,(216899/500000)⟩, ⟨areaIndex (2,3,7),true,(134157/1000000)⟩, ⟨areaIndex (1,5,7),false,(58849/125000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[6, 570, 3, 581, 613, 603, 60],⟨areaIndex (0,5,7),true,(101437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 8, 45, 51, 36, 618, 56],⟨areaIndex (0,1,8),true,(4477/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[26, 573, 6, 52, 34, 1, 602],⟨areaIndex (0,7,8),true,(63171/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[25, 10, 52, 8, 77, 616, 46],⟨areaIndex (0,2,8),true,(51563/200000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 585],⟨areaIndex (0,2,3),true,(45387/62500)⟩⟩, .regular ⟨.polynomial 34,[2, 586],⟨areaIndex (0,2,4),true,(45387/62500)⟩⟩,
   .regular ⟨.polynomial 37,[587, 13],⟨areaIndex (2,4,5),true,(179473/250000)⟩⟩, .regular ⟨.polynomial 0,[62, 39, 602],⟨areaIndex (0,1,3),true,(758011/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[577, 6, 616],⟨areaIndex (1,3,8),false,(500951/1000000)⟩⟩, .regular ⟨.polynomial 39,[617, 6, 53],⟨areaIndex (0,3,7),true,(89817/250000)⟩⟩,
   .regular ⟨.polynomial 40,[618, 49, 14],⟨areaIndex (0,3,9),true,(457001/1000000)⟩⟩, .regular ⟨.polynomial 41,[57, 8, 60],⟨areaIndex (0,4,7),true,(45541/125000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(45541/125000)⟩, ⟨areaIndex (0,3,9),true,(457001/1000000)⟩, ⟨areaIndex (0,3,7),true,(89817/250000)⟩,
   ⟨areaIndex (1,3,8),false,(500951/1000000)⟩, ⟨areaIndex (0,1,3),true,(758011/1000000)⟩, ⟨areaIndex (2,4,5),true,(179473/250000)⟩,
   ⟨areaIndex (0,2,4),true,(45387/62500)⟩, ⟨areaIndex (0,2,3),true,(45387/62500)⟩, ⟨areaIndex (0,2,8),true,(51563/200000)⟩,
   ⟨areaIndex (0,7,8),true,(63171/500000)⟩, ⟨areaIndex (0,1,8),true,(4477/15625)⟩, ⟨areaIndex (0,5,7),true,(101437/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 84,[607, 63, 31],⟨areaIndex (1,3,5),true,(821423/1000000)⟩⟩, .regular ⟨.polynomial 97,[23, 54, 32],⟨areaIndex (2,3,5),true,(372673/500000)⟩⟩,
   .regular ⟨.polynomial 43,[24, 595, 58],⟨areaIndex (2,3,8),true,(367083/1000000)⟩⟩, .regular ⟨.polynomial 44,[56, 18, 57],⟨areaIndex (2,5,9),true,(470149/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[597, 19, 586],⟨areaIndex (2,8,9),true,(160381/500000)⟩⟩, .regular ⟨.polynomial 46,[67, 61, 24],⟨areaIndex (3,5,7),true,(394061/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[68, 22, 589],⟨areaIndex (3,5,9),true,(225089/500000)⟩⟩, .regular ⟨.polynomial 48,[24, 68, 26],⟨areaIndex (4,5,7),true,(401971/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[12, 626, 637, 78, 588],⟨areaIndex (0,3,5),true,(95933/1000000)⟩⟩, .regular ⟨.polynomial 49,[638, 60, 66, 624, 30],⟨areaIndex (0,5,9),true,(145327/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[17, 617, 12, 39, 591],⟨areaIndex (2,3,7),true,(26889/200000)⟩⟩, .regular ⟨.polynomial 89,[15, 601, 2, 51, 583],⟨areaIndex (0,3,4),true,(26149/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(26149/250000)⟩, ⟨areaIndex (2,3,7),true,(26889/200000)⟩, ⟨areaIndex (0,5,9),true,(145327/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(95933/1000000)⟩, ⟨areaIndex (4,5,7),true,(401971/1000000)⟩, ⟨areaIndex (3,5,9),true,(225089/500000)⟩,
   ⟨areaIndex (3,5,7),true,(394061/1000000)⟩, ⟨areaIndex (2,8,9),true,(160381/500000)⟩, ⟨areaIndex (2,5,9),true,(470149/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(367083/1000000)⟩, ⟨areaIndex (2,3,5),true,(372673/500000)⟩, ⟨areaIndex (1,3,5),true,(821423/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 79,[593, 24, 0, 619, 14],⟨areaIndex (1,3,4),false,(490451/1000000)⟩⟩, .regular ⟨.polynomial 85,[42, 601, 53, 612, 38],⟨areaIndex (1,3,9),true,(158003/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[643, 604, 632, 13, 584],⟨areaIndex (0,3,5),true,(96567/1000000)⟩⟩, .regular ⟨.polynomial 99,[39, 29, 70, 622, 17],⟨areaIndex (1,2,7),false,(297827/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[18, 621, 16, 623, 28],⟨areaIndex (0,1,7),true,(159337/500000)⟩⟩, .regular ⟨.polynomial 91,[624, 614, 622, 6, 29],⟨areaIndex (1,2,7),true,(100167/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[625, 10, 623, 12, 30],⟨areaIndex (1,5,7),true,(14023/40000)⟩⟩, .regular ⟨.polynomial 51,[626, 11, 624, 13, 42],⟨areaIndex (3,4,7),true,(157247/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[43, 32, 627, 12, 14],⟨areaIndex (1,4,7),false,(78711/500000)⟩⟩, .regular ⟨.polynomial 90,[641, 70, 636, 60, 42],⟨areaIndex (3,5,8),true,(70843/500000)⟩⟩,
   .regular ⟨.polynomial 100,[19, 41, 615, 0, 42],⟨areaIndex (3,7,8),true,(143217/1000000)⟩⟩, .regular ⟨.polynomial 93,[55, 42, 616, 40, 43],⟨areaIndex (4,7,8),true,(65297/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(65297/500000)⟩, ⟨areaIndex (3,7,8),true,(143217/1000000)⟩, ⟨areaIndex (3,5,8),true,(70843/500000)⟩,
   ⟨areaIndex (1,4,7),false,(78711/500000)⟩, ⟨areaIndex (3,4,7),true,(157247/1000000)⟩, ⟨areaIndex (1,5,7),true,(14023/40000)⟩,
   ⟨areaIndex (1,2,7),true,(100167/1000000)⟩, ⟨areaIndex (0,1,7),true,(159337/500000)⟩, ⟨areaIndex (1,2,7),false,(297827/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(96567/1000000)⟩, ⟨areaIndex (1,3,9),true,(158003/1000000)⟩, ⟨areaIndex (1,3,4),false,(490451/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 71,[77, 644, 43, 31, 617, 9, 70],⟨areaIndex (2,5,8),true,(119641/500000)⟩⟩, .regular ⟨.polynomial 101,[65, 640, 615, 35, 63, 645, 597],⟨areaIndex (0,4,8),true,(112329/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[66, 35, 631, 646, 633, 0, 38],⟨areaIndex (0,1,8),true,(1469/5000)⟩⟩, .regular ⟨.polynomial 102,[617, 36, 19, 647, 7, 642, 40],⟨areaIndex (0,4,8),true,(11499/100000)⟩⟩,
   .regular ⟨.polynomial 72,[68, 640, 633, 29, 635, 70, 40],⟨areaIndex (0,1,9),true,(111457/200000)⟩⟩, .regular ⟨.polynomial 15,[622, 33, 38, 58, 37, 636, 32],⟨areaIndex (0,2,7),true,(112137/500000)⟩⟩,
   .regular ⟨.polynomial 86,[41, 16, 642, 29, 20, 637, 611],⟨areaIndex (5,7,9),true,(24063/200000)⟩⟩, .regular ⟨.polynomial 16,[50, 60, 624, 30, 6, 638, 34],⟨areaIndex (2,5,7),true,(230261/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[37, 639, 30, 637, 58, 16, 55],⟨areaIndex (2,3,4),true,(121327/1000000)⟩⟩, .regular ⟨.polynomial 57,[26, 15, 29, 640, 632, 14, 566],⟨areaIndex (1,7,9),true,(13387/100000)⟩⟩,
   .regular ⟨.polynomial 80,[649, 62, 617, 40, 24, 66, 600],⟨areaIndex (0,8,9),true,(36447/250000)⟩⟩, .regular ⟨.polynomial 59,[28, 67, 31, 624, 634, 52, 568],⟨areaIndex (4,8,9),true,(219429/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(219429/1000000)⟩, ⟨areaIndex (0,8,9),true,(36447/250000)⟩, ⟨areaIndex (1,7,9),true,(13387/100000)⟩,
   ⟨areaIndex (2,3,4),true,(121327/1000000)⟩, ⟨areaIndex (2,5,7),true,(230261/1000000)⟩, ⟨areaIndex (5,7,9),true,(24063/200000)⟩,
   ⟨areaIndex (0,2,7),true,(112137/500000)⟩, ⟨areaIndex (0,1,9),true,(111457/200000)⟩, ⟨areaIndex (0,4,8),true,(11499/100000)⟩,
   ⟨areaIndex (0,1,8),true,(1469/5000)⟩, ⟨areaIndex (0,4,8),true,(112329/1000000)⟩, ⟨areaIndex (2,5,8),true,(119641/500000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 104,[43, 55, 33, 47, 656, 4, 49],⟨areaIndex (0,2,8),true,(8137/31250)⟩⟩, .regular ⟨.polynomial 60,[77, 56, 642, 15, 644, 54, 49],⟨areaIndex (1,5,8),true,(80443/250000)⟩⟩,
   .regular ⟨.polynomial 87,[67, 57, 37, 631, 65, 15, 571],⟨areaIndex (1,7,8),true,(124987/1000000)⟩⟩, .regular ⟨.polynomial 63,[22, 41, 646],⟨areaIndex (0,1,3),true,(385471/500000)⟩⟩,
   .regular ⟨.polynomial 63,[621, 23, 647],⟨areaIndex (0,3,7),false,(93761/200000)⟩⟩, .regular ⟨.polynomial 64,[622, 14, 661],⟨areaIndex (1,3,8),false,(493679/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[662, 51, 19],⟨areaIndex (0,3,7),true,(362559/1000000)⟩⟩, .regular ⟨.polynomial 25,[663, 8, 59],⟨areaIndex (0,3,9),true,(459873/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[16, 9, 8],⟨areaIndex (0,4,9),true,(480207/1000000)⟩⟩, .regular ⟨.polynomial 92,[27, 650, 642],⟨areaIndex (1,2,4),true,(286167/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[653, 651, 26],⟨areaIndex (1,3,4),true,(343247/1000000)⟩⟩, .regular ⟨.polynomial 68,[654, 8, 24],⟨areaIndex (1,3,8),true,(90301/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(90301/250000)⟩, ⟨areaIndex (1,3,4),true,(343247/1000000)⟩, ⟨areaIndex (1,2,4),true,(286167/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(480207/1000000)⟩, ⟨areaIndex (0,3,9),true,(459873/1000000)⟩, ⟨areaIndex (0,3,7),true,(362559/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(493679/1000000)⟩, ⟨areaIndex (0,3,7),false,(93761/200000)⟩, ⟨areaIndex (0,1,3),true,(385471/500000)⟩,
   ⟨areaIndex (1,7,8),true,(124987/1000000)⟩, ⟨areaIndex (1,5,8),true,(80443/250000)⟩, ⟨areaIndex (0,2,8),true,(8137/31250)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 94,[27, 29, 40],⟨areaIndex (1,4,5),true,(148781/250000)⟩⟩, .regular ⟨.polynomial 95,[38, 17, 43],⟨areaIndex (2,3,5),true,(758767/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[583, 617, 46],⟨areaIndex (3,5,9),false,(782429/1000000)⟩⟩, .regular ⟨.polynomial 27,[40, 644, 28],⟨areaIndex (2,3,8),true,(185331/500000)⟩⟩,
   .regular ⟨.polynomial 76,[649, 20, 44],⟨areaIndex (2,4,5),true,(45327/62500)⟩⟩, .regular ⟨.polynomial 77,[619, 28, 70],⟨areaIndex (2,4,8),false,(483863/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[651, 647, 30],⟨areaIndex (2,4,8),true,(158297/500000)⟩⟩, .regular ⟨.polynomial 82,[33, 32, 74],⟨areaIndex (3,5,7),true,(80589/200000)⟩⟩,
   .regular ⟨.polynomial 28,[73, 32, 75],⟨areaIndex (4,5,7),true,(406129/1000000)⟩⟩, .support 29 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [11, 44] ⟨areaIndex (1,2,3),true,(148971/1000000)⟩,
   .support 78 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [53, 4] ⟨areaIndex (2,4,9),true,(84523/500000)⟩, .regular ⟨.polynomial 83,[1],⟨areaIndex (1,2,5),true,(148971/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(148971/1000000)⟩, ⟨areaIndex (2,4,9),true,(84523/500000)⟩, ⟨areaIndex (1,2,3),true,(148971/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(406129/1000000)⟩, ⟨areaIndex (3,5,7),true,(80589/200000)⟩, ⟨areaIndex (2,4,8),true,(158297/500000)⟩,
   ⟨areaIndex (2,4,8),false,(483863/1000000)⟩, ⟨areaIndex (2,4,5),true,(45327/62500)⟩, ⟨areaIndex (2,3,8),true,(185331/500000)⟩,
   ⟨areaIndex (3,5,9),false,(782429/1000000)⟩, ⟨areaIndex (2,3,5),true,(758767/1000000)⟩, ⟨areaIndex (1,4,5),true,(148781/250000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 30,[10],⟨areaIndex (3,4,5),false,(241233/1000000)⟩⟩, .regular ⟨.polynomial 31,[28],⟨areaIndex (2,4,5),false,(878673/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9],⟨areaIndex (2,3,4),false,(17173/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[644, 670, 20, 46, 644],⟨areaIndex (0,1,7),false,(10623/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[645, 671, 21, 47, 693, 636],⟨areaIndex (1,5,7),false,(58237/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[646, 672, 22, 48, 72, 7],⟨areaIndex (2,3,7),true,(69023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[647, 18, 686, 39, 647],⟨areaIndex (0,1,8),false,(17051/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[648, 19, 687, 40, 692, 7, 600],⟨areaIndex (2,5,8),false,(96307/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[646, 34, 680, 51, 683, 30, 651],⟨areaIndex (5,7,8),true,(1871/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,9, true⟩,[646, 17, 689, 32, 647, 678, 640],⟨areaIndex (1,8,9),false,(166077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[647, 18, 690, 33, 688, 17, 660],⟨areaIndex (4,5,8),true,(79191/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[647, 16, 43, 34, 27, 670, 659],⟨areaIndex (3,8,9),true,(56223/250000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(56223/250000)⟩, ⟨areaIndex (4,5,8),true,(79191/500000)⟩, ⟨areaIndex (1,8,9),false,(166077/250000)⟩,
   ⟨areaIndex (5,7,8),true,(1871/15625)⟩, ⟨areaIndex (2,5,8),false,(96307/250000)⟩, ⟨areaIndex (0,1,8),false,(17051/40000)⟩,
   ⟨areaIndex (2,3,7),true,(69023/500000)⟩, ⟨areaIndex (1,5,7),false,(58237/125000)⟩, ⟨areaIndex (0,1,7),false,(10623/25000)⟩,
   ⟨areaIndex (2,3,4),false,(17173/62500)⟩, ⟨areaIndex (2,4,5),false,(878673/1000000)⟩, ⟨areaIndex (3,4,5),false,(241233/1000000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[30, 49, 33, 679, 681, 671, 67],⟨areaIndex (2,7,9),true,(67953/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[3, 655, 39, 34, 702, 688, 63],⟨areaIndex (0,5,7),true,(20569/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[607, 18, 42, 8, 607],⟨areaIndex (2,3,7),false,(136897/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[608, 19, 43, 9, 608],⟨areaIndex (3,5,7),false,(538693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 19, 44, 673, 13, 15],⟨areaIndex (3,4,7),false,(39843/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 8, 54, 55, 37, 706, 60],⟨areaIndex (0,1,8),true,(303053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 9, 55, 56, 85, 703, 48],⟨areaIndex (0,2,8),true,(268277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[28, 662, 7, 57, 36, 5, 691],⟨areaIndex (0,7,8),true,(127869/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 673],⟨areaIndex (0,2,4),true,(727719/1000000)⟩⟩, .regular ⟨.polynomial 0,[64, 38, 688],⟨areaIndex (0,1,3),true,(774233/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[663, 4, 702],⟨areaIndex (1,3,8),false,(242213/500000)⟩⟩, .regular ⟨.polynomial 105,[4, 703, 31],⟨areaIndex (0,2,3),true,(731939/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(731939/1000000)⟩, ⟨areaIndex (1,3,8),false,(242213/500000)⟩, ⟨areaIndex (0,1,3),true,(774233/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(727719/1000000)⟩, ⟨areaIndex (0,7,8),true,(127869/1000000)⟩, ⟨areaIndex (0,2,8),true,(268277/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(303053/1000000)⟩, ⟨areaIndex (3,4,7),false,(39843/200000)⟩, ⟨areaIndex (3,5,7),false,(538693/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(136897/500000)⟩, ⟨areaIndex (0,5,7),true,(20569/200000)⟩, ⟨areaIndex (2,7,9),true,(67953/500000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 39,[704, 4, 61],⟨areaIndex (0,3,7),true,(182043/500000)⟩⟩, .regular ⟨.polynomial 40,[705, 50, 13],⟨areaIndex (0,3,9),true,(1449/3125)⟩⟩,
   .regular ⟨.polynomial 41,[58, 6, 62],⟨areaIndex (0,4,7),true,(373453/1000000)⟩⟩, .regular ⟨.polynomial 84,[694, 68, 31],⟨areaIndex (1,3,5),true,(21163/25000)⟩⟩,
   .regular ⟨.polynomial 97,[22, 56, 32],⟨areaIndex (2,3,5),true,(192813/250000)⟩⟩, .regular ⟨.polynomial 43,[23, 682, 66],⟨areaIndex (2,3,8),true,(374263/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[687, 58, 33],⟨areaIndex (2,4,5),true,(72939/100000)⟩⟩, .regular ⟨.polynomial 44,[59, 18, 60],⟨areaIndex (2,5,9),true,(243241/500000)⟩⟩,
   .regular ⟨.polynomial 45,[685, 19, 674],⟨areaIndex (2,8,9),true,(160953/500000)⟩⟩, .regular ⟨.polynomial 46,[71, 70, 24],⟨areaIndex (3,5,7),true,(404647/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[72, 22, 677],⟨areaIndex (3,5,9),true,(229789/500000)⟩⟩, .regular ⟨.polynomial 48,[24, 71, 26],⟨areaIndex (4,5,7),true,(5109/12500)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(5109/12500)⟩, ⟨areaIndex (3,5,9),true,(229789/500000)⟩, ⟨areaIndex (3,5,7),true,(404647/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(160953/500000)⟩, ⟨areaIndex (2,5,9),true,(243241/500000)⟩, ⟨areaIndex (2,4,5),true,(72939/100000)⟩,
   ⟨areaIndex (2,3,8),true,(374263/1000000)⟩, ⟨areaIndex (2,3,5),true,(192813/250000)⟩, ⟨areaIndex (1,3,5),true,(21163/25000)⟩,
   ⟨areaIndex (0,4,7),true,(373453/1000000)⟩, ⟨areaIndex (0,3,9),true,(1449/3125)⟩, ⟨areaIndex (0,3,7),true,(182043/500000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 88,[14, 714, 725, 84, 676],⟨areaIndex (0,3,5),true,(19581/200000)⟩⟩, .regular ⟨.polynomial 49,[726, 62, 68, 712, 30],⟨areaIndex (0,5,9),true,(38347/250000)⟩⟩,
   .regular ⟨.polynomial 6,[14, 705, 13, 40, 679],⟨areaIndex (2,3,7),true,(138911/1000000)⟩⟩, .regular ⟨.polynomial 89,[17, 689, 2, 52, 671],⟨areaIndex (0,3,4),true,(1674/15625)⟩⟩,
   .regular ⟨.polynomial 79,[681, 23, 0, 707, 15],⟨areaIndex (1,3,4),false,(454401/1000000)⟩⟩, .regular ⟨.polynomial 98,[730, 691, 719, 13, 671],⟨areaIndex (0,3,5),true,(49609/500000)⟩⟩,
   .regular ⟨.polynomial 99,[38, 27, 72, 709, 17],⟨areaIndex (1,2,7),false,(52451/200000)⟩⟩, .regular ⟨.polynomial 10,[18, 708, 16, 710, 26],⟨areaIndex (0,1,7),true,(344307/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[711, 701, 709, 5, 27],⟨areaIndex (1,2,7),true,(108263/1000000)⟩⟩, .regular ⟨.polynomial 106,[0, 11, 712, 73, 40],⟨areaIndex (2,3,7),true,(139993/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[713, 10, 711, 12, 29],⟨areaIndex (1,5,7),true,(189853/500000)⟩⟩, .regular ⟨.polynomial 51,[714, 11, 712, 13, 42],⟨areaIndex (3,4,7),true,(4059/25000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(4059/25000)⟩, ⟨areaIndex (1,5,7),true,(189853/500000)⟩, ⟨areaIndex (2,3,7),true,(139993/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(108263/1000000)⟩, ⟨areaIndex (0,1,7),true,(344307/1000000)⟩, ⟨areaIndex (1,2,7),false,(52451/200000)⟩,
   ⟨areaIndex (0,3,5),true,(49609/500000)⟩, ⟨areaIndex (1,3,4),false,(454401/1000000)⟩, ⟨areaIndex (0,3,4),true,(1674/15625)⟩,
   ⟨areaIndex (2,3,7),true,(138911/1000000)⟩, ⟨areaIndex (0,5,9),true,(38347/250000)⟩, ⟨areaIndex (0,3,5),true,(19581/200000)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 51,[43, 31, 715, 12, 14],⟨areaIndex (1,4,7),false,(135433/1000000)⟩⟩, .regular ⟨.polynomial 90,[729, 71, 724, 61, 42],⟨areaIndex (3,5,8),true,(37251/250000)⟩⟩,
   .regular ⟨.polynomial 100,[20, 41, 703, 0, 42],⟨areaIndex (3,7,8),true,(152307/1000000)⟩⟩, .regular ⟨.polynomial 93,[56, 42, 704, 40, 43],⟨areaIndex (4,7,8),true,(27329/200000)⟩⟩,
   .regular ⟨.polynomial 71,[80, 732, 43, 28, 705, 10, 71],⟨areaIndex (2,5,8),true,(50463/200000)⟩⟩, .regular ⟨.polynomial 101,[66, 728, 703, 35, 64, 733, 685],⟨areaIndex (0,4,8),true,(58561/500000)⟩⟩,
   .regular ⟨.polynomial 53,[67, 34, 719, 734, 721, 0, 37],⟨areaIndex (0,1,8),true,(318409/1000000)⟩⟩, .regular ⟨.polynomial 72,[68, 727, 720, 29, 722, 70, 38],⟨areaIndex (0,1,9),true,(4807/8000)⟩⟩,
   .regular ⟨.polynomial 15,[709, 34, 36, 58, 37, 723, 33],⟨areaIndex (0,2,7),true,(239463/1000000)⟩⟩, .regular ⟨.polynomial 16,[48, 59, 710, 29, 4, 724, 34],⟨areaIndex (2,5,7),true,(247777/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[27, 725, 29, 723, 57, 15, 53],⟨areaIndex (2,3,4),true,(2047/12500)⟩⟩, .regular ⟨.polynomial 57,[24, 14, 27, 726, 718, 12, 652],⟨areaIndex (1,7,9),true,(17959/125000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(17959/125000)⟩, ⟨areaIndex (2,3,4),true,(2047/12500)⟩, ⟨areaIndex (2,5,7),true,(247777/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(239463/1000000)⟩, ⟨areaIndex (0,1,9),true,(4807/8000)⟩, ⟨areaIndex (0,1,8),true,(318409/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(58561/500000)⟩, ⟨areaIndex (2,5,8),true,(50463/200000)⟩, ⟨areaIndex (4,7,8),true,(27329/200000)⟩,
   ⟨areaIndex (3,7,8),true,(152307/1000000)⟩, ⟨areaIndex (3,5,8),true,(37251/250000)⟩, ⟨areaIndex (1,4,7),false,(135433/1000000)⟩] ++ state55

theorem steps56_checked : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 80,[735, 61, 703, 39, 22, 65, 58],⟨areaIndex (0,8,9),true,(150181/1000000)⟩⟩, .regular ⟨.polynomial 58,[26, 718, 29, 13, 720, 25, 654],⟨areaIndex (4,7,9),true,(35223/200000)⟩⟩,
   .regular ⟨.polynomial 104,[38, 53, 32, 48, 742, 4, 46],⟨areaIndex (0,2,8),true,(4327/15625)⟩⟩, .regular ⟨.polynomial 60,[76, 54, 728, 13, 730, 52, 46],⟨areaIndex (1,5,8),true,(43727/125000)⟩⟩,
   .regular ⟨.polynomial 87,[66, 55, 36, 717, 64, 13, 657],⟨areaIndex (1,7,8),true,(131481/1000000)⟩⟩, .regular ⟨.polynomial 107,[754, 707, 1, 737, 740, 5, 58],⟨areaIndex (5,7,9),true,(127953/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[22, 41, 733],⟨areaIndex (0,1,3),true,(801393/1000000)⟩⟩, .regular ⟨.polynomial 63,[708, 23, 734],⟨areaIndex (0,3,7),false,(110793/250000)⟩⟩,
   .regular ⟨.polynomial 64,[709, 13, 748],⟨areaIndex (1,3,8),false,(46907/100000)⟩⟩, .regular ⟨.polynomial 108,[25, 42, 20],⟨areaIndex (0,1,4),true,(582327/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[7, 750, 40],⟨areaIndex (0,2,3),true,(744191/1000000)⟩⟩, .regular ⟨.polynomial 24,[14, 743, 58],⟨areaIndex (0,2,9),true,(468369/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(468369/1000000)⟩, ⟨areaIndex (0,2,3),true,(744191/1000000)⟩, ⟨areaIndex (0,1,4),true,(582327/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(46907/100000)⟩, ⟨areaIndex (0,3,7),false,(110793/250000)⟩, ⟨areaIndex (0,1,3),true,(801393/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(127953/1000000)⟩, ⟨areaIndex (1,7,8),true,(131481/1000000)⟩, ⟨areaIndex (1,5,8),true,(43727/125000)⟩,
   ⟨areaIndex (0,2,8),true,(4327/15625)⟩, ⟨areaIndex (4,7,9),true,(35223/200000)⟩, ⟨areaIndex (0,8,9),true,(150181/1000000)⟩] ++ state56

theorem steps57_checked : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 66,[752, 52, 21],⟨areaIndex (0,3,7),true,(46647/125000)⟩⟩, .regular ⟨.polynomial 25,[753, 12, 61],⟨areaIndex (0,3,9),true,(468073/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[29, 739, 731],⟨areaIndex (1,2,4),true,(294263/1000000)⟩⟩, .regular ⟨.polynomial 26,[742, 740, 27],⟨areaIndex (1,3,4),true,(8709/25000)⟩⟩,
   .regular ⟨.polynomial 81,[743, 29, 42],⟨areaIndex (1,3,5),true,(877353/1000000)⟩⟩, .regular ⟨.polynomial 68,[744, 12, 26],⟨areaIndex (1,3,8),true,(94197/250000)⟩⟩,
   .regular ⟨.polynomial 94,[29, 31, 42],⟨areaIndex (1,4,5),true,(652993/1000000)⟩⟩, .regular ⟨.polynomial 110,[744, 19, 17],⟨areaIndex (1,4,9),true,(412787/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[33, 20, 14],⟨areaIndex (1,5,9),true,(651331/1000000)⟩⟩, .regular ⟨.polynomial 95,[35, 23, 47],⟨areaIndex (2,3,5),true,(792417/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[36, 735, 31],⟨areaIndex (2,3,8),true,(3853/10000)⟩⟩, .regular ⟨.polynomial 76,[740, 25, 47],⟨areaIndex (2,4,5),true,(749497/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(749497/1000000)⟩, ⟨areaIndex (2,3,8),true,(3853/10000)⟩, ⟨areaIndex (2,3,5),true,(792417/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(651331/1000000)⟩, ⟨areaIndex (1,4,9),true,(412787/1000000)⟩, ⟨areaIndex (1,4,5),true,(652993/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(94197/250000)⟩, ⟨areaIndex (1,3,5),true,(877353/1000000)⟩, ⟨areaIndex (1,3,4),true,(8709/25000)⟩,
   ⟨areaIndex (1,2,4),true,(294263/1000000)⟩, ⟨areaIndex (0,3,9),true,(468073/1000000)⟩, ⟨areaIndex (0,3,7),true,(46647/125000)⟩] ++ state57

theorem steps58_checked : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 69,[741, 737, 32],⟨areaIndex (2,4,8),true,(64529/200000)⟩⟩, .regular ⟨.polynomial 112,[27, 72, 19],⟨areaIndex (2,5,9),true,(127909/250000)⟩⟩,
   .regular ⟨.polynomial 82,[36, 35, 77],⟨areaIndex (3,5,7),true,(84211/200000)⟩⟩, .regular ⟨.polynomial 113,[37, 75, 730],⟨areaIndex (3,5,9),true,(29181/62500)⟩⟩,
   .regular ⟨.polynomial 28,[77, 36, 79],⟨areaIndex (4,5,7),true,(414771/1000000)⟩⟩, .support 29 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [14, 48] ⟨areaIndex (1,2,3),true,(32711/200000)⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (3,4,5),false,(207583/1000000)⟩⟩, .regular ⟨.polynomial 31,[32],⟨areaIndex (2,4,5),false,(10453/12500)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (2,3,4),false,(250503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[734, 760, 20, 49, 734],⟨areaIndex (0,1,7),false,(414303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[735, 761, 21, 50, 23, 4],⟨areaIndex (2,3,7),true,(36981/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[736, 17, 775, 40, 736],⟨areaIndex (0,1,8),false,(410691/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(410691/1000000)⟩, ⟨areaIndex (2,3,7),true,(36981/250000)⟩, ⟨areaIndex (0,1,7),false,(414303/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(250503/1000000)⟩, ⟨areaIndex (2,4,5),false,(10453/12500)⟩, ⟨areaIndex (3,4,5),false,(207583/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(32711/200000)⟩, ⟨areaIndex (4,5,7),true,(414771/1000000)⟩, ⟨areaIndex (3,5,9),true,(29181/62500)⟩,
   ⟨areaIndex (3,5,7),true,(84211/200000)⟩, ⟨areaIndex (2,5,9),true,(127909/250000)⟩, ⟨areaIndex (2,4,8),true,(64529/200000)⟩] ++ state58

theorem steps59_checked : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[734, 36, 768, 52, 771, 32, 739],⟨areaIndex (5,7,8),true,(61511/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[734, 14, 777, 34, 775, 13, 747],⟨areaIndex (4,5,8),true,(40223/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,7, true⟩,[30, 47, 78, 778, 4, 765],⟨areaIndex (1,7,8),false,(180989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,8, false⟩,[731, 12, 52, 766, 3, 779, 774],⟨areaIndex (0,7,8),false,(3383/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[31, 49, 35, 767, 769, 759, 67],⟨areaIndex (2,7,9),true,(138383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 12, 43, 758, 8, 10],⟨areaIndex (3,4,7),false,(171507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 13, 44, 759, 695, 752],⟨areaIndex (3,5,7),false,(63729/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[11, 14, 45, 760, 11],⟨areaIndex (4,5,7),false,(495463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 7, 53, 54, 37, 793, 60],⟨areaIndex (0,1,8),true,(337381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[1, 8, 53, 7, 21, 47],⟨areaIndex (2,5,8),true,(133279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[2, 9, 54, 8, 2],⟨areaIndex (4,5,8),false,(58949/250000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(58949/250000)⟩, ⟨areaIndex (2,5,8),true,(133279/500000)⟩, ⟨areaIndex (0,1,8),true,(337381/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(495463/1000000)⟩, ⟨areaIndex (3,5,7),false,(63729/125000)⟩, ⟨areaIndex (3,4,7),false,(171507/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(138383/1000000)⟩, ⟨areaIndex (0,7,8),false,(3383/20000)⟩, ⟨areaIndex (1,7,8),false,(180989/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(40223/250000)⟩, ⟨areaIndex (5,7,8),true,(61511/500000)⟩] ++ state59

theorem steps60_checked : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(801393/1000000)⟩, ⟨areaIndex (0,1,4),true,(582327/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(344307/1000000)⟩, ⟨areaIndex (0,1,8),true,(337381/1000000)⟩, ⟨areaIndex (0,1,9),true,(4807/8000)⟩,
   ⟨areaIndex (0,2,3),true,(744191/1000000)⟩, ⟨areaIndex (0,2,4),true,(727719/1000000)⟩, ⟨areaIndex (0,2,9),true,(468369/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(468073/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(3383/20000)⟩, ⟨areaIndex (1,2,4),true,(294263/1000000)⟩, ⟨areaIndex (1,2,7),true,(108263/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(8709/25000)⟩, ⟨areaIndex (1,3,5),true,(877353/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(94197/250000)⟩, ⟨areaIndex (1,4,5),true,(652993/1000000)⟩, ⟨areaIndex (1,4,9),true,(412787/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(43727/125000)⟩, ⟨areaIndex (1,5,9),true,(651331/1000000)⟩, ⟨areaIndex (1,7,8),false,(180989/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(17959/125000)⟩, ⟨areaIndex (2,3,4),false,(250503/1000000)⟩, ⟨areaIndex (2,3,7),true,(36981/250000)⟩,
   ⟨areaIndex (2,3,8),true,(3853/10000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(749497/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(64529/200000)⟩, ⟨areaIndex (2,5,7),true,(247777/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(133279/500000)⟩, ⟨areaIndex (2,5,9),true,(127909/250000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(138383/1000000)⟩, ⟨areaIndex (2,8,9),true,(160953/500000)⟩, ⟨areaIndex (3,4,5),false,(207583/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(4059/25000)⟩, ⟨areaIndex (3,4,7),false,(171507/1000000)⟩, ⟨areaIndex (3,5,9),true,(29181/62500)⟩,
   ⟨areaIndex (4,5,7),true,(414771/1000000)⟩, ⟨areaIndex (4,5,7),false,(495463/1000000)⟩, ⟨areaIndex (4,5,8),true,(40223/250000)⟩,
   ⟨areaIndex (4,5,8),false,(58949/250000)⟩, ⟨areaIndex (4,7,9),true,(35223/200000)⟩]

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
  have hsub : exported.all (state60.contains) = true := by decide +kernel
  intro e he
  exact hb61 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpppmmStage0
