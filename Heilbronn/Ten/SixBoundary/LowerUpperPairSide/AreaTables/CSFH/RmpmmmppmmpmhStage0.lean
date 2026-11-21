module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmmppmmpmH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmhStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(621449/1000000)), ((21139/200000),(201211/500000)), ((123173/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((458097/1000000),(810499/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((208749/500000),(881851/1000000)), ((11539/62500),(340977/500000)), ((39739/200000),(758073/1000000)), ((53647/125000),(444261/500000)), ((159939/200000),(1)), ((119863/1000000),(297513/500000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (6,7,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (1,4,6) true, Bracket.fact (1,6,7) false,
   Bracket.fact (1,6,8) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(100059068749/125000000000)⟩, ⟨areaIndex (2,4,9),false,(52789292447/100000000000)⟩, ⟨areaIndex (2,3,4),false,(107737133/200000000)⟩,
   ⟨areaIndex (1,4,9),false,(426032519537/500000000000)⟩, ⟨areaIndex (1,2,9),false,(115417490733/250000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(328705577397/500000000000)⟩,
   ⟨areaIndex (0,2,4),false,(436528688843/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,6,7),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(458097/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(159636054261/500000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(94238594369/200000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(73967480463/500000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (100059068749/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (52789292447/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (107737133/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (426032519537/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (115417490733/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (328705577397/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (436528688843/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (458097/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (159636054261/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (94238594369/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (73967480463/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨7,2,3,4,6⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,1,4,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 0 5 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 7 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 4 1 7 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 9 0 1 3 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 5 9 2 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 9 1 2 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,4,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,7,8,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,4,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (1,7,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,6,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (1,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,2,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,8,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,4,6) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,3,4,6,7⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,3,6) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 1 6 0 2 4 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 5 6 0 2 4 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 4 5 6 8 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (4,6,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨9,1,3,4,6⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 40, 15],⟨areaIndex (1,8,9),false,(333033/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 35, 32],⟨areaIndex (3,4,7),false,(176343/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 33, 28],⟨areaIndex (4,7,9),false,(341893/1000000)⟩⟩, .regular ⟨.polynomial 3,[65, 42, 63, 49, 8],⟨areaIndex (0,1,9),true,(100917/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 34, 44, 37, 9],⟨areaIndex (4,5,8),true,(46589/500000)⟩⟩, .regular ⟨.polynomial 5,[45, 34, 44, 35, 10],⟨areaIndex (4,8,9),true,(116627/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 37, 47, 40, 4],⟨areaIndex (1,2,7),true,(24523/250000)⟩⟩, .regular ⟨.polynomial 7,[41, 25, 38, 28, 5],⟨areaIndex (2,6,7),true,(24523/250000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 18, 46, 2, 7],⟨areaIndex (4,7,9),true,(3537/31250)⟩⟩, .regular ⟨.polynomial 9,[21, 65, 59, 42, 60, 40, 10],⟨areaIndex (0,5,7),true,(106433/500000)⟩⟩,
   .regular ⟨.polynomial 10,[20, 66, 59, 41, 60, 40, 11],⟨areaIndex (0,7,8),true,(148547/1000000)⟩⟩, .regular ⟨.polynomial 11,[21, 59, 48, 42, 49, 41, 12],⟨areaIndex (1,7,8),true,(1792/15625)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(1792/15625)⟩, ⟨areaIndex (0,7,8),true,(148547/1000000)⟩, ⟨areaIndex (0,5,7),true,(106433/500000)⟩,
   ⟨areaIndex (4,7,9),true,(3537/31250)⟩, ⟨areaIndex (2,6,7),true,(24523/250000)⟩, ⟨areaIndex (1,2,7),true,(24523/250000)⟩,
   ⟨areaIndex (4,8,9),true,(116627/1000000)⟩, ⟨areaIndex (4,5,8),true,(46589/500000)⟩, ⟨areaIndex (0,1,9),true,(100917/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(341893/1000000)⟩, ⟨areaIndex (3,4,7),false,(176343/500000)⟩, ⟨areaIndex (1,8,9),false,(333033/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[73, 6, 67, 51, 69, 36, 19],⟨areaIndex (1,3,8),true,(105851/1000000)⟩⟩, .regular ⟨.polynomial 13,[49, 25, 44, 35, 47, 32, 13],⟨areaIndex (3,4,7),true,(97243/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 24, 44, 52, 54, 40, 11],⟨areaIndex (1,2,8),true,(63243/500000)⟩⟩, .regular ⟨.polynomial 15,[69, 4, 31],⟨areaIndex (0,4,7),true,(334547/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 66, 28],⟨areaIndex (0,5,9),true,(199433/500000)⟩⟩, .regular ⟨.polynomial 17,[6, 67, 27],⟨areaIndex (0,8,9),true,(334547/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 63, 52],⟨areaIndex (1,2,3),true,(71023/250000)⟩⟩, .regular ⟨.polynomial 19,[4, 59, 49],⟨areaIndex (1,2,4),true,(156243/500000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 60, 45],⟨areaIndex (1,3,4),true,(291851/1000000)⟩⟩, .regular ⟨.polynomial 21,[61, 9, 37],⟨areaIndex (1,4,7),true,(18793/62500)⟩⟩,
   .regular ⟨.polynomial 22,[10, 60, 32],⟨areaIndex (1,8,9),true,(18793/62500)⟩⟩, .regular ⟨.polynomial 23,[57, 54, 9],⟨areaIndex (2,3,4),true,(283243/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(283243/1000000)⟩, ⟨areaIndex (1,8,9),true,(18793/62500)⟩, ⟨areaIndex (1,4,7),true,(18793/62500)⟩,
   ⟨areaIndex (1,3,4),true,(291851/1000000)⟩, ⟨areaIndex (1,2,4),true,(156243/500000)⟩, ⟨areaIndex (1,2,3),true,(71023/250000)⟩,
   ⟨areaIndex (0,8,9),true,(334547/1000000)⟩, ⟨areaIndex (0,5,9),true,(199433/500000)⟩, ⟨areaIndex (0,4,7),true,(334547/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(63243/500000)⟩, ⟨areaIndex (3,4,7),true,(97243/1000000)⟩, ⟨areaIndex (1,3,8),true,(105851/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[58, 16, 45],⟨areaIndex (2,3,6),true,(71023/250000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (1,2,5),true,(71023/250000)⟩⟩,
   .regular ⟨.polynomial 26,[61],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,5),false,(716757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[36, 53, 82, 83, 86, 73, 6],⟨areaIndex (1,7,8),true,(6119/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[36, 20, 79, 13, 91, 9, 75],⟨areaIndex (1,2,7),true,(3631/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[37, 24, 12, 84, 92, 10, 76],⟨areaIndex (1,2,8),true,(44107/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,4, false⟩,[37, 43, 81, 21, 91, 74, 34],⟨areaIndex (1,4,7),false,(62263/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[37, 62, 72, 1, 78, 35],⟨areaIndex (1,8,9),false,(127331/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[38, 63, 73, 2, 37, 34],⟨areaIndex (2,8,9),false,(456681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[2, 50, 5, 74, 73, 25],⟨areaIndex (4,8,9),true,(60283/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[38, 0, 12, 75, 95, 88],⟨areaIndex (0,4,8),true,(2417/25000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(2417/25000)⟩, ⟨areaIndex (4,8,9),true,(60283/500000)⟩, ⟨areaIndex (2,8,9),false,(456681/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(127331/200000)⟩, ⟨areaIndex (1,4,7),false,(62263/100000)⟩, ⟨areaIndex (1,2,8),true,(44107/250000)⟩,
   ⟨areaIndex (1,2,7),true,(3631/31250)⟩, ⟨areaIndex (1,7,8),true,(6119/50000)⟩, ⟨areaIndex (2,4,5),false,(716757/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (1,2,5),true,(71023/250000)⟩, ⟨areaIndex (2,3,6),true,(71023/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[3, 46, 74, 7, 15, 61, 60],⟨areaIndex (3,4,7),true,(122047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[4, 47, 75, 8, 76, 2],⟨areaIndex (4,7,9),true,(29747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[40, 1, 69, 72, 10, 11],⟨areaIndex (4,5,7),false,(522101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 49, 65, 66, 15, 64, 63],⟨areaIndex (3,4,7),true,(131741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 53, 56, 35, 20, 14, 10],⟨areaIndex (1,2,8),true,(22633/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 54, 57, 36, 73, 69, 33],⟨areaIndex (2,6,8),true,(397/3125)⟩⟩,
   .regular ⟨.polynomial 28,[12, 87, 76],⟨areaIndex (1,2,3),true,(18887/62500)⟩⟩, .regular ⟨.polynomial 29,[2, 83, 73],⟨areaIndex (1,2,4),true,(45883/125000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 82, 54],⟨areaIndex (1,8,9),true,(15419/50000)⟩⟩, .regular ⟨.polynomial 1,[79, 76, 5],⟨areaIndex (2,3,4),true,(317741/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[76, 4, 63],⟨areaIndex (2,4,6),true,(3913/12500)⟩⟩, .regular ⟨.polynomial 32,[22, 78, 81, 0, 49],⟨areaIndex (2,6,7),true,(10309/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(10309/100000)⟩, ⟨areaIndex (2,4,6),true,(3913/12500)⟩, ⟨areaIndex (2,3,4),true,(317741/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(15419/50000)⟩, ⟨areaIndex (1,2,4),true,(45883/125000)⟩, ⟨areaIndex (1,2,3),true,(18887/62500)⟩,
   ⟨areaIndex (2,6,8),true,(397/3125)⟩, ⟨areaIndex (1,2,8),true,(22633/125000)⟩, ⟨areaIndex (3,4,7),true,(131741/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(522101/1000000)⟩, ⟨areaIndex (4,7,9),true,(29747/250000)⟩, ⟨areaIndex (3,4,7),true,(122047/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[88, 10, 87, 64, 16],⟨areaIndex (4,8,9),true,(121433/1000000)⟩⟩, .regular ⟨.polynomial 8,[88, 59, 87, 0, 16],⟨areaIndex (4,7,9),true,(23823/200000)⟩⟩,
   .regular ⟨.polynomial 9,[62, 106, 100, 83, 33, 81, 51],⟨areaIndex (0,5,7),true,(3656/15625)⟩⟩, .regular ⟨.polynomial 10,[61, 107, 33, 82, 101, 81, 52],⟨areaIndex (0,7,8),true,(39583/250000)⟩⟩,
   .regular ⟨.polynomial 11,[62, 8, 7, 83, 90, 82, 53],⟨areaIndex (1,7,8),true,(67689/500000)⟩⟩, .regular ⟨.polynomial 15,[17, 1, 69],⟨areaIndex (0,4,7),true,(87003/250000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 104, 66],⟨areaIndex (0,5,9),true,(26249/62500)⟩⟩, .regular ⟨.polynomial 17,[3, 105, 65],⟨areaIndex (0,8,9),true,(86083/250000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 94, 66],⟨areaIndex (1,8,9),true,(160689/500000)⟩⟩, .regular ⟨.polynomial 24,[91, 9, 78],⟨areaIndex (2,3,6),true,(28909/100000)⟩⟩,
   .regular ⟨.polynomial 25,[15],⟨areaIndex (1,2,5),true,(18887/62500)⟩⟩, .regular ⟨.polynomial 27,[13],⟨areaIndex (2,4,5),false,(682259/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(682259/1000000)⟩, ⟨areaIndex (1,2,5),true,(18887/62500)⟩, ⟨areaIndex (2,3,6),true,(28909/100000)⟩,
   ⟨areaIndex (1,8,9),true,(160689/500000)⟩, ⟨areaIndex (0,8,9),true,(86083/250000)⟩, ⟨areaIndex (0,5,9),true,(26249/62500)⟩,
   ⟨areaIndex (0,4,7),true,(87003/250000)⟩, ⟨areaIndex (1,7,8),true,(67689/500000)⟩, ⟨areaIndex (0,7,8),true,(39583/250000)⟩,
   ⟨areaIndex (0,5,7),true,(3656/15625)⟩, ⟨areaIndex (4,7,9),true,(23823/200000)⟩, ⟨areaIndex (4,8,9),true,(121433/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[67, 10, 110, 6, 122, 16, 106],⟨areaIndex (1,2,7),true,(121959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[29, 77, 8, 101, 100, 11],⟨areaIndex (4,8,9),true,(30363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[65, 0, 5, 102, 122, 115],⟨areaIndex (0,4,8),true,(48417/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[30, 73, 101, 10, 102, 1],⟨areaIndex (4,7,9),true,(119117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[66, 24, 95, 98, 6, 17],⟨areaIndex (2,6,7),true,(103953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[67, 25, 96, 99, 5, 38],⟨areaIndex (4,5,7),false,(249757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[32, 76, 92, 93, 20, 91, 90],⟨areaIndex (3,4,7),true,(69383/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 80, 83, 62, 23, 8, 6],⟨areaIndex (1,2,8),true,(50287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 81, 84, 63, 21, 96, 3],⟨areaIndex (2,6,8),true,(13601/100000)⟩⟩, .regular ⟨.polynomial 29,[1, 109, 99],⟨areaIndex (1,2,4),true,(96787/250000)⟩⟩,
   .regular ⟨.polynomial 1,[104, 101, 3],⟨areaIndex (2,3,4),true,(162383/500000)⟩⟩, .regular ⟨.polynomial 34,[105, 6, 92],⟨areaIndex (2,3,6),true,(289953/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(289953/1000000)⟩, ⟨areaIndex (2,3,4),true,(162383/500000)⟩, ⟨areaIndex (1,2,4),true,(96787/250000)⟩,
   ⟨areaIndex (2,6,8),true,(13601/100000)⟩, ⟨areaIndex (1,2,8),true,(50287/250000)⟩, ⟨areaIndex (3,4,7),true,(69383/500000)⟩,
   ⟨areaIndex (4,5,7),false,(249757/500000)⟩, ⟨areaIndex (2,6,7),true,(103953/1000000)⟩, ⟨areaIndex (4,7,9),true,(119117/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(48417/500000)⟩, ⟨areaIndex (4,8,9),true,(30363/250000)⟩, ⟨areaIndex (1,2,7),true,(121959/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 31,[102, 3, 89],⟨areaIndex (2,4,6),true,(32201/100000)⟩⟩, .regular ⟨.polynomial 2,[104, 99, 9],⟨areaIndex (2,4,9),true,(305117/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 105, 108, 1, 76],⟨areaIndex (2,6,7),true,(2113/20000)⟩⟩, .regular ⟨.polynomial 35,[71, 1, 128, 121, 78],⟨areaIndex (0,2,9),true,(22377/200000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 135, 129, 123, 0, 118, 85],⟨areaIndex (1,6,9),true,(59173/500000)⟩⟩, .regular ⟨.polynomial 9,[89, 133, 127, 110, 22, 108, 78],⟨areaIndex (0,5,7),true,(29713/125000)⟩⟩,
   .regular ⟨.polynomial 10,[88, 134, 22, 109, 128, 108, 79],⟨areaIndex (0,7,8),true,(20007/125000)⟩⟩, .regular ⟨.polynomial 37,[5, 131, 132, 107, 3, 99, 88],⟨areaIndex (5,6,9),true,(59173/500000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 130, 92],⟨areaIndex (0,5,9),true,(52963/125000)⟩⟩, .regular ⟨.polynomial 17,[2, 131, 91],⟨areaIndex (0,8,9),true,(43257/125000)⟩⟩,
   .regular ⟨.polynomial 24,[116, 7, 103],⟨areaIndex (2,3,6),true,(5833/20000)⟩⟩, .regular ⟨.polynomial 27,[12],⟨areaIndex (2,4,5),false,(337617/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(337617/500000)⟩, ⟨areaIndex (2,3,6),true,(5833/20000)⟩, ⟨areaIndex (0,8,9),true,(43257/125000)⟩,
   ⟨areaIndex (0,5,9),true,(52963/125000)⟩, ⟨areaIndex (5,6,9),true,(59173/500000)⟩, ⟨areaIndex (0,7,8),true,(20007/125000)⟩,
   ⟨areaIndex (0,5,7),true,(29713/125000)⟩, ⟨areaIndex (1,6,9),true,(59173/500000)⟩, ⟨areaIndex (0,2,9),true,(22377/200000)⟩,
   ⟨areaIndex (2,6,7),true,(2113/20000)⟩, ⟨areaIndex (2,4,9),true,(305117/1000000)⟩, ⟨areaIndex (2,4,6),true,(32201/100000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[91, 22, 2, 21, 146, 14, 130],⟨areaIndex (1,2,8),true,(104327/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[87, 18, 116, 119, 2, 12],⟨areaIndex (2,6,7),true,(105943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[88, 19, 117, 120, 2, 59],⟨areaIndex (4,5,7),false,(98983/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[53, 97, 113, 114, 16, 112, 111],⟨areaIndex (3,4,7),true,(140197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[1, 101, 104, 83, 15, 116, 2],⟨areaIndex (2,6,8),true,(13847/100000)⟩⟩, .regular ⟨.polynomial 29,[4, 129, 119],⟨areaIndex (1,2,4),true,(197327/500000)⟩⟩,
   .regular ⟨.polynomial 1,[124, 121, 2],⟨areaIndex (2,3,4),true,(326197/1000000)⟩⟩, .regular ⟨.polynomial 34,[125, 5, 112],⟨areaIndex (2,3,6),true,(291943/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[122, 3, 109],⟨areaIndex (2,4,6),true,(32447/100000)⟩⟩, .regular ⟨.polynomial 32,[1, 124, 127, 0, 95],⟨areaIndex (2,6,7),true,(106419/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[106, 150, 144, 127, 13, 125, 95],⟨areaIndex (0,5,7),true,(238359/1000000)⟩⟩, .regular ⟨.polynomial 10,[105, 151, 13, 126, 145, 125, 96],⟨areaIndex (0,7,8),true,(4009/25000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(4009/25000)⟩, ⟨areaIndex (0,5,7),true,(238359/1000000)⟩, ⟨areaIndex (2,6,7),true,(106419/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(32447/100000)⟩, ⟨areaIndex (2,3,6),true,(291943/1000000)⟩, ⟨areaIndex (2,3,4),true,(326197/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(197327/500000)⟩, ⟨areaIndex (2,6,8),true,(13847/100000)⟩, ⟨areaIndex (3,4,7),true,(140197/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(98983/200000)⟩, ⟨areaIndex (2,6,7),true,(105943/1000000)⟩, ⟨areaIndex (1,2,8),true,(104327/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 16,[1, 146, 108],⟨areaIndex (0,5,9),true,(424359/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 147, 107],⟨areaIndex (0,8,9),true,(8659/25000)⟩⟩,
   .regular ⟨.polynomial 24,[132, 4, 119],⟨areaIndex (2,3,6),true,(292419/1000000)⟩⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (2,4,5),false,(673803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[107, 38, 2, 37, 162, 10, 146],⟨areaIndex (1,2,8),true,(211709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[103, 13, 132, 135, 2, 8],⟨areaIndex (2,6,7),true,(106501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[104, 14, 133, 136, 2, 75],⟨areaIndex (4,5,7),false,(246989/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[69, 113, 129, 130, 12, 128, 127],⟨areaIndex (3,4,7),true,(17561/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[1, 117, 120, 99, 11, 132, 2],⟨areaIndex (2,6,8),true,(34781/250000)⟩⟩, .regular ⟨.polynomial 29,[4, 145, 135],⟨areaIndex (1,2,4),true,(397709/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[140, 137, 2],⟨areaIndex (2,3,4),true,(40811/125000)⟩⟩, .regular ⟨.polynomial 34,[141, 5, 128],⟨areaIndex (2,3,6),true,(292501/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(292501/1000000)⟩, ⟨areaIndex (2,3,4),true,(40811/125000)⟩, ⟨areaIndex (1,2,4),true,(397709/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(34781/250000)⟩, ⟨areaIndex (3,4,7),true,(17561/125000)⟩, ⟨areaIndex (4,5,7),false,(246989/500000)⟩,
   ⟨areaIndex (2,6,7),true,(106501/1000000)⟩, ⟨areaIndex (1,2,8),true,(211709/1000000)⟩, ⟨areaIndex (2,4,5),false,(673803/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(292419/1000000)⟩, ⟨areaIndex (0,8,9),true,(8659/25000)⟩, ⟨areaIndex (0,5,9),true,(424359/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[138, 3, 125],⟨areaIndex (2,4,6),true,(81281/250000)⟩⟩, .regular ⟨.polynomial 32,[1, 140, 143, 0, 111],⟨areaIndex (2,6,7),true,(26657/250000)⟩⟩,
   .regular ⟨.polynomial 9,[122, 166, 160, 143, 13, 141, 111],⟨areaIndex (0,5,7),true,(9539/40000)⟩⟩, .regular ⟨.polynomial 10,[121, 167, 13, 142, 161, 141, 112],⟨areaIndex (0,7,8),true,(80207/500000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 162, 124],⟨areaIndex (0,5,9),true,(16979/40000)⟩⟩, .regular ⟨.polynomial 17,[1, 163, 123],⟨areaIndex (0,8,9),true,(173207/500000)⟩⟩,
   .regular ⟨.polynomial 24,[148, 4, 135],⟨areaIndex (2,3,6),true,(73157/250000)⟩⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (2,4,5),false,(84189/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[123, 54, 2, 53, 178, 10, 162],⟨areaIndex (1,2,8),true,(21293/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[119, 13, 148, 151, 2, 8],⟨areaIndex (2,6,7),true,(2133/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[120, 14, 149, 152, 2, 91],⟨areaIndex (4,5,7),false,(123447/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[85, 129, 145, 146, 12, 144, 143],⟨areaIndex (3,4,7),true,(35137/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(35137/250000)⟩, ⟨areaIndex (4,5,7),false,(123447/250000)⟩, ⟨areaIndex (2,6,7),true,(2133/20000)⟩,
   ⟨areaIndex (1,2,8),true,(21293/100000)⟩, ⟨areaIndex (2,4,5),false,(84189/125000)⟩, ⟨areaIndex (2,3,6),true,(73157/250000)⟩,
   ⟨areaIndex (0,8,9),true,(173207/500000)⟩, ⟨areaIndex (0,5,9),true,(16979/40000)⟩, ⟨areaIndex (0,7,8),true,(80207/500000)⟩,
   ⟨areaIndex (0,5,7),true,(9539/40000)⟩, ⟨areaIndex (2,6,7),true,(26657/250000)⟩, ⟨areaIndex (2,4,6),true,(81281/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[1, 133, 136, 115, 11, 148, 2],⟨areaIndex (2,6,8),true,(139293/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 161, 151],⟨areaIndex (1,2,4),true,(39893/100000)⟩⟩,
   .regular ⟨.polynomial 1,[156, 153, 2],⟨areaIndex (2,3,4),true,(81637/250000)⟩⟩, .regular ⟨.polynomial 34,[157, 5, 144],⟨areaIndex (2,3,6),true,(5853/20000)⟩⟩,
   .regular ⟨.polynomial 31,[154, 3, 141],⟨areaIndex (2,4,6),true,(325293/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 156, 159, 0, 127],⟨areaIndex (2,6,7),true,(106683/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[138, 182, 176, 159, 13, 157, 127],⟨areaIndex (0,5,7),true,(47699/200000)⟩⟩, .regular ⟨.polynomial 10,[137, 183, 13, 158, 177, 157, 128],⟨areaIndex (0,7,8),true,(160423/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 178, 140],⟨areaIndex (0,5,9),true,(84899/200000)⟩⟩, .regular ⟨.polynomial 17,[1, 179, 139],⟨areaIndex (0,8,9),true,(346423/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[164, 4, 151],⟨areaIndex (2,3,6),true,(292683/1000000)⟩⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (2,4,5),false,(168363/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(168363/250000)⟩, ⟨areaIndex (2,3,6),true,(292683/1000000)⟩, ⟨areaIndex (0,8,9),true,(346423/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(84899/200000)⟩, ⟨areaIndex (0,7,8),true,(160423/1000000)⟩, ⟨areaIndex (0,5,7),true,(47699/200000)⟩,
   ⟨areaIndex (2,6,7),true,(106683/1000000)⟩, ⟨areaIndex (2,4,6),true,(325293/1000000)⟩, ⟨areaIndex (2,3,6),true,(5853/20000)⟩,
   ⟨areaIndex (2,3,4),true,(81637/250000)⟩, ⟨areaIndex (1,2,4),true,(39893/100000)⟩, ⟨areaIndex (2,6,8),true,(139293/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[139, 70, 2, 69, 194, 10, 178],⟨areaIndex (1,2,8),true,(106707/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[135, 13, 164, 167, 2, 8],⟨areaIndex (2,6,7),true,(1667/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[136, 14, 165, 168, 2, 107],⟨areaIndex (4,5,7),false,(123437/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[101, 145, 161, 162, 12, 160, 159],⟨areaIndex (3,4,7),true,(1757/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[1, 149, 152, 131, 11, 164, 2],⟨areaIndex (2,6,8),true,(17417/125000)⟩⟩, .regular ⟨.polynomial 29,[4, 177, 167],⟨areaIndex (1,2,4),true,(199707/500000)⟩⟩,
   .regular ⟨.polynomial 1,[172, 169, 2],⟨areaIndex (2,3,4),true,(2041/6250)⟩⟩, .regular ⟨.polynomial 34,[173, 5, 160],⟨areaIndex (2,3,6),true,(18293/62500)⟩⟩,
   .regular ⟨.polynomial 31,[170, 3, 157],⟨areaIndex (2,4,6),true,(40667/125000)⟩⟩, .regular ⟨.polynomial 32,[1, 172, 175, 0, 143],⟨areaIndex (2,6,7),true,(106697/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[154, 198, 192, 175, 13, 173, 143],⟨areaIndex (0,5,7),true,(238499/1000000)⟩⟩, .regular ⟨.polynomial 10,[153, 199, 13, 174, 193, 173, 144],⟨areaIndex (0,7,8),true,(6417/40000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(6417/40000)⟩, ⟨areaIndex (0,5,7),true,(238499/1000000)⟩, ⟨areaIndex (2,6,7),true,(106697/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(40667/125000)⟩, ⟨areaIndex (2,3,6),true,(18293/62500)⟩, ⟨areaIndex (2,3,4),true,(2041/6250)⟩,
   ⟨areaIndex (1,2,4),true,(199707/500000)⟩, ⟨areaIndex (2,6,8),true,(17417/125000)⟩, ⟨areaIndex (3,4,7),true,(1757/12500)⟩,
   ⟨areaIndex (4,5,7),false,(123437/250000)⟩, ⟨areaIndex (2,6,7),true,(1667/15625)⟩, ⟨areaIndex (1,2,8),true,(106707/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 16,[1, 194, 156],⟨areaIndex (0,5,9),true,(424499/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 195, 155],⟨areaIndex (0,8,9),true,(13857/40000)⟩⟩,
   .regular ⟨.polynomial 24,[180, 4, 167],⟨areaIndex (2,3,6),true,(292697/1000000)⟩⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (2,4,5),false,(4209/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[155, 86, 2, 85, 210, 10, 194],⟨areaIndex (1,2,8),true,(42721/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[151, 13, 180, 183, 2, 8],⟨areaIndex (2,6,7),true,(53349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[152, 14, 181, 184, 2, 123],⟨areaIndex (4,5,7),false,(24687/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[117, 161, 177, 178, 12, 176, 175],⟨areaIndex (3,4,7),true,(70281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[1, 165, 168, 147, 11, 180, 2],⟨areaIndex (2,6,8),true,(139347/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 193, 183],⟨areaIndex (1,2,4),true,(79921/200000)⟩⟩,
   .regular ⟨.polynomial 1,[188, 185, 2],⟨areaIndex (2,3,4),true,(163281/500000)⟩⟩, .regular ⟨.polynomial 34,[189, 5, 176],⟨areaIndex (2,3,6),true,(146349/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(146349/500000)⟩, ⟨areaIndex (2,3,4),true,(163281/500000)⟩, ⟨areaIndex (1,2,4),true,(79921/200000)⟩,
   ⟨areaIndex (2,6,8),true,(139347/1000000)⟩, ⟨areaIndex (3,4,7),true,(70281/500000)⟩, ⟨areaIndex (4,5,7),false,(24687/50000)⟩,
   ⟨areaIndex (2,6,7),true,(53349/500000)⟩, ⟨areaIndex (1,2,8),true,(42721/200000)⟩, ⟨areaIndex (2,4,5),false,(4209/6250)⟩,
   ⟨areaIndex (2,3,6),true,(292697/1000000)⟩, ⟨areaIndex (0,8,9),true,(13857/40000)⟩, ⟨areaIndex (0,5,9),true,(424499/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 31,[186, 3, 173],⟨areaIndex (2,4,6),true,(325347/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 188, 191, 0, 159],⟨areaIndex (2,6,7),true,(1067/10000)⟩⟩,
   .regular ⟨.polynomial 38,[172, 84, 169, 1, 78, 188, 10],⟨areaIndex (6,8,9),true,(6463/62500)⟩⟩, .regular ⟨.polynomial 24,[193, 1, 180],⟨areaIndex (2,3,6),true,(2927/10000)⟩⟩,
   .regular ⟨.polynomial 39,[177, 98, 1],⟨areaIndex (4,6,9),true,(15893/50000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (2,4,5),false,(336719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[169, 100, 16, 99, 224, 8, 208],⟨areaIndex (1,2,8),true,(2671/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[165, 11, 194, 197, 3, 6],⟨areaIndex (2,6,7),true,(106701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[166, 12, 195, 198, 2, 137],⟨areaIndex (4,5,7),false,(493739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[131, 175, 191, 192, 10, 190, 189],⟨areaIndex (3,4,7),true,(140563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[1, 179, 182, 161, 9, 194, 2],⟨areaIndex (2,6,8),true,(2787/20000)⟩⟩, .regular ⟨.polynomial 29,[4, 207, 197],⟨areaIndex (1,2,4),true,(1249/3125)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(1249/3125)⟩, ⟨areaIndex (2,6,8),true,(2787/20000)⟩, ⟨areaIndex (3,4,7),true,(140563/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(493739/1000000)⟩, ⟨areaIndex (2,6,7),true,(106701/1000000)⟩, ⟨areaIndex (1,2,8),true,(2671/12500)⟩,
   ⟨areaIndex (2,4,5),false,(336719/500000)⟩, ⟨areaIndex (4,6,9),true,(15893/50000)⟩, ⟨areaIndex (2,3,6),true,(2927/10000)⟩,
   ⟨areaIndex (6,8,9),true,(6463/62500)⟩, ⟨areaIndex (2,6,7),true,(1067/10000)⟩, ⟨areaIndex (2,4,6),true,(325347/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 1,[202, 199, 2],⟨areaIndex (2,3,4),true,(326563/1000000)⟩⟩, .regular ⟨.polynomial 34,[203, 5, 190],⟨areaIndex (2,3,6),true,(292701/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[200, 3, 187],⟨areaIndex (2,4,6),true,(6507/20000)⟩⟩, .regular ⟨.polynomial 40,[215, 10, 94, 195, 174],⟨areaIndex (3,6,9),true,(116997/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,5),false,(673437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[180, 111, 27, 110, 235, 5, 219],⟨areaIndex (1,2,8),true,(21371/100000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 214, 204],⟨areaIndex (1,2,4),true,(39971/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(39971/100000)⟩, ⟨areaIndex (1,2,8),true,(21371/100000)⟩, ⟨areaIndex (2,4,5),false,(673437/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(116997/1000000)⟩, ⟨areaIndex (2,4,6),true,(6507/20000)⟩, ⟨areaIndex (2,3,6),true,(292701/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(326563/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(424499/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(13857/40000)⟩, ⟨areaIndex (1,2,4),true,(39971/100000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(326563/1000000)⟩, ⟨areaIndex (2,3,6),true,(292701/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(673437/1000000)⟩, ⟨areaIndex (2,4,6),true,(6507/20000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,9),true,(116997/1000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state14.contains) = true := by decide +kernel
  intro e he
  exact hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmhStage0
