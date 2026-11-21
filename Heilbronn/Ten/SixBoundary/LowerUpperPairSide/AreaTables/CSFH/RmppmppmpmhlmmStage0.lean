module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmHLmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((384123/1000000),(298059/500000)), ((150999/1000000),(201211/500000)), ((128753/200000),(440351/500000)), ((319201/500000),(907/1000)), ((128753/200000),(440351/500000)), ((157601/200000),(1)), ((110279/500000),(533787/1000000)), ((64609/500000),(341233/1000000)), ((514143/1000000),(393851/500000)), ((265953/1000000),(570659/1000000)), ((158617/1000000),(70551/200000)), ((649441/1000000),(3569/4000)), ((398177/500000),(1)), ((1593/12500),(453591/1000000))]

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
   Bracket.fact (0,2,6) false, Bracket.fact (1,4,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (0,3,6) false,
   Bracket.fact (0,6,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (2,6,8) false, Bracket.fact (0,6,9) true,
   Bracket.fact (1,5,6) false, Bracket.fact (1,6,8) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(323238330497/500000000000)⟩, ⟨areaIndex (3,5,9),false,(399249539/500000000)⟩, ⟨areaIndex (2,4,5),false,(440351/500000)⟩,
   ⟨areaIndex (1,8,9),false,(75655030433/100000000000)⟩, ⟨areaIndex (1,5,9),false,(917492787409/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(4913768131/6250000000)⟩,
   ⟨areaIndex (1,4,5),false,(440351/500000)⟩, ⟨areaIndex (1,3,4),false,(133604550017/250000000000)⟩, ⟨areaIndex (1,2,8),false,(2604310007/4000000000)⟩,
   ⟨areaIndex (1,2,5),false,(729703/1000000)⟩, ⟨areaIndex (1,2,4),false,(729703/1000000)⟩, ⟨areaIndex (1,2,3),false,(661840621/1000000000)⟩,
   ⟨areaIndex (0,4,6),false,(313393362467/500000000000)⟩, ⟨areaIndex (0,2,4),false,(440351/500000)⟩, ⟨areaIndex (0,1,9),false,(574596565527/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(8594166463/12500000000)⟩, ⟨areaIndex (0,1,2),false,(217494546477/500000000000)⟩, ⟨areaIndex (6,8,9),true,(279/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,4),true,(59649/500000)⟩, ⟨areaIndex (1,8,9),true,(347/500)⟩,
   ⟨areaIndex (1,6,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(53930107183/100000000000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(363900730767/500000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(98657357841/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(128753/200000)⟩,
   ⟨areaIndex (0,2,3),true,(109563784087/200000000000)⟩, ⟨areaIndex (0,1,8),true,(100991190573/1000000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(170140877109/500000000000)⟩, ⟨areaIndex (0,1,3),true,(422518874721/1000000000000)⟩,
   ⟨areaIndex (0,1,2),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (323238330497/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (399249539/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440351/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (75655030433/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (917492787409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (4913768131/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (440351/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (133604550017/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (2604310007/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (729703/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (729703/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (661840621/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,6) false false
      [((-1),[4, 7]), ((1),[0, 4]), ((1),[6]), ((-1),[0, 6])] (313393362467/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440351/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (574596565527/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (8594166463/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (217494546477/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59649/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (53930107183/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (363900730767/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (98657357841/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (128753/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (109563784087/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (100991190573/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (170140877109/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (422518874721/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,2,4)]), ((1),[(1,6,7)]), ((1),[(2,6,7)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 2 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,2) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,2,4) 6

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,3,4) 6

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (1,4,9) 6

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .fan (2,4,5) 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨0,1,2,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨1,0,2,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨1,0,3,4,6⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨1,2,3,4,6⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨1,2,4,6,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨1,2,4,6,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨2,0,1,4,6⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨2,0,1,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨2,0,4,5,6⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨2,1,4,5,6⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨2,1,4,6,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨6,1,2,3,4⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨6,1,2,4,7⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨6,1,2,7,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨7,0,2,6,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨7,1,2,6,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨7,2,4,6,9⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨9,1,2,6,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 0 2 1 3 4 6

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 0 2 1 4 6 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 0 5 1 3 4 6

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 0 5 4 6 7 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 0 6 1 2 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 6 1 2 5 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 0 6 1 2 8 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 0 9 1 2 6 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 1 2 0 5 7 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 1 4 0 2 7 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 1 4 0 6 7 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 1 6 0 2 4 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 1 6 0 5 7 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 1 9 0 2 6 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 4 0 1 5 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 6 0 1 5 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 6 0 5 7 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 37],⟨areaIndex (2,6,7),false,(129853/1000000)⟩⟩, .regular ⟨.polynomial 1,[17, 60, 56],⟨areaIndex (1,2,6),false,(24899/100000)⟩⟩,
   .regular ⟨.polynomial 2,[53, 51, 22],⟨areaIndex (0,5,9),true,(284657/1000000)⟩⟩, .regular ⟨.polynomial 3,[13, 48, 42],⟨areaIndex (2,4,6),false,(543703/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 45, 43],⟨areaIndex (3,4,6),false,(348419/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 44, 41],⟨areaIndex (4,6,9),false,(600203/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 35, 28],⟨areaIndex (2,4,8),false,(347351/500000)⟩⟩, .regular ⟨.polynomial 7,[70, 59, 67, 63, 22],⟨areaIndex (0,2,5),true,(200297/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[71, 56, 66, 62, 22],⟨areaIndex (0,2,8),true,(18977/125000)⟩⟩, .regular ⟨.polynomial 9,[72, 44, 67, 52, 23],⟨areaIndex (1,2,8),true,(176661/500000)⟩⟩,
   .regular ⟨.polynomial 10,[72, 49, 71, 51, 17],⟨areaIndex (0,1,6),true,(132743/1000000)⟩⟩, .regular ⟨.polynomial 11,[58, 50, 57, 52, 18],⟨areaIndex (1,2,6),true,(84661/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(84661/500000)⟩, ⟨areaIndex (0,1,6),true,(132743/1000000)⟩, ⟨areaIndex (1,2,8),true,(176661/500000)⟩,
   ⟨areaIndex (0,2,8),true,(18977/125000)⟩, ⟨areaIndex (0,2,5),true,(200297/1000000)⟩, ⟨areaIndex (2,4,8),false,(347351/500000)⟩,
   ⟨areaIndex (4,6,9),false,(600203/1000000)⟩, ⟨areaIndex (3,4,6),false,(348419/1000000)⟩, ⟨areaIndex (2,4,6),false,(543703/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(284657/1000000)⟩, ⟨areaIndex (1,2,6),false,(24899/100000)⟩, ⟨areaIndex (2,6,7),false,(129853/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[59, 51, 58, 53, 10],⟨areaIndex (1,3,4),true,(11357/31250)⟩⟩, .regular ⟨.polynomial 12,[59, 50, 57, 52, 11],⟨areaIndex (1,4,7),true,(293951/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 19, 57, 53, 60],⟨areaIndex (1,6,9),false,(33701/125000)⟩⟩, .regular ⟨.polynomial 14,[71, 3, 70, 61, 11],⟨areaIndex (0,1,2),true,(319191/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[72, 4, 71, 62, 32],⟨areaIndex (2,4,6),true,(79793/200000)⟩⟩, .regular ⟨.polynomial 15,[1, 41, 8, 60, 25],⟨areaIndex (0,2,9),true,(31693/200000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 1, 73, 49, 31],⟨areaIndex (2,5,6),true,(8201/50000)⟩⟩, .regular ⟨.polynomial 17,[65, 51, 62, 53, 30],⟨areaIndex (2,4,9),true,(57141/500000)⟩⟩,
   .regular ⟨.polynomial 18,[66, 1, 8, 51, 16],⟨areaIndex (1,2,5),true,(26593/62500)⟩⟩, .regular ⟨.polynomial 19,[67, 49, 9, 51, 17],⟨areaIndex (1,2,7),true,(14767/100000)⟩⟩,
   .regular ⟨.polynomial 20,[53, 48, 52, 51, 15],⟨areaIndex (2,5,7),true,(21071/200000)⟩⟩, .regular ⟨.polynomial 21,[83, 54, 75, 2, 29],⟨areaIndex (0,2,5),true,(52019/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(52019/250000)⟩, ⟨areaIndex (2,5,7),true,(21071/200000)⟩, ⟨areaIndex (1,2,7),true,(14767/100000)⟩,
   ⟨areaIndex (1,2,5),true,(26593/62500)⟩, ⟨areaIndex (2,4,9),true,(57141/500000)⟩, ⟨areaIndex (2,5,6),true,(8201/50000)⟩,
   ⟨areaIndex (0,2,9),true,(31693/200000)⟩, ⟨areaIndex (2,4,6),true,(79793/200000)⟩, ⟨areaIndex (0,1,2),true,(319191/1000000)⟩,
   ⟨areaIndex (1,6,9),false,(33701/125000)⟩, ⟨areaIndex (1,4,7),true,(293951/1000000)⟩, ⟨areaIndex (1,3,4),true,(11357/31250)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[66, 43, 62, 47, 25],⟨areaIndex (1,5,8),true,(33119/200000)⟩⟩, .regular ⟨.polynomial 23,[56, 46, 2, 47, 25],⟨areaIndex (2,5,8),true,(7187/62500)⟩⟩,
   .regular ⟨.polynomial 24,[67, 9, 65, 59, 21],⟨areaIndex (1,2,6),true,(90481/500000)⟩⟩, .regular ⟨.polynomial 25,[66, 55, 64, 10, 25],⟨areaIndex (4,6,7),true,(183753/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 46, 65, 55, 27],⟨areaIndex (1,6,9),true,(19621/100000)⟩⟩, .regular ⟨.polynomial 26,[2, 47, 66, 56, 14],⟨areaIndex (2,6,7),true,(94501/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 29, 67, 57, 3],⟨areaIndex (6,7,9),false,(145669/1000000)⟩⟩, .regular ⟨.polynomial 27,[81, 56, 80, 1, 0],⟨areaIndex (0,2,7),true,(59853/500000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 50, 69, 57, 31],⟨areaIndex (1,7,9),true,(86183/500000)⟩⟩, .regular ⟨.polynomial 29,[63, 51, 58, 5, 32],⟨areaIndex (4,7,9),true,(3097/15625)⟩⟩,
   .regular ⟨.polynomial 30,[77, 51, 5, 58, 37],⟨areaIndex (2,6,9),true,(53327/500000)⟩⟩, .regular ⟨.polynomial 31,[30, 51, 74, 92, 76, 91, 90],⟨areaIndex (1,3,4),false,(438077/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(438077/1000000)⟩, ⟨areaIndex (2,6,9),true,(53327/500000)⟩, ⟨areaIndex (4,7,9),true,(3097/15625)⟩,
   ⟨areaIndex (1,7,9),true,(86183/500000)⟩, ⟨areaIndex (0,2,7),true,(59853/500000)⟩, ⟨areaIndex (6,7,9),false,(145669/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(94501/1000000)⟩, ⟨areaIndex (1,6,9),true,(19621/100000)⟩, ⟨areaIndex (4,6,7),true,(183753/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(90481/500000)⟩, ⟨areaIndex (2,5,8),true,(7187/62500)⟩, ⟨areaIndex (1,5,8),true,(33119/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 31,[23, 91, 75, 93, 77, 92, 52],⟨areaIndex (3,4,6),true,(166229/500000)⟩⟩, .regular ⟨.polynomial 31,[24, 92, 76, 94, 78, 93, 32],⟨areaIndex (0,1,2),true,(207531/500000)⟩⟩,
   .regular ⟨.polynomial 31,[33, 54, 25, 93, 77, 95, 79],⟨areaIndex (0,2,4),false,(359209/500000)⟩⟩, .regular ⟨.polynomial 32,[78, 7, 76, 95, 25, 94, 55],⟨areaIndex (4,6,7),true,(9043/40000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 100, 79, 93, 81, 92, 4],⟨areaIndex (0,5,6),true,(47259/250000)⟩⟩, .regular ⟨.polynomial 34,[1, 38, 59, 93, 7, 0, 35],⟨areaIndex (0,5,7),true,(53219/250000)⟩⟩,
   .regular ⟨.polynomial 35,[88, 1, 73, 31, 82, 97, 54],⟨areaIndex (1,2,5),true,(27269/62500)⟩⟩, .regular ⟨.polynomial 36,[17, 32, 18, 98, 33, 2, 52],⟨areaIndex (0,6,8),true,(66777/500000)⟩⟩,
   .regular ⟨.polynomial 37,[68, 33, 79, 99, 87, 0, 52],⟨areaIndex (0,6,9),true,(175091/1000000)⟩⟩, .regular ⟨.polynomial 38,[44, 59, 18, 94, 82, 27, 0],⟨areaIndex (1,2,7),false,(61463/250000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 89, 66, 8, 95, 3, 0],⟨areaIndex (0,5,9),true,(402577/1000000)⟩⟩, .regular ⟨.polynomial 40,[72, 108, 96, 93, 29, 33, 52],⟨areaIndex (0,2,7),true,(181593/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(181593/1000000)⟩, ⟨areaIndex (0,5,9),true,(402577/1000000)⟩, ⟨areaIndex (1,2,7),false,(61463/250000)⟩,
   ⟨areaIndex (0,6,9),true,(175091/1000000)⟩, ⟨areaIndex (0,6,8),true,(66777/500000)⟩, ⟨areaIndex (1,2,5),true,(27269/62500)⟩,
   ⟨areaIndex (0,5,7),true,(53219/250000)⟩, ⟨areaIndex (0,5,6),true,(47259/250000)⟩, ⟨areaIndex (4,6,7),true,(9043/40000)⟩,
   ⟨areaIndex (0,2,4),false,(359209/500000)⟩, ⟨areaIndex (0,1,2),true,(207531/500000)⟩, ⟨areaIndex (3,4,6),true,(166229/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 41,[66, 109, 97, 87, 3, 34, 53],⟨areaIndex (0,6,7),true,(116717/1000000)⟩⟩, .regular ⟨.polynomial 42,[80, 38, 101, 22, 25, 88, 10],⟨areaIndex (1,5,6),true,(56361/250000)⟩⟩,
   .regular ⟨.polynomial 43,[70, 39, 99, 0, 3, 87, 35],⟨areaIndex (0,5,7),true,(262421/1000000)⟩⟩, .regular ⟨.polynomial 44,[106, 18, 2, 94, 3, 22, 50],⟨areaIndex (0,1,9),true,(481429/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[112, 32, 5, 98, 0, 83, 13],⟨areaIndex (1,5,9),true,(868753/1000000)⟩⟩, .regular ⟨.polynomial 45,[57, 14, 113, 33, 1, 84, 99],⟨areaIndex (0,5,9),false,(453031/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[58, 15, 114, 34, 7, 100, 85],⟨areaIndex (0,1,9),false,(531883/1000000)⟩⟩, .regular ⟨.polynomial 46,[115, 20, 2, 110, 8, 28, 0],⟨areaIndex (2,5,6),true,(153759/500000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 55, 76, 111, 105, 0, 21],⟨areaIndex (0,5,7),false,(20233/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(20233/100000)⟩, ⟨areaIndex (2,5,6),true,(153759/500000)⟩, ⟨areaIndex (0,1,9),false,(531883/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(453031/1000000)⟩, ⟨areaIndex (1,5,9),true,(868753/1000000)⟩, ⟨areaIndex (0,1,9),true,(481429/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(262421/1000000)⟩, ⟨areaIndex (1,5,6),true,(56361/250000)⟩, ⟨areaIndex (0,6,7),true,(116717/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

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
  exact false_of_endpoints (l := 6) (u := 0)
    (index := areaIndex (0,5,7)) (low := (262421/1000000))
    (high := (20233/100000)) hb5
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlmmStage0
