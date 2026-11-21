module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmHLmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlmpStage0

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
   Bracket.fact (0,2,6) false, Bracket.fact (1,4,6) true, Bracket.fact (1,3,6) true,
   Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (0,3,6) false,
   Bracket.fact (0,6,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (2,6,8) false, Bracket.fact (0,6,9) true,
   Bracket.fact (1,5,6) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,7) true, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(79375591663/100000000000)⟩, ⟨areaIndex (4,5,7),false,(323238330497/500000000000)⟩, ⟨areaIndex (3,5,9),false,(399249539/500000000)⟩,
   ⟨areaIndex (2,4,5),false,(440351/500000)⟩, ⟨areaIndex (2,3,5),false,(188025971/200000000)⟩, ⟨areaIndex (1,8,9),false,(75655030433/100000000000)⟩,
   ⟨areaIndex (1,5,9),false,(917492787409/1000000000000)⟩, ⟨areaIndex (1,5,8),false,(1345939431/4000000000)⟩, ⟨areaIndex (1,4,5),false,(440351/500000)⟩,
   ⟨areaIndex (1,3,9),false,(16546180489/25000000000)⟩, ⟨areaIndex (1,3,5),false,(985957093/1000000000)⟩, ⟨areaIndex (1,2,5),false,(729703/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(661840621/1000000000)⟩, ⟨areaIndex (0,8,9),false,(119734642333/200000000000)⟩, ⟨areaIndex (0,5,9),false,(615877/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(271202052827/500000000000)⟩, ⟨areaIndex (0,3,5),false,(615877/1000000)⟩, ⟨areaIndex (0,2,4),false,(440351/500000)⟩,
   ⟨areaIndex (0,2,3),false,(217478099791/250000000000)⟩, ⟨areaIndex (0,1,9),false,(574596565527/1000000000000)⟩, ⟨areaIndex (0,1,7),false,(93143811459/200000000000)⟩,
   ⟨areaIndex (0,1,5),false,(123921227047/500000000000)⟩, ⟨areaIndex (0,1,4),false,(8594166463/12500000000)⟩, ⟨areaIndex (0,1,3),false,(180305939051/250000000000)⟩,
   ⟨areaIndex (0,1,2),false,(217494546477/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(29101/100000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(51814929139/125000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(59649/500000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(368383366441/1000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(363900730767/500000000000)⟩, ⟨areaIndex (1,3,4),true,(4094451/25000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(98657357841/1000000000000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(152366220139/1000000000000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(32521900209/250000000000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(128753/200000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(100991190573/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(422518874721/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (79375591663/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (188025971/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (1345939431/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (16546180489/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (985957093/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (661840621/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (119734642333/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (615877/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (271202052827/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (615877/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (217478099791/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (93143811459/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (123921227047/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (180305939051/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (29101/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (51814929139/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59649/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (368383366441/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (363900730767/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (4094451/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (98657357841/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (152366220139/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (32521900209/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (128753/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (100991190573/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (422518874721/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,4,5) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,3,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,4,5,6,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 6 1 2 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 6 1 2 5 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 2 0 5 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 0 5 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 0 7 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 3 2 4 7 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 3 5 6 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 6 2 3 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 7 0 2 3 4

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 6 0 1 5 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 7 1 5 8 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 8 0 1 3 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 8 0 1 3 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,1,4,6)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,1,6,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,3,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,5,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,2,5,6)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,5,6,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,5,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,4,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,5,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((1),[(0,1,7),(0,1,2)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,2,7)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 2) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((1),[(0,1,4),(0,1,7)]), ((-1023/1000),[(0,1,4)]), ((-1023/1000),[(0,4,7)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 4) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,1,7) 6

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,1,9) 6

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,2,4) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,5,7) 6

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (2,4,8) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,5,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨1,0,2,6,7⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨1,5,6,7,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 1 7 2 3 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,1,2,6)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,1,2) 6

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (3,5,8,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (0,3,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (1,8,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (1,3,9) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (3,6,9) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[65, 63, 28],⟨areaIndex (0,5,9),true,(284657/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 53, 52],⟨areaIndex (4,5,6),false,(347351/500000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 42, 33],⟨areaIndex (2,4,8),false,(347351/500000)⟩⟩, .regular ⟨.polynomial 3,[81, 71, 79, 72, 25],⟨areaIndex (0,5,7),true,(133827/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[84, 54, 82, 63, 23],⟨areaIndex (1,2,5),true,(352029/1000000)⟩⟩, .regular ⟨.polynomial 5,[81, 60, 80, 61, 28],⟨areaIndex (1,7,8),true,(19441/125000)⟩⟩,
   .regular ⟨.polynomial 6,[64, 57, 63, 58, 14],⟨areaIndex (1,3,6),true,(23537/250000)⟩⟩, .regular ⟨.polynomial 7,[65, 57, 61, 60, 17],⟨areaIndex (1,4,9),true,(19479/62500)⟩⟩,
   .regular ⟨.polynomial 8,[60, 58, 0, 59, 16],⟨areaIndex (1,6,9),true,(21239/200000)⟩⟩, .regular ⟨.polynomial 9,[57, 48, 53, 52, 13],⟨areaIndex (2,4,9),true,(20811/200000)⟩⟩,
   .regular ⟨.polynomial 10,[53, 47, 52, 50, 7],⟨areaIndex (2,5,7),true,(21071/200000)⟩⟩, .regular ⟨.polynomial 11,[68, 38, 61, 43, 13],⟨areaIndex (1,5,8),true,(33119/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(33119/200000)⟩, ⟨areaIndex (2,5,7),true,(21071/200000)⟩, ⟨areaIndex (2,4,9),true,(20811/200000)⟩,
   ⟨areaIndex (1,6,9),true,(21239/200000)⟩, ⟨areaIndex (1,4,9),true,(19479/62500)⟩, ⟨areaIndex (1,3,6),true,(23537/250000)⟩,
   ⟨areaIndex (1,7,8),true,(19441/125000)⟩, ⟨areaIndex (1,2,5),true,(352029/1000000)⟩, ⟨areaIndex (0,5,7),true,(133827/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(347351/500000)⟩, ⟨areaIndex (4,5,6),false,(347351/500000)⟩, ⟨areaIndex (0,5,9),true,(284657/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[69, 39, 62, 44, 19],⟨areaIndex (3,5,9),true,(392967/1000000)⟩⟩, .regular ⟨.polynomial 12,[56, 42, 2, 44, 14],⟨areaIndex (2,5,8),true,(7187/62500)⟩⟩,
   .regular ⟨.polynomial 13,[69, 43, 8, 46, 21],⟨areaIndex (3,7,8),true,(72401/500000)⟩⟩, .regular ⟨.polynomial 14,[89, 43, 78, 65, 29],⟨areaIndex (1,7,9),true,(146927/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[86, 44, 79, 3, 30],⟨areaIndex (3,7,9),true,(101469/1000000)⟩⟩, .regular ⟨.polynomial 16,[78, 83, 60, 94, 70, 89, 28],⟨areaIndex (0,4,6),true,(212457/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[57, 95, 68, 90, 77, 84, 29],⟨areaIndex (0,6,9),true,(6793/50000)⟩⟩, .regular ⟨.polynomial 18,[15, 78, 47, 99, 82, 14, 33],⟨areaIndex (1,2,7),true,(14437/125000)⟩⟩,
   .regular ⟨.polynomial 19,[48, 99, 83, 77, 19, 76, 29],⟨areaIndex (0,5,7),true,(201637/1000000)⟩⟩, .regular ⟨.polynomial 20,[46, 100, 83, 77, 84, 76, 30],⟨areaIndex (0,7,8),true,(75169/500000)⟩⟩,
   .regular ⟨.polynomial 21,[64, 77, 59, 80, 63, 78, 34],⟨areaIndex (4,7,8),true,(115669/1000000)⟩⟩, .regular ⟨.polynomial 22,[49, 80, 51, 16, 53, 79, 32],⟨areaIndex (5,6,7),true,(1547/10000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(1547/10000)⟩, ⟨areaIndex (4,7,8),true,(115669/1000000)⟩, ⟨areaIndex (0,7,8),true,(75169/500000)⟩,
   ⟨areaIndex (0,5,7),true,(201637/1000000)⟩, ⟨areaIndex (1,2,7),true,(14437/125000)⟩, ⟨areaIndex (0,6,9),true,(6793/50000)⟩,
   ⟨areaIndex (0,4,6),true,(212457/1000000)⟩, ⟨areaIndex (3,7,9),true,(101469/1000000)⟩, ⟨areaIndex (1,7,9),true,(146927/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(72401/500000)⟩, ⟨areaIndex (2,5,8),true,(7187/62500)⟩, ⟨areaIndex (3,5,9),true,(392967/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[72, 75, 59, 84, 71, 76, 27],⟨areaIndex (1,3,6),true,(47851/500000)⟩⟩, .regular ⟨.polynomial 24,[73, 101, 96, 5, 98, 81, 43],⟨areaIndex (1,4,7),true,(31089/250000)⟩⟩,
   .regular ⟨.polynomial 25,[104, 64, 76, 98, 25, 86, 45],⟨areaIndex (2,5,6),true,(3469/20000)⟩⟩, .regular ⟨.polynomial 26,[15, 63, 54, 7, 77, 64, 32],⟨areaIndex (2,5,7),true,(14983/125000)⟩⟩,
   .regular ⟨.polynomial 27,[107, 59, 85, 95, 106, 62, 44],⟨areaIndex (1,4,8),true,(93873/500000)⟩⟩, .regular ⟨.polynomial 28,[108, 58, 85, 93, 105, 61, 36],⟨areaIndex (0,3,7),true,(109797/500000)⟩⟩,
   .regular ⟨.polynomial 29,[107, 12, 82],⟨areaIndex (0,1,4),true,(398457/1000000)⟩⟩, .regular ⟨.polynomial 30,[108, 12, 22],⟨areaIndex (0,1,9),true,(67011/200000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 95, 15],⟨areaIndex (0,3,9),true,(414063/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 96, 61],⟨areaIndex (0,5,9),true,(387637/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[94, 85, 7],⟨areaIndex (1,2,5),true,(7189/20000)⟩⟩, .regular ⟨.polynomial 34,[86, 84, 11],⟨areaIndex (1,5,7),true,(3407/10000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(3407/10000)⟩, ⟨areaIndex (1,2,5),true,(7189/20000)⟩, ⟨areaIndex (0,5,9),true,(387637/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(414063/1000000)⟩, ⟨areaIndex (0,1,9),true,(67011/200000)⟩, ⟨areaIndex (0,1,4),true,(398457/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(109797/500000)⟩, ⟨areaIndex (1,4,8),true,(93873/500000)⟩, ⟨areaIndex (2,5,7),true,(14983/125000)⟩,
   ⟨areaIndex (2,5,6),true,(3469/20000)⟩, ⟨areaIndex (1,4,7),true,(31089/250000)⟩, ⟨areaIndex (1,3,6),true,(47851/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[43, 86, 63],⟨areaIndex (1,8,9),true,(90103/200000)⟩⟩, .regular ⟨.polynomial 36,[79, 74, 14],⟨areaIndex (2,4,8),true,(301669/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 74, 66],⟨areaIndex (2,5,9),true,(38233/125000)⟩⟩, .regular ⟨.polynomial 38,[71, 24, 68],⟨areaIndex (3,5,7),true,(165401/500000)⟩⟩,
   .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [116, 64] ⟨areaIndex (0,2,7),true,(80183/500000)⟩, .support 40 ⟨areaIndex (0,1,4), areaIndex (0,1,7), areaIndex (0,4,7), (1023/1000)⟩ [10, 61] ⟨areaIndex (0,4,7),true,(10853/50000)⟩,
   .regular ⟨.polynomial 41,[77],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,4, true⟩,[67, 103, 115, 120, 12, 116],⟨areaIndex (0,4,6),true,(8913/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,5, false⟩,[68, 104, 116, 121, 113, 97, 87],⟨areaIndex (4,5,6),true,(114113/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[69, 105, 117, 122, 112, 16, 7],⟨areaIndex (4,6,8),true,(157869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[70, 106, 118, 123, 25, 10, 18],⟨areaIndex (5,6,7),true,(184561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[71, 107, 119, 124, 111, 35, 33],⟨areaIndex (5,6,8),true,(56611/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(56611/500000)⟩, ⟨areaIndex (5,6,7),true,(184561/1000000)⟩, ⟨areaIndex (4,6,8),true,(157869/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(114113/250000)⟩, ⟨areaIndex (0,4,6),true,(8913/40000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,4,7),true,(10853/50000)⟩, ⟨areaIndex (0,2,7),true,(80183/500000)⟩, ⟨areaIndex (3,5,7),true,(165401/500000)⟩,
   ⟨areaIndex (2,5,9),true,(38233/125000)⟩, ⟨areaIndex (2,4,8),true,(301669/1000000)⟩, ⟨areaIndex (1,8,9),true,(90103/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,5,9, true⟩,[72, 108, 120, 125, 14, 98, 9],⟨areaIndex (5,6,9),true,(406329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[73, 109, 121, 126, 112, 33, 85],⟨areaIndex (6,7,9),true,(104529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[68, 96, 20, 9, 117, 12, 84],⟨areaIndex (4,7,8),true,(72837/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[68, 93, 9, 10, 18, 95, 84],⟨areaIndex (3,7,9),true,(126903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[67, 83, 116, 119, 128, 26, 16],⟨areaIndex (1,7,8),true,(37593/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[68, 84, 117, 120, 20, 86, 40],⟨areaIndex (3,8,9),true,(199481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[68, 82, 117, 33, 75, 73],⟨areaIndex (0,1,7),false,(438489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[69, 83, 118, 34, 135, 20, 114],⟨areaIndex (1,2,7),true,(161321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[70, 84, 119, 35, 134, 62],⟨areaIndex (1,5,7),false,(626359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[71, 85, 120, 36, 25, 107],⟨areaIndex (1,7,9),true,(155391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,5, true⟩,[72, 86, 121, 37, 74, 60],⟨areaIndex (3,5,7),false,(325173/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[73, 87, 122, 38, 74, 59],⟨areaIndex (4,5,7),false,(635941/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(635941/1000000)⟩, ⟨areaIndex (3,5,7),false,(325173/500000)⟩, ⟨areaIndex (1,7,9),true,(155391/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(626359/1000000)⟩, ⟨areaIndex (1,2,7),true,(161321/1000000)⟩, ⟨areaIndex (0,1,7),false,(438489/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(199481/1000000)⟩, ⟨areaIndex (1,7,8),true,(37593/200000)⟩, ⟨areaIndex (3,7,9),true,(126903/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(72837/500000)⟩, ⟨areaIndex (6,7,9),true,(104529/1000000)⟩, ⟨areaIndex (5,6,9),true,(406329/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[73, 85, 123, 38, 131, 94, 93],⟨areaIndex (3,4,7),true,(98761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[73, 107, 117, 5, 30, 134, 132],⟨areaIndex (0,4,7),true,(119989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[70, 17, 113, 114, 118, 1, 22],⟨areaIndex (3,6,7),true,(118719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[6, 16, 112, 114, 113, 5],⟨areaIndex (1,6,9),true,(25223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[7, 17, 113, 115, 123, 25, 100],⟨areaIndex (2,6,9),true,(24921/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[70, 90, 7, 12, 123, 99, 98],⟨areaIndex (3,4,7),true,(1017/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[23, 98, 52, 111, 114, 69],⟨areaIndex (2,4,8),false,(10369/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,6, false⟩,[70, 98, 53, 29, 139, 23, 133],⟨areaIndex (0,6,8),true,(109951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[1, 17, 105, 110, 140, 24, 0],⟨areaIndex (0,6,7),true,(113569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[71, 96, 15, 101, 117, 72, 59],⟨areaIndex (2,4,8),false,(649541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[68, 22, 24, 101, 4, 30, 7],⟨areaIndex (3,7,8),true,(156041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[11, 100, 20, 102, 27, 137, 2],⟨areaIndex (0,6,8),true,(114993/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(114993/1000000)⟩, ⟨areaIndex (3,7,8),true,(156041/1000000)⟩, ⟨areaIndex (2,4,8),false,(649541/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(113569/1000000)⟩, ⟨areaIndex (0,6,8),true,(109951/1000000)⟩, ⟨areaIndex (2,4,8),false,(10369/15625)⟩,
   ⟨areaIndex (3,4,7),true,(1017/10000)⟩, ⟨areaIndex (2,6,9),true,(24921/200000)⟩, ⟨areaIndex (1,6,9),true,(25223/200000)⟩,
   ⟨areaIndex (3,6,7),true,(118719/1000000)⟩, ⟨areaIndex (0,4,7),true,(119989/500000)⟩, ⟨areaIndex (3,4,7),true,(98761/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[121, 22],⟨areaIndex (1,5,9),true,(704379/1000000)⟩⟩, .regular ⟨.polynomial 43,[150, 4, 122],⟨areaIndex (0,1,7),true,(299569/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[151, 55, 10],⟨areaIndex (0,1,9),true,(14199/40000)⟩⟩, .regular ⟨.polynomial 45,[19, 49, 117],⟨areaIndex (1,2,4),true,(378677/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[127, 125, 29],⟨areaIndex (1,5,7),true,(370561/1000000)⟩⟩, .regular ⟨.polynomial 47,[119, 114, 26],⟨areaIndex (2,4,8),true,(165837/500000)⟩⟩,
   .regular ⟨.polynomial 48,[110, 7, 107],⟨areaIndex (3,5,7),true,(342041/1000000)⟩⟩, .regular ⟨.polynomial 49,[159, 128, 156, 23, 24],⟨areaIndex (1,2,6),true,(23347/250000)⟩⟩,
   .regular ⟨.polynomial 50,[131, 22, 7, 129, 23],⟨areaIndex (1,6,9),true,(15957/125000)⟩⟩, .regular ⟨.polynomial 9,[129, 42, 125, 124, 38],⟨areaIndex (2,4,9),true,(11139/100000)⟩⟩,
   .regular ⟨.polynomial 11,[139, 109, 9, 114, 84],⟨areaIndex (1,5,8),true,(166803/1000000)⟩⟩, .regular ⟨.polynomial 51,[138, 110, 46, 115, 90],⟨areaIndex (3,8,9),true,(56583/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(56583/250000)⟩, ⟨areaIndex (1,5,8),true,(166803/1000000)⟩, ⟨areaIndex (2,4,9),true,(11139/100000)⟩,
   ⟨areaIndex (1,6,9),true,(15957/125000)⟩, ⟨areaIndex (1,2,6),true,(23347/250000)⟩, ⟨areaIndex (3,5,7),true,(342041/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(165837/500000)⟩, ⟨areaIndex (1,5,7),true,(370561/1000000)⟩, ⟨areaIndex (1,2,4),true,(378677/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(14199/40000)⟩, ⟨areaIndex (0,1,7),true,(299569/1000000)⟩, ⟨areaIndex (1,5,9),true,(704379/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 14,[9, 112, 147, 11, 98],⟨areaIndex (1,7,9),true,(79983/500000)⟩⟩, .regular ⟨.polynomial 16,[9, 151, 128, 162, 138, 157, 96],⟨areaIndex (0,4,6),true,(225161/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[47, 163, 13, 158, 145, 152, 97],⟨areaIndex (0,6,9),true,(140607/1000000)⟩⟩, .regular ⟨.polynomial 19,[115, 166, 150, 144, 53, 143, 96],⟨areaIndex (0,5,7),true,(216107/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[38, 145, 116, 63, 39, 144, 97],⟨areaIndex (5,6,7),true,(11593/62500)⟩⟩, .regular ⟨.polynomial 52,[137, 12, 124, 33, 132, 145, 46],⟨areaIndex (1,4,7),true,(136441/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[168, 25, 17, 162, 56, 10, 109],⟨areaIndex (2,5,6),true,(7887/40000)⟩⟩, .regular ⟨.polynomial 26,[8, 127, 118, 35, 18, 128, 96],⟨areaIndex (2,5,7),true,(126921/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[171, 121, 148, 156, 18, 124, 99],⟨areaIndex (0,3,7),true,(225279/1000000)⟩⟩, .regular ⟨.polynomial 53,[170, 165, 13],⟨areaIndex (0,1,2),true,(69847/250000)⟩⟩,
   .regular ⟨.polynomial 29,[171, 8, 146],⟨areaIndex (0,1,4),true,(411161/1000000)⟩⟩, .regular ⟨.polynomial 30,[172, 8, 14],⟨areaIndex (0,1,9),true,(361263/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(361263/1000000)⟩, ⟨areaIndex (0,1,4),true,(411161/1000000)⟩, ⟨areaIndex (0,1,2),true,(69847/250000)⟩,
   ⟨areaIndex (0,3,7),true,(225279/1000000)⟩, ⟨areaIndex (2,5,7),true,(126921/1000000)⟩, ⟨areaIndex (2,5,6),true,(7887/40000)⟩,
   ⟨areaIndex (1,4,7),true,(136441/1000000)⟩, ⟨areaIndex (5,6,7),true,(11593/62500)⟩, ⟨areaIndex (0,5,7),true,(216107/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(140607/1000000)⟩, ⟨areaIndex (0,4,6),true,(225161/1000000)⟩, ⟨areaIndex (1,7,9),true,(79983/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[3, 159, 44],⟨areaIndex (0,3,9),true,(222591/500000)⟩⟩, .regular ⟨.polynomial 32,[9, 160, 125],⟨areaIndex (0,5,9),true,(402107/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 149, 7],⟨areaIndex (1,2,5),true,(383563/1000000)⟩⟩, .regular ⟨.polynomial 34,[150, 148, 10],⟨areaIndex (1,5,7),true,(11609/31250)⟩⟩,
   .regular ⟨.polynomial 35,[107, 27, 127],⟨areaIndex (1,8,9),true,(230447/500000)⟩⟩, .regular ⟨.polynomial 37,[9, 137, 129],⟨areaIndex (2,5,9),true,(312921/1000000)⟩⟩,
   .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [28, 126] ⟨areaIndex (0,2,7),true,(172189/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,4, true⟩,[127, 23, 175, 180, 8, 176],⟨areaIndex (0,4,6),true,(225541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[128, 24, 176, 181, 16, 4, 12],⟨areaIndex (5,6,7),true,(49589/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[129, 25, 177, 182, 168, 20, 141],⟨areaIndex (6,7,9),true,(107317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[51, 155, 37, 183, 12, 50],⟨areaIndex (1,2,6),true,(9347/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[125, 153, 14, 4, 174, 29, 141],⟨areaIndex (4,7,8),true,(19351/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(19351/125000)⟩, ⟨areaIndex (1,2,6),true,(9347/100000)⟩, ⟨areaIndex (6,7,9),true,(107317/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(49589/250000)⟩, ⟨areaIndex (0,4,6),true,(225541/1000000)⟩, ⟨areaIndex (0,2,7),true,(172189/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(312921/1000000)⟩, ⟨areaIndex (1,8,9),true,(230447/500000)⟩, ⟨areaIndex (1,5,7),true,(11609/31250)⟩,
   ⟨areaIndex (1,2,5),true,(383563/1000000)⟩, ⟨areaIndex (0,5,9),true,(402107/1000000)⟩, ⟨areaIndex (0,3,9),true,(222591/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[125, 150, 46, 5, 11, 152, 141],⟨areaIndex (3,7,9),true,(130189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[124, 140, 173, 176, 16, 43, 30],⟨areaIndex (3,7,8),true,(164097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[124, 138, 173, 22, 16, 11, 169],⟨areaIndex (1,2,7),true,(165021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[125, 139, 174, 23, 15, 38],⟨areaIndex (1,7,9),true,(40229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[124, 158, 168, 1, 17, 185, 183],⟨areaIndex (0,4,7),true,(241763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[56, 8, 162, 164, 40, 1],⟨areaIndex (1,6,9),true,(32119/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[57, 9, 163, 165, 173, 12, 150],⟨areaIndex (2,6,9),true,(125653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[45, 7, 152, 157, 187, 11, 43],⟨areaIndex (0,6,7),true,(921/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[118, 143, 32, 148, 164, 119, 34],⟨areaIndex (2,4,8),false,(648687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[57, 146, 9, 148, 13, 183, 1],⟨areaIndex (0,6,8),true,(57809/500000)⟩⟩,
   .regular ⟨.polynomial 42,[167, 12],⟨areaIndex (1,5,9),true,(707167/1000000)⟩⟩, .regular ⟨.polynomial 54,[196, 191, 12],⟨areaIndex (0,1,2),true,(27947/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(27947/100000)⟩, ⟨areaIndex (1,5,9),true,(707167/1000000)⟩, ⟨areaIndex (0,6,8),true,(57809/500000)⟩,
   ⟨areaIndex (2,4,8),false,(648687/1000000)⟩, ⟨areaIndex (0,6,7),true,(921/8000)⟩, ⟨areaIndex (2,6,9),true,(125653/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(32119/250000)⟩, ⟨areaIndex (0,4,7),true,(241763/1000000)⟩, ⟨areaIndex (1,7,9),true,(40229/250000)⟩,
   ⟨areaIndex (1,2,7),true,(165021/1000000)⟩, ⟨areaIndex (3,7,8),true,(164097/1000000)⟩, ⟨areaIndex (3,7,9),true,(130189/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 43,[197, 4, 169],⟨areaIndex (0,1,7),true,(2409/8000)⟩⟩, .regular ⟨.polynomial 44,[198, 34, 7],⟨areaIndex (0,1,9),true,(362083/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 32, 164],⟨areaIndex (1,2,4),true,(197231/500000)⟩⟩, .regular ⟨.polynomial 46,[174, 172, 18],⟨areaIndex (1,5,7),true,(96089/250000)⟩⟩,
   .regular ⟨.polynomial 47,[166, 161, 16],⟨areaIndex (2,4,8),true,(42601/125000)⟩⟩, .regular ⟨.polynomial 48,[157, 15, 154],⟨areaIndex (3,5,7),true,(350097/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 175, 203, 15, 71],⟨areaIndex (1,2,6),true,(1473/15625)⟩⟩, .regular ⟨.polynomial 50,[178, 15, 8, 176, 70],⟨areaIndex (1,6,9),true,(12889/100000)⟩⟩,
   .regular ⟨.polynomial 9,[176, 26, 172, 171, 85],⟨areaIndex (2,4,9),true,(56159/500000)⟩⟩, .regular ⟨.polynomial 11,[186, 156, 10, 161, 131],⟨areaIndex (1,5,8),true,(20891/125000)⟩⟩,
   .regular ⟨.polynomial 51,[185, 157, 29, 162, 137],⟨areaIndex (3,8,9),true,(229201/1000000)⟩⟩, .regular ⟨.polynomial 14,[9, 159, 194, 12, 145],⟨areaIndex (1,7,9),true,(161461/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(161461/1000000)⟩, ⟨areaIndex (3,8,9),true,(229201/1000000)⟩, ⟨areaIndex (1,5,8),true,(20891/125000)⟩,
   ⟨areaIndex (2,4,9),true,(56159/500000)⟩, ⟨areaIndex (1,6,9),true,(12889/100000)⟩, ⟨areaIndex (1,2,6),true,(1473/15625)⟩,
   ⟨areaIndex (3,5,7),true,(350097/1000000)⟩, ⟨areaIndex (2,4,8),true,(42601/125000)⟩, ⟨areaIndex (1,5,7),true,(96089/250000)⟩,
   ⟨areaIndex (1,2,4),true,(197231/500000)⟩, ⟨areaIndex (0,1,9),true,(362083/1000000)⟩, ⟨areaIndex (0,1,7),true,(2409/8000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 16,[9, 198, 175, 209, 185, 204, 143],⟨areaIndex (0,4,6),true,(227173/1000000)⟩⟩, .regular ⟨.polynomial 17,[31, 210, 14, 205, 192, 199, 144],⟨areaIndex (0,6,9),true,(70931/500000)⟩⟩,
   .regular ⟨.polynomial 19,[162, 213, 197, 191, 36, 190, 143],⟨areaIndex (0,5,7),true,(10907/50000)⟩⟩, .regular ⟨.polynomial 52,[183, 11, 170, 24, 178, 191, 92],⟨areaIndex (1,4,7),true,(69317/500000)⟩⟩,
   .regular ⟨.polynomial 25,[214, 21, 17, 208, 38, 9, 155],⟨areaIndex (2,5,6),true,(100383/500000)⟩⟩, .regular ⟨.polynomial 26,[7, 173, 164, 26, 18, 174, 142],⟨areaIndex (2,5,7),true,(127759/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[217, 167, 194, 202, 17, 170, 145],⟨areaIndex (0,3,7),true,(225709/1000000)⟩⟩, .regular ⟨.polynomial 53,[216, 211, 12],⟨areaIndex (0,1,2),true,(17517/62500)⟩⟩,
   .regular ⟨.polynomial 30,[217, 6, 12],⟨areaIndex (0,1,9),true,(45469/125000)⟩⟩, .regular ⟨.polynomial 31,[2, 204, 32],⟨areaIndex (0,3,9),true,(224449/500000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 205, 170],⟨areaIndex (0,5,9),true,(20207/50000)⟩⟩, .regular ⟨.polynomial 33,[16, 194, 6],⟨areaIndex (1,2,5),true,(194019/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(194019/500000)⟩, ⟨areaIndex (0,5,9),true,(20207/50000)⟩, ⟨areaIndex (0,3,9),true,(224449/500000)⟩,
   ⟨areaIndex (0,1,9),true,(45469/125000)⟩, ⟨areaIndex (0,1,2),true,(17517/62500)⟩, ⟨areaIndex (0,3,7),true,(225709/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(127759/1000000)⟩, ⟨areaIndex (2,5,6),true,(100383/500000)⟩, ⟨areaIndex (1,4,7),true,(69317/500000)⟩,
   ⟨areaIndex (0,5,7),true,(10907/50000)⟩, ⟨areaIndex (0,6,9),true,(70931/500000)⟩, ⟨areaIndex (0,4,6),true,(227173/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[151, 25, 171],⟨areaIndex (1,8,9),true,(231841/500000)⟩⟩, .regular ⟨.polynomial 37,[7, 181, 173],⟨areaIndex (2,5,9),true,(313759/1000000)⟩⟩,
   .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [25, 170] ⟨areaIndex (0,2,7),true,(173083/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[171, 20, 219, 224, 12, 23, 9],⟨areaIndex (5,6,7),true,(101103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[172, 21, 220, 225, 211, 16, 184],⟨areaIndex (6,7,9),true,(26909/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[94, 198, 33, 226, 9, 38],⟨areaIndex (1,2,6),true,(94443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[168, 196, 11, 3, 217, 25, 184],⟨areaIndex (4,7,8),true,(9831/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[168, 193, 38, 4, 9, 195, 184],⟨areaIndex (3,7,9),true,(130581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[167, 183, 216, 219, 13, 86, 26],⟨areaIndex (3,7,8),true,(10347/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[167, 181, 216, 18, 13, 9, 212],⟨areaIndex (1,2,7),true,(16583/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[168, 182, 217, 19, 13, 35],⟨areaIndex (1,7,9),true,(161713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[98, 7, 204, 206, 36, 0],⟨areaIndex (1,6,9),true,(8063/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(8063/62500)⟩, ⟨areaIndex (1,7,9),true,(161713/1000000)⟩, ⟨areaIndex (1,2,7),true,(16583/100000)⟩,
   ⟨areaIndex (3,7,8),true,(10347/62500)⟩, ⟨areaIndex (3,7,9),true,(130581/1000000)⟩, ⟨areaIndex (4,7,8),true,(9831/62500)⟩,
   ⟨areaIndex (1,2,6),true,(94443/1000000)⟩, ⟨areaIndex (6,7,9),true,(26909/250000)⟩, ⟨areaIndex (5,6,7),true,(101103/500000)⟩,
   ⟨areaIndex (0,2,7),true,(173083/1000000)⟩, ⟨areaIndex (2,5,9),true,(313759/1000000)⟩, ⟨areaIndex (1,8,9),true,(231841/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[99, 8, 205, 207, 215, 10, 192],⟨areaIndex (2,6,9),true,(125777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[40, 6, 194, 199, 229, 24, 39],⟨areaIndex (0,6,7),true,(57739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[160, 185, 27, 190, 206, 161, 29],⟨areaIndex (2,4,8),false,(324289/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[99, 188, 8, 190, 26, 225, 1],⟨areaIndex (0,6,8),true,(28977/250000)⟩⟩,
   .regular ⟨.polynomial 42,[209, 11],⟨areaIndex (1,5,9),true,(353743/500000)⟩⟩, .regular ⟨.polynomial 54,[238, 233, 11],⟨areaIndex (0,1,2),true,(280443/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[239, 4, 211],⟨areaIndex (0,1,7),true,(150739/500000)⟩⟩, .regular ⟨.polynomial 44,[240, 29, 7],⟨areaIndex (0,1,9),true,(36387/100000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 28, 206],⟨areaIndex (1,2,4),true,(49683/125000)⟩⟩, .regular ⟨.polynomial 46,[216, 214, 17],⟨areaIndex (1,5,7),true,(194103/500000)⟩⟩,
   .regular ⟨.polynomial 47,[208, 203, 15],⟨areaIndex (2,4,8),true,(5364/15625)⟩⟩, .regular ⟨.polynomial 48,[199, 14, 196],⟨areaIndex (3,5,7),true,(5493/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(5493/15625)⟩, ⟨areaIndex (2,4,8),true,(5364/15625)⟩, ⟨areaIndex (1,5,7),true,(194103/500000)⟩,
   ⟨areaIndex (1,2,4),true,(49683/125000)⟩, ⟨areaIndex (0,1,9),true,(36387/100000)⟩, ⟨areaIndex (0,1,7),true,(150739/500000)⟩,
   ⟨areaIndex (0,1,2),true,(280443/1000000)⟩, ⟨areaIndex (1,5,9),true,(353743/500000)⟩, ⟨areaIndex (0,6,8),true,(28977/250000)⟩,
   ⟨areaIndex (2,4,8),false,(324289/500000)⟩, ⟨areaIndex (0,6,7),true,(57739/500000)⟩, ⟨areaIndex (2,6,9),true,(125777/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 49,[6, 217, 245, 14, 113],⟨areaIndex (1,2,6),true,(1893/20000)⟩⟩, .regular ⟨.polynomial 50,[220, 14, 8, 218, 112],⟨areaIndex (1,6,9),true,(4033/31250)⟩⟩,
   .regular ⟨.polynomial 9,[218, 24, 214, 213, 127],⟨areaIndex (2,4,9),true,(28107/250000)⟩⟩, .regular ⟨.polynomial 11,[228, 198, 10, 203, 173],⟨areaIndex (1,5,8),true,(33433/200000)⟩⟩,
   .regular ⟨.polynomial 51,[227, 199, 27, 204, 179],⟨areaIndex (3,8,9),true,(229971/1000000)⟩⟩, .regular ⟨.polynomial 14,[9, 201, 236, 12, 187],⟨areaIndex (1,7,9),true,(161779/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 240, 217, 251, 227, 246, 185],⟨areaIndex (0,4,6),true,(45511/200000)⟩⟩, .regular ⟨.polynomial 17,[29, 252, 14, 247, 234, 241, 186],⟨areaIndex (0,6,9),true,(142009/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[204, 255, 239, 233, 33, 232, 185],⟨areaIndex (0,5,7),true,(109213/500000)⟩⟩, .regular ⟨.polynomial 52,[225, 11, 212, 23, 220, 233, 134],⟨areaIndex (1,4,7),true,(17403/125000)⟩⟩,
   .regular ⟨.polynomial 25,[256, 21, 17, 250, 35, 9, 197],⟨areaIndex (2,5,6),true,(201437/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 215, 206, 25, 18, 216, 184],⟨areaIndex (2,5,7),true,(63951/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(63951/500000)⟩, ⟨areaIndex (2,5,6),true,(201437/1000000)⟩, ⟨areaIndex (1,4,7),true,(17403/125000)⟩,
   ⟨areaIndex (0,5,7),true,(109213/500000)⟩, ⟨areaIndex (0,6,9),true,(142009/1000000)⟩, ⟨areaIndex (0,4,6),true,(45511/200000)⟩,
   ⟨areaIndex (1,7,9),true,(161779/1000000)⟩, ⟨areaIndex (3,8,9),true,(229971/1000000)⟩, ⟨areaIndex (1,5,8),true,(33433/200000)⟩,
   ⟨areaIndex (2,4,9),true,(28107/250000)⟩, ⟨areaIndex (1,6,9),true,(4033/31250)⟩, ⟨areaIndex (1,2,6),true,(1893/20000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[259, 209, 236, 244, 17, 212, 187],⟨areaIndex (0,3,7),true,(225807/1000000)⟩⟩, .regular ⟨.polynomial 53,[258, 253, 12],⟨areaIndex (0,1,2),true,(5613/20000)⟩⟩,
   .regular ⟨.polynomial 30,[259, 6, 12],⟨areaIndex (0,1,9),true,(72813/200000)⟩⟩, .regular ⟨.polynomial 31,[2, 246, 31],⟨areaIndex (0,3,9),true,(112347/250000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 247, 212],⟨areaIndex (0,5,9),true,(202213/500000)⟩⟩, .regular ⟨.polynomial 33,[16, 236, 6],⟨areaIndex (1,2,5),true,(389087/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 222, 214],⟨areaIndex (2,5,9),true,(156951/500000)⟩⟩, .regular ⟨.polynomial 55,[219, 14, 214],⟨areaIndex (3,5,9),true,(415971/1000000)⟩⟩,
   .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [25, 212] ⟨areaIndex (0,2,7),true,(86643/500000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[213, 20, 261, 266, 12, 23, 9],⟨areaIndex (5,6,7),true,(203251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[214, 21, 262, 267, 253, 16, 226],⟨areaIndex (6,7,9),true,(13463/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[136, 240, 33, 268, 9, 37],⟨areaIndex (1,2,6),true,(47347/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(47347/500000)⟩, ⟨areaIndex (6,7,9),true,(13463/125000)⟩, ⟨areaIndex (5,6,7),true,(203251/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(86643/500000)⟩, ⟨areaIndex (3,5,9),true,(415971/1000000)⟩, ⟨areaIndex (2,5,9),true,(156951/500000)⟩,
   ⟨areaIndex (1,2,5),true,(389087/1000000)⟩, ⟨areaIndex (0,5,9),true,(202213/500000)⟩, ⟨areaIndex (0,3,9),true,(112347/250000)⟩,
   ⟨areaIndex (0,1,9),true,(72813/200000)⟩, ⟨areaIndex (0,1,2),true,(5613/20000)⟩, ⟨areaIndex (0,3,7),true,(225807/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[210, 238, 11, 3, 259, 25, 226],⟨areaIndex (4,7,8),true,(15797/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[208, 224, 257, 260, 30, 15, 27],⟨areaIndex (1,7,8),true,(104867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[209, 225, 258, 261, 13, 128, 26],⟨areaIndex (3,7,8),true,(82909/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[209, 223, 258, 18, 13, 9, 254],⟨areaIndex (1,2,7),true,(83023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[210, 224, 259, 19, 13, 35],⟨areaIndex (1,7,9),true,(10113/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[211, 225, 260, 20, 13, 9],⟨areaIndex (3,7,9),true,(8167/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[141, 8, 247, 249, 37, 1],⟨areaIndex (1,6,9),true,(12907/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[142, 9, 248, 250, 258, 12, 235],⟨areaIndex (2,6,9),true,(62899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[41, 7, 237, 242, 272, 25, 40],⟨areaIndex (0,6,7),true,(57789/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[203, 228, 28, 233, 249, 204, 30],⟨areaIndex (2,4,8),false,(324283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[142, 231, 9, 233, 27, 268, 1],⟨areaIndex (0,6,8),true,(115979/1000000)⟩⟩, .regular ⟨.polynomial 42,[252, 12],⟨areaIndex (1,5,9),true,(353777/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(353777/500000)⟩, ⟨areaIndex (0,6,8),true,(115979/1000000)⟩, ⟨areaIndex (2,4,8),false,(324283/500000)⟩,
   ⟨areaIndex (0,6,7),true,(57789/500000)⟩, ⟨areaIndex (2,6,9),true,(62899/500000)⟩, ⟨areaIndex (1,6,9),true,(12907/100000)⟩,
   ⟨areaIndex (3,7,9),true,(8167/62500)⟩, ⟨areaIndex (1,7,9),true,(10113/62500)⟩, ⟨areaIndex (1,2,7),true,(83023/500000)⟩,
   ⟨areaIndex (3,7,8),true,(82909/500000)⟩, ⟨areaIndex (1,7,8),true,(104867/500000)⟩, ⟨areaIndex (4,7,8),true,(15797/100000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 54,[281, 276, 12],⟨areaIndex (0,1,2),true,(140347/500000)⟩⟩, .regular ⟨.polynomial 43,[282, 4, 254],⟨areaIndex (0,1,7),true,(150789/500000)⟩⟩,
   .regular ⟨.polynomial 44,[283, 30, 7],⟨areaIndex (0,1,9),true,(364079/1000000)⟩⟩, .regular ⟨.polynomial 56,[26, 270, 9],⟨areaIndex (0,3,9),true,(449479/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 30, 250],⟨areaIndex (1,2,4),true,(39827/100000)⟩⟩, .regular ⟨.polynomial 46,[260, 258, 19],⟨areaIndex (1,5,7),true,(389251/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 13, 235],⟨areaIndex (1,8,9),true,(232271/500000)⟩⟩, .regular ⟨.polynomial 47,[253, 248, 18],⟨areaIndex (2,4,8),true,(34397/100000)⟩⟩,
   .regular ⟨.polynomial 48,[244, 17, 241],⟨areaIndex (3,5,7),true,(175909/500000)⟩⟩, .regular ⟨.polynomial 49,[8, 262, 290, 17, 158],⟨areaIndex (1,2,6),true,(94749/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[265, 17, 10, 263, 157],⟨areaIndex (1,6,9),true,(3227/25000)⟩⟩, .regular ⟨.polynomial 9,[263, 28, 259, 258, 172],⟨areaIndex (2,4,9),true,(112447/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(112447/1000000)⟩, ⟨areaIndex (1,6,9),true,(3227/25000)⟩, ⟨areaIndex (1,2,6),true,(94749/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(175909/500000)⟩, ⟨areaIndex (2,4,8),true,(34397/100000)⟩, ⟨areaIndex (1,8,9),true,(232271/500000)⟩,
   ⟨areaIndex (1,5,7),true,(389251/1000000)⟩, ⟨areaIndex (1,2,4),true,(39827/100000)⟩, ⟨areaIndex (0,3,9),true,(449479/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(364079/1000000)⟩, ⟨areaIndex (0,1,7),true,(150789/500000)⟩, ⟨areaIndex (0,1,2),true,(140347/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 11,[273, 243, 12, 248, 218],⟨areaIndex (1,5,8),true,(167173/1000000)⟩⟩, .regular ⟨.polynomial 51,[272, 244, 6, 249, 224],⟨areaIndex (3,8,9),true,(230209/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 246, 281, 14, 232],⟨areaIndex (1,7,9),true,(161821/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 247, 282, 31, 233],⟨areaIndex (3,7,9),true,(65343/500000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 286, 263, 297, 273, 292, 231],⟨areaIndex (0,4,6),true,(113829/500000)⟩⟩, .regular ⟨.polynomial 17,[34, 298, 17, 293, 280, 287, 232],⟨areaIndex (0,6,9),true,(35509/250000)⟩⟩,
   .regular ⟨.polynomial 19,[250, 301, 285, 279, 37, 278, 231],⟨areaIndex (0,5,7),true,(109233/500000)⟩⟩, .regular ⟨.polynomial 52,[271, 13, 258, 27, 266, 279, 180],⟨areaIndex (1,4,7),true,(139383/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[302, 24, 20, 296, 39, 10, 243],⟨areaIndex (2,5,6),true,(6299/31250)⟩⟩, .regular ⟨.polynomial 26,[8, 261, 252, 29, 21, 262, 230],⟨areaIndex (2,5,7),true,(63969/500000)⟩⟩,
   .regular ⟨.polynomial 28,[305, 255, 282, 290, 20, 258, 233],⟨areaIndex (0,3,7),true,(112917/500000)⟩⟩, .regular ⟨.polynomial 53,[304, 299, 13],⟨areaIndex (0,1,2),true,(280749/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(280749/1000000)⟩, ⟨areaIndex (0,3,7),true,(112917/500000)⟩, ⟨areaIndex (2,5,7),true,(63969/500000)⟩,
   ⟨areaIndex (2,5,6),true,(6299/31250)⟩, ⟨areaIndex (1,4,7),true,(139383/1000000)⟩, ⟨areaIndex (0,5,7),true,(109233/500000)⟩,
   ⟨areaIndex (0,6,9),true,(35509/250000)⟩, ⟨areaIndex (0,4,6),true,(113829/500000)⟩, ⟨areaIndex (3,7,9),true,(65343/500000)⟩,
   ⟨areaIndex (1,7,9),true,(161821/1000000)⟩, ⟨areaIndex (3,8,9),true,(230209/1000000)⟩, ⟨areaIndex (1,5,8),true,(167173/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 30,[305, 6, 13],⟨areaIndex (0,1,9),true,(91029/250000)⟩⟩, .regular ⟨.polynomial 31,[2, 292, 9],⟨areaIndex (0,3,9),true,(5619/12500)⟩⟩,
   .regular ⟨.polynomial 32,[7, 293, 258],⟨areaIndex (0,5,9),true,(202233/500000)⟩⟩, .regular ⟨.polynomial 33,[17, 282, 6],⟨areaIndex (1,2,5),true,(389317/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 268, 260],⟨areaIndex (2,5,9),true,(156969/500000)⟩⟩, .regular ⟨.polynomial 55,[265, 15, 260],⟨areaIndex (3,5,9),true,(416209/1000000)⟩⟩,
   .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [28, 258] ⟨areaIndex (0,2,7),true,(5417/31250)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[259, 21, 307, 312, 12, 25, 9],⟨areaIndex (5,6,7),true,(8141/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[260, 22, 308, 313, 299, 17, 272],⟨areaIndex (6,7,9),true,(107713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[182, 286, 36, 314, 9, 41],⟨areaIndex (1,2,6),true,(94761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[256, 284, 11, 3, 305, 26, 272],⟨areaIndex (4,7,8),true,(158153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[254, 270, 303, 306, 33, 15, 29],⟨areaIndex (1,7,8),true,(105017/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(105017/500000)⟩, ⟨areaIndex (4,7,8),true,(158153/1000000)⟩, ⟨areaIndex (1,2,6),true,(94761/1000000)⟩,
   ⟨areaIndex (6,7,9),true,(107713/1000000)⟩, ⟨areaIndex (5,6,7),true,(8141/40000)⟩, ⟨areaIndex (0,2,7),true,(5417/31250)⟩,
   ⟨areaIndex (3,5,9),true,(416209/1000000)⟩, ⟨areaIndex (2,5,9),true,(156969/500000)⟩, ⟨areaIndex (1,2,5),true,(389317/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(202233/500000)⟩, ⟨areaIndex (0,3,9),true,(5619/12500)⟩, ⟨areaIndex (0,1,9),true,(91029/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[255, 271, 304, 307, 13, 174, 27],⟨areaIndex (3,7,8),true,(41467/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[255, 269, 304, 18, 13, 9, 300],⟨areaIndex (1,2,7),true,(33219/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[256, 270, 305, 19, 13, 38],⟨areaIndex (1,7,9),true,(80913/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[257, 271, 306, 20, 13, 9],⟨areaIndex (3,7,9),true,(16341/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[187, 8, 293, 295, 40, 1],⟨areaIndex (1,6,9),true,(129083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[188, 9, 294, 296, 304, 12, 281],⟨areaIndex (2,6,9),true,(31451/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[44, 7, 283, 288, 318, 25, 43],⟨areaIndex (0,6,7),true,(28901/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[249, 274, 29, 279, 295, 250, 31],⟨areaIndex (2,4,8),false,(648563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[188, 277, 9, 279, 27, 314, 1],⟨areaIndex (0,6,8),true,(115997/1000000)⟩⟩, .regular ⟨.polynomial 42,[298, 12],⟨areaIndex (1,5,9),true,(707563/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[327, 322, 12],⟨areaIndex (0,1,2),true,(280761/1000000)⟩⟩, .regular ⟨.polynomial 43,[328, 4, 300],⟨areaIndex (0,1,7),true,(75401/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(75401/250000)⟩, ⟨areaIndex (0,1,2),true,(280761/1000000)⟩, ⟨areaIndex (1,5,9),true,(707563/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(115997/1000000)⟩, ⟨areaIndex (2,4,8),false,(648563/1000000)⟩, ⟨areaIndex (0,6,7),true,(28901/250000)⟩,
   ⟨areaIndex (2,6,9),true,(31451/250000)⟩, ⟨areaIndex (1,6,9),true,(129083/1000000)⟩, ⟨areaIndex (3,7,9),true,(16341/125000)⟩,
   ⟨areaIndex (1,7,9),true,(80913/500000)⟩, ⟨areaIndex (1,2,7),true,(33219/200000)⟩, ⟨areaIndex (3,7,8),true,(41467/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 44,[329, 30, 7],⟨areaIndex (0,1,9),true,(364119/1000000)⟩⟩, .regular ⟨.polynomial 56,[26, 316, 9],⟨areaIndex (0,3,9),true,(224781/500000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 30, 296],⟨areaIndex (1,2,4),true,(199239/500000)⟩⟩, .regular ⟨.polynomial 46,[306, 304, 19],⟨areaIndex (1,5,7),true,(15581/40000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 13, 281],⟨areaIndex (1,8,9),true,(23243/50000)⟩⟩, .regular ⟨.polynomial 47,[299, 294, 18],⟨areaIndex (2,4,8),true,(344153/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[290, 17, 287],⟨areaIndex (3,5,7),true,(87967/250000)⟩⟩, .regular ⟨.polynomial 49,[8, 308, 336, 17, 204],⟨areaIndex (1,2,6),true,(47387/500000)⟩⟩,
   .regular ⟨.polynomial 50,[311, 17, 10, 309, 203],⟨areaIndex (1,6,9),true,(32271/250000)⟩⟩, .regular ⟨.polynomial 11,[318, 288, 11, 293, 263],⟨areaIndex (1,5,8),true,(83587/500000)⟩⟩,
   .regular ⟨.polynomial 51,[317, 289, 5, 294, 269],⟨areaIndex (3,8,9),true,(230297/1000000)⟩⟩, .regular ⟨.polynomial 14,[10, 291, 326, 13, 277],⟨areaIndex (1,7,9),true,(40457/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(40457/250000)⟩, ⟨areaIndex (3,8,9),true,(230297/1000000)⟩, ⟨areaIndex (1,5,8),true,(83587/500000)⟩,
   ⟨areaIndex (1,6,9),true,(32271/250000)⟩, ⟨areaIndex (1,2,6),true,(47387/500000)⟩, ⟨areaIndex (3,5,7),true,(87967/250000)⟩,
   ⟨areaIndex (2,4,8),true,(344153/1000000)⟩, ⟨areaIndex (1,8,9),true,(23243/50000)⟩, ⟨areaIndex (1,5,7),true,(15581/40000)⟩,
   ⟨areaIndex (1,2,4),true,(199239/500000)⟩, ⟨areaIndex (0,3,9),true,(224781/500000)⟩, ⟨areaIndex (0,1,9),true,(364119/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 15,[10, 292, 327, 30, 278],⟨areaIndex (3,7,9),true,(26147/200000)⟩⟩, .regular ⟨.polynomial 16,[10, 331, 308, 342, 318, 337, 276],⟨areaIndex (0,4,6),true,(45537/200000)⟩⟩,
   .regular ⟨.polynomial 17,[33, 343, 16, 338, 325, 332, 277],⟨areaIndex (0,6,9),true,(71021/500000)⟩⟩, .regular ⟨.polynomial 19,[295, 346, 330, 324, 36, 323, 276],⟨areaIndex (0,5,7),true,(27309/125000)⟩⟩,
   .regular ⟨.polynomial 52,[316, 12, 303, 26, 311, 324, 225],⟨areaIndex (1,4,7),true,(4357/31250)⟩⟩, .regular ⟨.polynomial 25,[347, 23, 19, 341, 38, 9, 288],⟨areaIndex (2,5,6),true,(40319/200000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 306, 297, 28, 20, 307, 275],⟨areaIndex (2,5,7),true,(25589/200000)⟩⟩, .regular ⟨.polynomial 28,[350, 300, 327, 335, 19, 303, 278],⟨areaIndex (0,3,7),true,(112921/500000)⟩⟩,
   .regular ⟨.polynomial 53,[349, 344, 12],⟨areaIndex (0,1,2),true,(140387/500000)⟩⟩, .regular ⟨.polynomial 30,[350, 6, 12],⟨areaIndex (0,1,9),true,(182063/500000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 337, 9],⟨areaIndex (0,3,9),true,(449577/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 338, 303],⟨areaIndex (0,5,9),true,(50559/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(50559/125000)⟩, ⟨areaIndex (0,3,9),true,(449577/1000000)⟩, ⟨areaIndex (0,1,9),true,(182063/500000)⟩,
   ⟨areaIndex (0,1,2),true,(140387/500000)⟩, ⟨areaIndex (0,3,7),true,(112921/500000)⟩, ⟨areaIndex (2,5,7),true,(25589/200000)⟩,
   ⟨areaIndex (2,5,6),true,(40319/200000)⟩, ⟨areaIndex (1,4,7),true,(4357/31250)⟩, ⟨areaIndex (0,5,7),true,(27309/125000)⟩,
   ⟨areaIndex (0,6,9),true,(71021/500000)⟩, ⟨areaIndex (0,4,6),true,(45537/200000)⟩, ⟨areaIndex (3,7,9),true,(26147/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 33,[16, 327, 6],⟨areaIndex (1,2,5),true,(389369/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 313, 305],⟨areaIndex (2,5,9),true,(62789/200000)⟩⟩,
   .regular ⟨.polynomial 55,[310, 15, 305],⟨areaIndex (3,5,9),true,(416297/1000000)⟩⟩, .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [27, 303] ⟨areaIndex (0,2,7),true,(173359/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[304, 20, 352, 357, 12, 24, 9],⟨areaIndex (5,6,7),true,(101797/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[305, 21, 353, 358, 344, 17, 317],⟨areaIndex (6,7,9),true,(21543/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[227, 331, 35, 359, 9, 40],⟨areaIndex (1,2,6),true,(94777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[301, 329, 11, 3, 350, 25, 317],⟨areaIndex (4,7,8),true,(79101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[299, 315, 348, 351, 32, 15, 28],⟨areaIndex (1,7,8),true,(210113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[300, 316, 349, 352, 13, 219, 26],⟨areaIndex (3,7,8),true,(82939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[300, 314, 349, 18, 13, 9, 345],⟨areaIndex (1,2,7),true,(166107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[301, 315, 350, 19, 13, 37],⟨areaIndex (1,7,9),true,(161829/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(161829/1000000)⟩, ⟨areaIndex (1,2,7),true,(166107/1000000)⟩, ⟨areaIndex (3,7,8),true,(82939/500000)⟩,
   ⟨areaIndex (1,7,8),true,(210113/1000000)⟩, ⟨areaIndex (4,7,8),true,(79101/500000)⟩, ⟨areaIndex (1,2,6),true,(94777/1000000)⟩,
   ⟨areaIndex (6,7,9),true,(21543/200000)⟩, ⟨areaIndex (5,6,7),true,(101797/500000)⟩, ⟨areaIndex (0,2,7),true,(173359/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(416297/1000000)⟩, ⟨areaIndex (2,5,9),true,(62789/200000)⟩, ⟨areaIndex (1,2,5),true,(389369/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[302, 316, 351, 20, 13, 9],⟨areaIndex (3,7,9),true,(523/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[41, 5, 326, 331, 361, 23, 40],⟨areaIndex (0,6,7),true,(11561/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[230, 319, 6, 321, 24, 356, 0],⟨areaIndex (0,6,8),true,(58001/500000)⟩⟩, .regular ⟨.polynomial 42,[340, 9],⟨areaIndex (1,5,9),true,(141513/200000)⟩⟩,
   .regular ⟨.polynomial 54,[369, 364, 9],⟨areaIndex (0,1,2),true,(280777/1000000)⟩⟩, .regular ⟨.polynomial 43,[370, 3, 342],⟨areaIndex (0,1,7),true,(30161/100000)⟩⟩,
   .regular ⟨.polynomial 56,[22, 357, 5],⟨areaIndex (0,3,9),true,(56199/125000)⟩⟩, .regular ⟨.polynomial 45,[8, 26, 337],⟨areaIndex (1,2,4),true,(398531/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[347, 345, 15],⟨areaIndex (1,5,7),true,(194797/500000)⟩⟩, .regular ⟨.polynomial 57,[12, 9, 322],⟨areaIndex (1,8,9),true,(232471/500000)⟩⟩,
   .regular ⟨.polynomial 47,[340, 335, 14],⟨areaIndex (2,4,8),true,(172101/500000)⟩⟩, .regular ⟨.polynomial 48,[331, 13, 328],⟨areaIndex (3,5,7),true,(175939/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(175939/500000)⟩, ⟨areaIndex (2,4,8),true,(172101/500000)⟩, ⟨areaIndex (1,8,9),true,(232471/500000)⟩,
   ⟨areaIndex (1,5,7),true,(194797/500000)⟩, ⟨areaIndex (1,2,4),true,(398531/1000000)⟩, ⟨areaIndex (0,3,9),true,(56199/125000)⟩,
   ⟨areaIndex (0,1,7),true,(30161/100000)⟩, ⟨areaIndex (0,1,2),true,(280777/1000000)⟩, ⟨areaIndex (1,5,9),true,(141513/200000)⟩,
   ⟨areaIndex (0,6,8),true,(58001/500000)⟩, ⟨areaIndex (0,6,7),true,(11561/100000)⟩, ⟨areaIndex (3,7,9),true,(523/4000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 49,[7, 349, 377, 13, 245],⟨areaIndex (1,2,6),true,(4739/50000)⟩⟩, .regular ⟨.polynomial 50,[352, 13, 9, 350, 244],⟨areaIndex (1,6,9),true,(25817/200000)⟩⟩,
   .regular ⟨.polynomial 51,[357, 329, 4, 334, 309],⟨areaIndex (3,8,9),true,(2879/12500)⟩⟩, .regular ⟨.polynomial 15,[8, 331, 366, 24, 317],⟨areaIndex (3,7,9),true,(2043/15625)⟩⟩,
   .regular ⟨.polynomial 16,[8, 370, 347, 381, 357, 376, 315],⟨areaIndex (0,4,6),true,(227691/1000000)⟩⟩, .regular ⟨.polynomial 17,[27, 382, 13, 377, 364, 371, 316],⟨areaIndex (0,6,9),true,(142043/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[354, 9, 341, 19, 349, 362, 263],⟨areaIndex (1,4,7),true,(27887/200000)⟩⟩, .regular ⟨.polynomial 28,[386, 336, 363, 371, 13, 339, 314],⟨areaIndex (0,3,7),true,(225843/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[385, 380, 7],⟨areaIndex (0,1,2),true,(14039/50000)⟩⟩, .regular ⟨.polynomial 30,[386, 3, 7],⟨areaIndex (0,1,9),true,(11379/31250)⟩⟩,
   .regular ⟨.polynomial 31,[2, 373, 6],⟨areaIndex (0,3,9),true,(89919/200000)⟩⟩, .regular ⟨.polynomial 55,[343, 8, 338],⟨areaIndex (3,5,9),true,(1301/3125)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(1301/3125)⟩, ⟨areaIndex (0,3,9),true,(89919/200000)⟩, ⟨areaIndex (0,1,9),true,(11379/31250)⟩,
   ⟨areaIndex (0,1,2),true,(14039/50000)⟩, ⟨areaIndex (0,3,7),true,(225843/1000000)⟩, ⟨areaIndex (1,4,7),true,(27887/200000)⟩,
   ⟨areaIndex (0,6,9),true,(142043/1000000)⟩, ⟨areaIndex (0,4,6),true,(227691/1000000)⟩, ⟨areaIndex (3,7,9),true,(2043/15625)⟩,
   ⟨areaIndex (3,8,9),true,(2879/12500)⟩, ⟨areaIndex (1,6,9),true,(25817/200000)⟩, ⟨areaIndex (1,2,6),true,(4739/50000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [18, 336] ⟨areaIndex (0,2,7),true,(86681/500000)⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[258, 362, 23, 390, 4, 26],⟨areaIndex (1,2,6),true,(94781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[332, 360, 6, 1, 381, 15, 348],⟨areaIndex (4,7,8),true,(19777/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[330, 346, 379, 382, 21, 8, 18],⟨areaIndex (1,7,8),true,(210133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[330, 344, 379, 48, 6, 24],⟨areaIndex (1,7,9),true,(16183/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[331, 345, 380, 49, 6, 5],⟨areaIndex (3,7,9),true,(32689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[326, 273, 369, 370, 374, 252, 18],⟨areaIndex (3,6,7),true,(24251/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[71, 4, 356, 361, 391, 14, 28],⟨areaIndex (0,6,7),true,(28903/250000)⟩⟩,
   .regular ⟨.polynomial 54,[397, 392, 6],⟨areaIndex (0,1,2),true,(280781/1000000)⟩⟩, .regular ⟨.polynomial 43,[398, 1, 370],⟨areaIndex (0,1,7),true,(75403/250000)⟩⟩,
   .regular ⟨.polynomial 56,[14, 385, 4],⟨areaIndex (0,3,9),true,(449599/1000000)⟩⟩, .regular ⟨.polynomial 57,[7, 6, 348],⟨areaIndex (1,8,9),true,(464963/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(464963/1000000)⟩, ⟨areaIndex (0,3,9),true,(449599/1000000)⟩, ⟨areaIndex (0,1,7),true,(75403/250000)⟩,
   ⟨areaIndex (0,1,2),true,(280781/1000000)⟩, ⟨areaIndex (0,6,7),true,(28903/250000)⟩, ⟨areaIndex (3,6,7),true,(24251/200000)⟩,
   ⟨areaIndex (3,7,9),true,(32689/250000)⟩, ⟨areaIndex (1,7,9),true,(16183/100000)⟩, ⟨areaIndex (1,7,8),true,(210133/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(19777/125000)⟩, ⟨areaIndex (1,2,6),true,(94781/1000000)⟩, ⟨areaIndex (0,2,7),true,(86681/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 51,[379, 351, 0, 356, 331],⟨areaIndex (3,8,9),true,(115163/500000)⟩⟩, .regular ⟨.polynomial 15,[2, 353, 388, 13, 339],⟨areaIndex (3,7,9),true,(130757/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[405, 355, 382, 390, 4, 358, 333],⟨areaIndex (0,3,7),true,(56461/250000)⟩⟩, .regular ⟨.polynomial 31,[0, 390, 1],⟨areaIndex (0,3,9),true,(449601/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[360, 3, 355],⟨areaIndex (3,5,9),true,(208163/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[343, 357, 392, 61, 1, 0],⟨areaIndex (3,7,9),true,(65379/500000)⟩⟩,
   .regular ⟨.polynomial 58,[386, 13, 0],⟨areaIndex (1,3,9),true,(96397/250000)⟩⟩, .regular ⟨.polynomial 59,[12, 1, 49],⟨areaIndex (3,6,9),true,(22483/62500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(22483/62500)⟩, ⟨areaIndex (1,3,9),true,(96397/250000)⟩, ⟨areaIndex (3,7,9),true,(65379/500000)⟩,
   ⟨areaIndex (3,5,9),true,(208163/500000)⟩, ⟨areaIndex (0,3,9),true,(449601/1000000)⟩, ⟨areaIndex (0,3,7),true,(56461/250000)⟩,
   ⟨areaIndex (3,7,9),true,(130757/1000000)⟩, ⟨areaIndex (3,8,9),true,(115163/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(280781/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(75403/250000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(50559/125000)⟩,
   ⟨areaIndex (1,2,6),true,(94781/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(96397/250000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(83587/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(325173/500000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(22483/62500)⟩, ⟨areaIndex (6,7,9),true,(21543/200000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlmpStage0
