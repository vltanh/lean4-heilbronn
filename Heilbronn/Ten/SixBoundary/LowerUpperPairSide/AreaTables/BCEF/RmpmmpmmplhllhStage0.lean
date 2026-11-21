module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHLLH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhllhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((167501/1000000),(1031407/4000000)), ((118777/1000000),(113759/500000)), ((280389/500000),(673943/1000000)), ((801167/1000000),(907/1000)), ((118777/1000000),(27989/100000)), ((801167/1000000),(474277/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((142537/250000),(158961/250000)), ((179531/500000),(426657/1000000)), ((690323/1000000),(407921/500000)), ((94229/125000),(826869/1000000)), ((91687/100000),(1)), ((680741/2000000),(28683/62500))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(70725008751/125000000000)⟩, ⟨areaIndex (1,3,5),false,(471809170271/500000000000)⟩, ⟨areaIndex (1,2,8),false,(229524777627/500000000000)⟩,
   ⟨areaIndex (1,2,4),false,(277583/500000)⟩, ⟨areaIndex (1,2,3),false,(251767781/500000000)⟩, ⟨areaIndex (0,8,9),false,(1080064416303/2000000000000)⟩,
   ⟨areaIndex (0,4,9),false,(1623932158797/2000000000000)⟩, ⟨areaIndex (0,4,7),false,(506586453259/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩,
   ⟨areaIndex (0,3,5),false,(781053/1000000)⟩, ⟨areaIndex (0,3,4),false,(378617026759/500000000000)⟩, ⟨areaIndex (0,2,8),false,(2375405919761/4000000000000)⟩,
   ⟨areaIndex (4,7,9),true,(46603355289/400000000000)⟩, ⟨areaIndex (4,7,8),true,(147694403247/1000000000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(14750590249/125000000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(130290728759/250000000000)⟩, ⟨areaIndex (2,5,7),true,(35883039759/250000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(801167/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,5,7),true,(178098458663/500000000000)⟩, ⟨areaIndex (1,4,9),true,(10395578481/15625000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(801167/1000000)⟩, ⟨areaIndex (1,3,4),true,(181245149/250000000)⟩, ⟨areaIndex (1,2,9),true,(11343187283/100000000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(199259781307/400000000000)⟩, ⟨areaIndex (0,5,8),true,(1500252053303/4000000000000)⟩,
   ⟨areaIndex (0,4,9),true,(124834846873/200000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(250518054341/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(444431318341/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(101461777303/500000000000)⟩,
   ⟨areaIndex (0,2,5),true,(609358478529/2000000000000)⟩, ⟨areaIndex (0,2,4),true,(1787229074593/4000000000000)⟩, ⟨areaIndex (0,2,3),true,(130711738037/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(348219124943/2000000000000)⟩, ⟨areaIndex (0,1,8),true,(18527243001/100000000000)⟩, ⟨areaIndex (0,1,7),true,(23650680209/200000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(121382973241/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (70725008751/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (471809170271/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (229524777627/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (277583/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (251767781/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (1080064416303/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (1623932158797/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (506586453259/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (1133259/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (781053/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (378617026759/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (2375405919761/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,7,9) true true
      [((-1),[8, 13]), ((1),[8]), ((1),[4, 13]), ((1),[9, 12]), ((-1),[4, 9]), ((-1),[12])] (46603355289/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,7,8) true true
      [((-1),[8, 11]), ((1),[8]), ((1),[4, 11]), ((1),[9, 10]), ((-1),[4, 9]), ((-1),[10])] (147694403247/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,8,9) false true
      [((1),[10, 13]), ((-1),[2, 13]), ((-1),[11, 12]), ((1),[2, 11])] (14750590249/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (130290728759/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false true
      [((-1),[2, 9]), ((-1),[5, 8]), ((1),[2, 5])] (35883039759/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (801167/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (178098458663/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (10395578481/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (801167/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (181245149/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (11343187283/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (199259781307/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (1500252053303/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (124834846873/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (250518054341/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (444431318341/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (101461777303/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (609358478529/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1787229074593/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (130711738037/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (348219124943/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (18527243001/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (23650680209/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (121382973241/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,8) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,5,7) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 0 2 7 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 0 4 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 4 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 7 0 3 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 8 0 1 3 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 8 1 3 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,2,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,3,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,5,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,2,3) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,2,8) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,2,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 9 1 2 7 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 9 1 3 5 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 7 1 3 5 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,4,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 0 9 1 3 4 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 5 0 2 4 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,2,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[38, 35, 16],⟨areaIndex (0,3,5),true,(561063/1000000)⟩⟩, .regular ⟨.polynomial 0,[10, 39, 17],⟨areaIndex (0,5,8),false,(595053/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[25, 22, 15],⟨areaIndex (2,4,8),true,(166847/500000)⟩⟩, .regular ⟨.polynomial 2,[3, 19, 18],⟨areaIndex (5,7,8),false,(379801/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[53, 20, 42, 34, 13],⟨areaIndex (1,3,8),true,(124301/1000000)⟩⟩, .regular ⟨.polynomial 4,[49, 21, 43, 30, 14],⟨areaIndex (2,3,8),true,(3153/20000)⟩⟩,
   .regular ⟨.polynomial 5,[51, 18, 39, 34, 12],⟨areaIndex (1,7,9),true,(50593/500000)⟩⟩, .regular ⟨.polynomial 6,[48, 2, 27, 56, 47, 36, 11],⟨areaIndex (0,7,8),true,(88507/500000)⟩⟩,
   .regular ⟨.polynomial 7,[20, 57, 41, 39, 44, 37, 15],⟨areaIndex (1,3,9),true,(303513/1000000)⟩⟩, .regular ⟨.polynomial 8,[32, 4, 29, 40, 6, 38, 13],⟨areaIndex (4,7,8),true,(27311/125000)⟩⟩,
   .regular ⟨.polynomial 9,[32, 5, 30, 40, 31, 39, 14],⟨areaIndex (5,7,8),true,(139829/500000)⟩⟩, .regular ⟨.polynomial 9,[33, 6, 31, 41, 32, 40, 7],⟨areaIndex (1,2,3),true,(370767/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(370767/1000000)⟩, ⟨areaIndex (5,7,8),true,(139829/500000)⟩, ⟨areaIndex (4,7,8),true,(27311/125000)⟩,
   ⟨areaIndex (1,3,9),true,(303513/1000000)⟩, ⟨areaIndex (0,7,8),true,(88507/500000)⟩, ⟨areaIndex (1,7,9),true,(50593/500000)⟩,
   ⟨areaIndex (2,3,8),true,(3153/20000)⟩, ⟨areaIndex (1,3,8),true,(124301/1000000)⟩, ⟨areaIndex (5,7,8),false,(379801/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(166847/500000)⟩, ⟨areaIndex (0,5,8),false,(595053/1000000)⟩, ⟨areaIndex (0,3,5),true,(561063/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[11, 32, 28, 53, 50, 34, 10],⟨areaIndex (2,3,7),true,(70917/500000)⟩⟩, .regular ⟨.polynomial 11,[62, 33, 42, 53, 60, 7, 15],⟨areaIndex (0,3,7),true,(22479/125000)⟩⟩,
   .regular ⟨.polynomial 12,[43, 33, 7, 8, 5, 34, 16],⟨areaIndex (3,7,9),true,(60073/500000)⟩⟩, .regular ⟨.polynomial 13,[56, 1, 2],⟨areaIndex (0,2,3),true,(524589/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 8, 36],⟨areaIndex (0,2,8),true,(472937/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 50, 2],⟨areaIndex (0,3,9),true,(196489/500000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 38, 8],⟨areaIndex (2,4,8),true,(50561/125000)⟩⟩, .regular ⟨.polynomial 17,[35, 34, 8],⟨areaIndex (3,5,7),true,(232829/500000)⟩⟩,
   .regular ⟨.polynomial 18,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[32, 41, 13, 62, 3, 45, 35],⟨areaIndex (3,7,9),true,(139977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[31, 38, 57, 60, 70, 23],⟨areaIndex (1,5,8),false,(88479/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[32, 39, 58, 61, 70, 52, 50],⟨areaIndex (1,7,8),true,(25469/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(25469/200000)⟩, ⟨areaIndex (1,5,8),false,(88479/125000)⟩, ⟨areaIndex (3,7,9),true,(139977/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,7),true,(232829/500000)⟩, ⟨areaIndex (2,4,8),true,(50561/125000)⟩,
   ⟨areaIndex (0,3,9),true,(196489/500000)⟩, ⟨areaIndex (0,2,8),true,(472937/1000000)⟩, ⟨areaIndex (0,2,3),true,(524589/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(60073/500000)⟩, ⟨areaIndex (0,3,7),true,(22479/125000)⟩, ⟨areaIndex (2,3,7),true,(70917/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[33, 40, 59, 62, 8, 49],⟨areaIndex (2,3,8),true,(157857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[34, 41, 60, 63, 67, 4],⟨areaIndex (2,5,8),false,(654729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[34, 4, 59, 12, 76, 14, 58],⟨areaIndex (1,2,7),true,(145073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[31, 14, 56, 0, 73, 10, 65],⟨areaIndex (0,7,8),true,(189163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 17, 48, 50, 53, 3],⟨areaIndex (2,3,7),true,(74203/500000)⟩⟩, .regular ⟨.polynomial 19,[70, 15, 0],⟨areaIndex (0,2,3),true,(531161/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[71, 2, 50],⟨areaIndex (0,2,8),true,(242543/500000)⟩⟩, .regular ⟨.polynomial 21,[4, 7, 51],⟨areaIndex (1,2,8),true,(182709/500000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 48, 70, 57, 41],⟨areaIndex (2,3,8),true,(1983/12500)⟩⟩, .regular ⟨.polynomial 22,[53, 78, 9, 72, 1, 66, 38],⟨areaIndex (1,2,7),true,(151987/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[64, 67, 14, 79, 63, 68, 42],⟨areaIndex (1,5,7),true,(178169/500000)⟩⟩, .regular ⟨.polynomial 8,[58, 30, 55, 66, 16, 64, 39],⟨areaIndex (4,7,8),true,(231563/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(231563/1000000)⟩, ⟨areaIndex (1,5,7),true,(178169/500000)⟩, ⟨areaIndex (1,2,7),true,(151987/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(1983/12500)⟩, ⟨areaIndex (1,2,8),true,(182709/500000)⟩, ⟨areaIndex (0,2,8),true,(242543/500000)⟩,
   ⟨areaIndex (0,2,3),true,(531161/1000000)⟩, ⟨areaIndex (2,3,7),true,(74203/500000)⟩, ⟨areaIndex (0,7,8),true,(189163/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(145073/1000000)⟩, ⟨areaIndex (2,5,8),false,(654729/1000000)⟩, ⟨areaIndex (2,3,8),true,(157857/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[66, 56, 52, 2, 31, 58, 13],⟨areaIndex (2,3,7),true,(150437/1000000)⟩⟩, .regular ⟨.polynomial 11,[86, 57, 66, 6, 84, 4, 39],⟨areaIndex (0,3,7),true,(188323/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[79, 0, 1],⟨areaIndex (0,2,3),true,(541683/1000000)⟩⟩, .regular ⟨.polynomial 16,[62, 59, 3],⟨areaIndex (2,4,8),true,(417563/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[57, 55, 4],⟨areaIndex (3,4,7),true,(417563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[50, 57, 76, 79, 88, 70, 6],⟨areaIndex (1,7,8),true,(63681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[51, 58, 77, 80, 3, 67],⟨areaIndex (2,3,8),true,(159893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[47, 6, 72, 9, 89, 12, 81],⟨areaIndex (0,7,8),true,(192983/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[85, 0, 64],⟨areaIndex (0,2,8),true,(244453/500000)⟩⟩, .regular ⟨.polynomial 21,[11, 3, 65],⟨areaIndex (1,2,8),true,(372349/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[66, 91, 4, 85, 0, 79, 51],⟨areaIndex (1,2,7),true,(153189/1000000)⟩⟩, .regular ⟨.polynomial 26,[78, 80, 6, 92, 76, 83, 55],⟨areaIndex (1,4,7),true,(17487/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(17487/50000)⟩, ⟨areaIndex (1,2,7),true,(153189/1000000)⟩, ⟨areaIndex (1,2,8),true,(372349/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(244453/500000)⟩, ⟨areaIndex (0,7,8),true,(192983/1000000)⟩, ⟨areaIndex (2,3,8),true,(159893/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(63681/500000)⟩, ⟨areaIndex (3,4,7),true,(417563/1000000)⟩, ⟨areaIndex (2,4,8),true,(417563/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(541683/1000000)⟩, ⟨areaIndex (0,3,7),true,(188323/1000000)⟩, ⟨areaIndex (2,3,7),true,(150437/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 8,[71, 43, 68, 79, 8, 77, 52],⟨areaIndex (4,7,8),true,(116989/500000)⟩⟩, .regular ⟨.polynomial 24,[79, 69, 65, 2, 44, 71, 26],⟨areaIndex (2,3,7),true,(30119/200000)⟩⟩,
   .regular ⟨.polynomial 11,[99, 70, 79, 5, 97, 7, 52],⟨areaIndex (0,3,7),true,(9471/50000)⟩⟩, .regular ⟨.polynomial 27,[94, 67, 11, 50, 6, 69, 30],⟨areaIndex (0,4,8),true,(70849/200000)⟩⟩,
   .regular ⟨.polynomial 13,[93, 1, 2],⟨areaIndex (0,2,3),true,(271469/500000)⟩⟩, .regular ⟨.polynomial 16,[76, 73, 4],⟨areaIndex (2,4,8),true,(209989/500000)⟩⟩,
   .regular ⟨.polynomial 25,[71, 69, 5],⟨areaIndex (3,4,7),true,(209989/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[65, 72, 3, 93, 102, 84, 7],⟨areaIndex (1,7,8),true,(127633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[65, 72, 91, 94, 3, 81],⟨areaIndex (2,3,8),true,(80021/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[61, 7, 86, 10, 103, 12, 95],⟨areaIndex (0,7,8),true,(193717/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[99, 0, 78],⟨areaIndex (0,2,8),true,(12241/25000)⟩⟩, .regular ⟨.polynomial 21,[12, 3, 79],⟨areaIndex (1,2,8),true,(186911/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(186911/500000)⟩, ⟨areaIndex (0,2,8),true,(12241/25000)⟩, ⟨areaIndex (0,7,8),true,(193717/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(80021/500000)⟩, ⟨areaIndex (1,7,8),true,(127633/1000000)⟩, ⟨areaIndex (3,4,7),true,(209989/500000)⟩,
   ⟨areaIndex (2,4,8),true,(209989/500000)⟩, ⟨areaIndex (0,2,3),true,(271469/500000)⟩, ⟨areaIndex (0,4,8),true,(70849/200000)⟩,
   ⟨areaIndex (0,3,7),true,(9471/50000)⟩, ⟨areaIndex (2,3,7),true,(30119/200000)⟩, ⟨areaIndex (4,7,8),true,(116989/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 22,[80, 105, 4, 99, 0, 93, 65],⟨areaIndex (1,2,7),true,(4799/31250)⟩⟩, .regular ⟨.polynomial 26,[92, 94, 6, 106, 90, 97, 69],⟨areaIndex (1,4,7),true,(175241/500000)⟩⟩,
   .regular ⟨.polynomial 8,[85, 57, 82, 93, 8, 91, 66],⟨areaIndex (4,7,8),true,(29303/125000)⟩⟩, .regular ⟨.polynomial 24,[93, 83, 79, 2, 58, 85, 40],⟨areaIndex (2,3,7),true,(30129/200000)⟩⟩,
   .regular ⟨.polynomial 11,[113, 84, 93, 5, 111, 7, 66],⟨areaIndex (0,3,7),true,(189607/1000000)⟩⟩, .regular ⟨.polynomial 27,[108, 81, 11, 64, 6, 83, 44],⟨areaIndex (0,4,8),true,(177907/500000)⟩⟩,
   .regular ⟨.polynomial 13,[107, 1, 2],⟨areaIndex (0,2,3),true,(21727/40000)⟩⟩, .regular ⟨.polynomial 16,[90, 87, 4],⟨areaIndex (2,4,8),true,(52553/125000)⟩⟩,
   .regular ⟨.polynomial 25,[85, 83, 5],⟨areaIndex (3,4,7),true,(52553/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[79, 86, 3, 107, 116, 98, 7],⟨areaIndex (1,7,8),true,(31931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[79, 86, 105, 108, 3, 95],⟨areaIndex (2,3,8),true,(16007/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[75, 7, 100, 10, 117, 12, 109],⟨areaIndex (0,7,8),true,(96931/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(96931/500000)⟩, ⟨areaIndex (2,3,8),true,(16007/100000)⟩, ⟨areaIndex (1,7,8),true,(31931/250000)⟩,
   ⟨areaIndex (3,4,7),true,(52553/125000)⟩, ⟨areaIndex (2,4,8),true,(52553/125000)⟩, ⟨areaIndex (0,2,3),true,(21727/40000)⟩,
   ⟨areaIndex (0,4,8),true,(177907/500000)⟩, ⟨areaIndex (0,3,7),true,(189607/1000000)⟩, ⟨areaIndex (2,3,7),true,(30129/200000)⟩,
   ⟨areaIndex (4,7,8),true,(29303/125000)⟩, ⟨areaIndex (1,4,7),true,(175241/500000)⟩, ⟨areaIndex (1,2,7),true,(4799/31250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[113, 0, 92],⟨areaIndex (0,2,8),true,(97957/200000)⟩⟩, .regular ⟨.polynomial 21,[12, 3, 93],⟨areaIndex (1,2,8),true,(93573/250000)⟩⟩,
   .regular ⟨.polynomial 22,[94, 119, 4, 113, 0, 107, 79],⟨areaIndex (1,2,7),true,(153691/1000000)⟩⟩, .regular ⟨.polynomial 26,[106, 108, 6, 120, 104, 111, 83],⟨areaIndex (1,4,7),true,(350619/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[99, 71, 96, 107, 8, 105, 80],⟨areaIndex (4,7,8),true,(234507/1000000)⟩⟩, .regular ⟨.polynomial 24,[107, 97, 93, 2, 72, 99, 54],⟨areaIndex (2,3,7),true,(150661/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[127, 98, 107, 5, 125, 7, 80],⟨areaIndex (0,3,7),true,(47411/250000)⟩⟩, .regular ⟨.polynomial 27,[122, 95, 11, 78, 6, 97, 58],⟨areaIndex (0,4,8),true,(71221/200000)⟩⟩,
   .regular ⟨.polynomial 13,[121, 1, 2],⟨areaIndex (0,2,3),true,(135807/250000)⟩⟩, .regular ⟨.polynomial 16,[104, 101, 4],⟨areaIndex (2,4,8),true,(420507/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[99, 97, 5],⟨areaIndex (3,4,7),true,(420507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[93, 100, 3, 121, 130, 112, 7],⟨areaIndex (1,7,8),true,(127741/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(127741/1000000)⟩, ⟨areaIndex (3,4,7),true,(420507/1000000)⟩, ⟨areaIndex (2,4,8),true,(420507/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(135807/250000)⟩, ⟨areaIndex (0,4,8),true,(71221/200000)⟩, ⟨areaIndex (0,3,7),true,(47411/250000)⟩,
   ⟨areaIndex (2,3,7),true,(150661/1000000)⟩, ⟨areaIndex (4,7,8),true,(234507/1000000)⟩, ⟨areaIndex (1,4,7),true,(350619/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(153691/1000000)⟩, ⟨areaIndex (1,2,8),true,(93573/250000)⟩, ⟨areaIndex (0,2,8),true,(97957/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[93, 100, 119, 122, 3, 109],⟨areaIndex (2,3,8),true,(160077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[89, 7, 114, 10, 131, 12, 123],⟨areaIndex (0,7,8),true,(48473/250000)⟩⟩,
   .regular ⟨.polynomial 20,[127, 0, 106],⟨areaIndex (0,2,8),true,(97963/200000)⟩⟩, .regular ⟨.polynomial 21,[12, 3, 107],⟨areaIndex (1,2,8),true,(11701/31250)⟩⟩,
   .regular ⟨.polynomial 22,[108, 133, 4, 127, 0, 121, 93],⟨areaIndex (1,2,7),true,(153723/1000000)⟩⟩, .regular ⟨.polynomial 26,[120, 122, 6, 134, 118, 125, 97],⟨areaIndex (1,4,7),true,(87661/250000)⟩⟩,
   .regular ⟨.polynomial 24,[120, 110, 106, 1, 85, 112, 67],⟨areaIndex (2,3,7),true,(30133/200000)⟩⟩, .regular ⟨.polynomial 11,[140, 111, 120, 4, 138, 6, 93],⟨areaIndex (0,3,7),true,(47413/250000)⟩⟩,
   .regular ⟨.polynomial 27,[135, 108, 10, 91, 5, 110, 71],⟨areaIndex (0,4,8),true,(356159/1000000)⟩⟩, .regular ⟨.polynomial 13,[134, 1, 2],⟨areaIndex (0,2,3),true,(13581/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[104, 111, 1, 132, 141, 123, 4],⟨areaIndex (1,7,8),true,(1996/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[104, 111, 130, 133, 1, 120],⟨areaIndex (2,3,8),true,(80039/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(80039/500000)⟩, ⟨areaIndex (1,7,8),true,(1996/15625)⟩, ⟨areaIndex (0,2,3),true,(13581/25000)⟩,
   ⟨areaIndex (0,4,8),true,(356159/1000000)⟩, ⟨areaIndex (0,3,7),true,(47413/250000)⟩, ⟨areaIndex (2,3,7),true,(30133/200000)⟩,
   ⟨areaIndex (1,4,7),true,(87661/250000)⟩, ⟨areaIndex (1,2,7),true,(153723/1000000)⟩, ⟨areaIndex (1,2,8),true,(11701/31250)⟩,
   ⟨areaIndex (0,2,8),true,(97963/200000)⟩, ⟨areaIndex (0,7,8),true,(48473/250000)⟩, ⟨areaIndex (2,3,8),true,(160077/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[7, 1, 116],⟨areaIndex (1,2,8),true,(374467/1000000)⟩⟩, .regular ⟨.polynomial 22,[117, 142, 2, 136, 0, 130, 102],⟨areaIndex (1,2,7),true,(153731/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 3, 118],⟨areaIndex (1,2,8),true,(14979/40000)⟩⟩, .regular ⟨.polynomial 22,[119, 144, 4, 138, 0, 132, 104],⟨areaIndex (1,2,7),true,(38433/250000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 5, 120],⟨areaIndex (1,2,8),true,(93619/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(93619/250000)⟩, ⟨areaIndex (1,2,7),true,(38433/250000)⟩, ⟨areaIndex (1,2,8),true,(14979/40000)⟩,
   ⟨areaIndex (1,2,7),true,(153731/1000000)⟩, ⟨areaIndex (1,2,8),true,(374467/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(277583/500000)⟩, ⟨areaIndex (1,2,8),true,(93619/250000)⟩,
   ⟨areaIndex (1,2,9),true,(11343187283/100000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(1996/15625)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(80039/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  have hb6 := replay_sound hs hx hr hb5 steps5_checked
  have hb7 := replay_sound hs hx hr hb6 steps6_checked
  have hb8 := replay_sound hs hx hr hb7 steps7_checked
  have hb9 := replay_sound hs hx hr hb8 steps8_checked
  have hsub : exported.all (state8.contains) = true := by decide +kernel
  intro e he
  exact hb9 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhllhStage0
