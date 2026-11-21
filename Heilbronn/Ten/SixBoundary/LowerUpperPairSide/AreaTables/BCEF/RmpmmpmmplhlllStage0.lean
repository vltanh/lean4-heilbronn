module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHLLL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhlllStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((167501/1000000),(1031407/4000000)), ((118777/1000000),(113759/500000)), ((280389/500000),(673943/1000000)), ((801167/1000000),(907/1000)), ((118777/1000000),(27989/100000)), ((801167/1000000),(474277/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((142537/250000),(158961/250000)), ((179531/500000),(426657/1000000)), ((690323/1000000),(407921/500000)), ((94229/125000),(826869/1000000)), ((41687/50000),(91687/100000)), ((680741/2000000),(28683/62500))]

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
  [⟨areaIndex (2,3,5),false,(231312857747/250000000000)⟩, ⟨areaIndex (1,5,7),false,(541143009607/1000000000000)⟩, ⟨areaIndex (1,3,9),false,(847856075757/2000000000000)⟩,
   ⟨areaIndex (1,3,5),false,(471809170271/500000000000)⟩, ⟨areaIndex (1,2,8),false,(229524777627/500000000000)⟩, ⟨areaIndex (1,2,4),false,(277583/500000)⟩,
   ⟨areaIndex (1,2,3),false,(251767781/500000000)⟩, ⟨areaIndex (0,8,9),false,(970437892623/2000000000000)⟩, ⟨areaIndex (0,5,9),false,(71612406411/100000000000)⟩,
   ⟨areaIndex (0,4,9),false,(1485520875057/2000000000000)⟩, ⟨areaIndex (0,3,9),false,(205066322391/400000000000)⟩, ⟨areaIndex (0,3,5),false,(781053/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(378617026759/500000000000)⟩, ⟨areaIndex (0,2,8),false,(2375405919761/4000000000000)⟩, ⟨areaIndex (0,2,5),false,(526385201979/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(2781362676199/4000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(22843519099/100000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(147694403247/1000000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(714828797961/2000000000000)⟩, ⟨areaIndex (2,5,8),true,(130290728759/250000000000)⟩,
   ⟨areaIndex (2,5,7),true,(35883039759/250000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(70758091723/500000000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(801167/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(118777/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(801167/1000000)⟩, ⟨areaIndex (1,3,4),true,(181245149/250000000)⟩, ⟨areaIndex (1,2,9),true,(11343187283/100000000000)⟩,
   ⟨areaIndex (1,2,7),true,(2991525053/25000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(1500252053303/4000000000000)⟩,
   ⟨areaIndex (0,5,7),true,(309770103157/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(751774878037/2000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(236593696211/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(444431318341/1000000000000)⟩,
   ⟨areaIndex (0,2,7),true,(101461777303/500000000000)⟩, ⟨areaIndex (0,2,5),true,(609358478529/2000000000000)⟩, ⟨areaIndex (0,2,4),true,(1787229074593/4000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(130711738037/250000000000)⟩, ⟨areaIndex (0,1,9),true,(320370408683/2000000000000)⟩, ⟨areaIndex (0,1,8),true,(18527243001/100000000000)⟩,
   ⟨areaIndex (0,1,7),true,(23650680209/200000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(121382973241/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (231312857747/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (541143009607/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (847856075757/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (970437892623/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (71612406411/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (1485520875057/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (205066322391/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (526385201979/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (2781362676199/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (5,7,8) true true
      [((-1),[8, 11]), ((1),[5, 8]), ((1),[9, 10]), ((-1),[5, 10])] (22843519099/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,7,8) true true
      [((-1),[8, 11]), ((1),[8]), ((1),[4, 11]), ((1),[9, 10]), ((-1),[4, 9]), ((-1),[10])] (147694403247/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (714828797961/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (70758091723/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (801167/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (118777/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (2991525053/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (1500252053303/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (309770103157/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (751774878037/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (236593696211/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (320370408683/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,2,8) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,8) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (3,5,7) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 2 1 3 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 9 1 2 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 9 1 3 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 0 2 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 0 5 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 2 4 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 2 5 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 7 0 3 5 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 8 0 1 3 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 3 9 0 2 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 9 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,4,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,5,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,2,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 0 9 2 3 7 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 8 0 1 7 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,3,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,5,7,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def terms36 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,4,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,2,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,3,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[48, 44, 23],⟨areaIndex (0,3,5),true,(561063/1000000)⟩⟩, .regular ⟨.polynomial 0,[12, 49, 24],⟨areaIndex (0,5,8),false,(595053/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[47, 45, 18],⟨areaIndex (0,5,9),true,(49577/100000)⟩⟩, .regular ⟨.polynomial 2,[45, 39, 30],⟨areaIndex (1,2,8),true,(305661/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[35, 31, 23],⟨areaIndex (2,4,8),true,(166847/500000)⟩⟩, .regular ⟨.polynomial 4,[28, 27, 22],⟨areaIndex (3,5,7),true,(82887/200000)⟩⟩,
   .regular ⟨.polynomial 5,[65, 29, 54, 45, 17],⟨areaIndex (1,3,8),true,(124301/1000000)⟩⟩, .regular ⟨.polynomial 6,[61, 30, 55, 41, 18],⟨areaIndex (2,3,8),true,(3153/20000)⟩⟩,
   .regular ⟨.polynomial 7,[46, 58, 30, 68, 1, 59, 23],⟨areaIndex (1,7,8),true,(21631/200000)⟩⟩, .regular ⟨.polynomial 8,[36, 64, 0, 58, 5, 52, 16],⟨areaIndex (1,2,7),true,(142023/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[49, 53, 4, 65, 48, 7, 20],⟨areaIndex (1,5,7),true,(182381/500000)⟩⟩, .regular ⟨.polynomial 9,[50, 54, 5, 66, 49, 8, 12],⟨areaIndex (0,3,9),true,(345567/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(345567/1000000)⟩, ⟨areaIndex (1,5,7),true,(182381/500000)⟩, ⟨areaIndex (1,2,7),true,(142023/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(21631/200000)⟩, ⟨areaIndex (2,3,8),true,(3153/20000)⟩, ⟨areaIndex (1,3,8),true,(124301/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(82887/200000)⟩, ⟨areaIndex (2,4,8),true,(166847/500000)⟩, ⟨areaIndex (1,2,8),true,(305661/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(49577/100000)⟩, ⟨areaIndex (0,5,8),false,(595053/1000000)⟩, ⟨areaIndex (0,3,5),true,(561063/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[63, 5, 39, 71, 62, 50, 18],⟨areaIndex (0,7,8),true,(88507/500000)⟩⟩, .regular ⟨.polynomial 11,[29, 72, 56, 52, 10, 51, 15],⟨areaIndex (0,5,7),true,(13511/40000)⟩⟩,
   .regular ⟨.polynomial 12,[45, 7, 41, 54, 9, 52, 20],⟨areaIndex (4,7,8),true,(27311/125000)⟩⟩, .regular ⟨.polynomial 13,[45, 8, 42, 54, 44, 53, 21],⟨areaIndex (5,7,8),true,(139829/500000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 43, 39, 67, 64, 46, 14],⟨areaIndex (2,3,7),true,(70917/500000)⟩⟩, .regular ⟨.polynomial 15,[76, 44, 55, 67, 74, 9, 21],⟨areaIndex (0,3,7),true,(22479/125000)⟩⟩,
   .regular ⟨.polynomial 16,[69, 39, 45, 6, 5, 51, 31],⟨areaIndex (3,7,9),true,(113617/1000000)⟩⟩, .regular ⟨.polynomial 17,[54, 35, 44, 45, 51, 0, 19],⟨areaIndex (4,7,9),true,(96481/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[71, 2, 3],⟨areaIndex (0,2,3),true,(524589/1000000)⟩⟩, .regular ⟨.polynomial 19,[72, 8, 48],⟨areaIndex (0,2,8),true,(472937/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 65, 3],⟨areaIndex (0,3,9),true,(386449/1000000)⟩⟩, .regular ⟨.polynomial 21,[69, 66, 3],⟨areaIndex (0,4,9),true,(70671/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(70671/125000)⟩, ⟨areaIndex (0,3,9),true,(386449/1000000)⟩, ⟨areaIndex (0,2,8),true,(472937/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(524589/1000000)⟩, ⟨areaIndex (4,7,9),true,(96481/1000000)⟩, ⟨areaIndex (3,7,9),true,(113617/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(22479/125000)⟩, ⟨areaIndex (2,3,7),true,(70917/500000)⟩, ⟨areaIndex (5,7,8),true,(139829/500000)⟩,
   ⟨areaIndex (4,7,8),true,(27311/125000)⟩, ⟨areaIndex (0,5,7),true,(13511/40000)⟩, ⟨areaIndex (0,7,8),true,(88507/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[10, 67, 40],⟨areaIndex (0,5,9),true,(20951/40000)⟩⟩, .regular ⟨.polynomial 23,[15, 63, 8],⟨areaIndex (1,2,3),true,(376857/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[57, 53, 11],⟨areaIndex (2,4,8),true,(50561/125000)⟩⟩, .regular ⟨.polynomial 25,[50, 49, 11],⟨areaIndex (3,5,7),true,(232829/500000)⟩⟩,
   .regular ⟨.polynomial 26,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[42, 56, 16, 80, 6, 62, 50],⟨areaIndex (3,7,9),true,(27791/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[41, 53, 74, 78, 45, 44],⟨areaIndex (0,2,8),false,(592429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[42, 54, 75, 79, 43, 78],⟨areaIndex (0,4,8),false,(565833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[43, 55, 76, 80, 90, 35],⟨areaIndex (1,5,8),false,(88479/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[44, 56, 77, 81, 90, 71, 22],⟨areaIndex (1,7,8),true,(25673/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[45, 57, 78, 82, 13, 68],⟨areaIndex (2,3,8),true,(157857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[46, 58, 79, 83, 87, 6],⟨areaIndex (2,5,8),false,(654729/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(654729/1000000)⟩, ⟨areaIndex (2,3,8),true,(157857/1000000)⟩, ⟨areaIndex (1,7,8),true,(25673/200000)⟩,
   ⟨areaIndex (1,5,8),false,(88479/125000)⟩, ⟨areaIndex (0,4,8),false,(565833/1000000)⟩, ⟨areaIndex (0,2,8),false,(592429/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(27791/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,7),true,(232829/500000)⟩,
   ⟨areaIndex (2,4,8),true,(50561/125000)⟩, ⟨areaIndex (1,2,3),true,(376857/1000000)⟩, ⟨areaIndex (0,5,9),true,(20951/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[47, 59, 80, 84, 85, 69, 64],⟨areaIndex (2,8,9),true,(141581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[47, 7, 80, 19, 97, 11, 78],⟨areaIndex (1,2,7),true,(7583/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[44, 21, 76, 0, 94, 16, 86],⟨areaIndex (0,7,8),true,(189163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[3, 23, 66, 69, 73, 4],⟨areaIndex (2,3,7),true,(74203/500000)⟩⟩,
   .regular ⟨.polynomial 27,[91, 22, 0],⟨areaIndex (0,2,3),true,(531161/1000000)⟩⟩, .regular ⟨.polynomial 28,[92, 2, 68],⟨areaIndex (0,2,8),true,(242543/500000)⟩⟩,
   .regular ⟨.polynomial 29,[24, 85, 12],⟨areaIndex (0,3,9),true,(411787/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 9, 70],⟨areaIndex (1,2,8),true,(14921/40000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 67, 92, 78, 55],⟨areaIndex (2,3,8),true,(1983/12500)⟩⟩, .regular ⟨.polynomial 30,[92, 63, 21, 65, 13],⟨areaIndex (4,5,9),true,(108209/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[73, 101, 12, 95, 2, 89, 53],⟨areaIndex (1,2,7),true,(164789/1000000)⟩⟩, .regular ⟨.polynomial 9,[86, 90, 19, 102, 85, 22, 57],⟨areaIndex (1,5,7),true,(48231/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(48231/125000)⟩, ⟨areaIndex (1,2,7),true,(164789/1000000)⟩, ⟨areaIndex (4,5,9),true,(108209/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(1983/12500)⟩, ⟨areaIndex (1,2,8),true,(14921/40000)⟩, ⟨areaIndex (0,3,9),true,(411787/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(242543/500000)⟩, ⟨areaIndex (0,2,3),true,(531161/1000000)⟩, ⟨areaIndex (2,3,7),true,(74203/500000)⟩,
   ⟨areaIndex (0,7,8),true,(189163/1000000)⟩, ⟨areaIndex (1,2,7),true,(7583/50000)⟩, ⟨areaIndex (2,8,9),true,(141581/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[70, 97, 75, 5, 3, 91, 55],⟨areaIndex (2,3,7),true,(77339/500000)⟩⟩, .regular ⟨.polynomial 11,[65, 108, 92, 88, 24, 87, 51],⟨areaIndex (0,5,7),true,(171959/500000)⟩⟩,
   .regular ⟨.polynomial 12,[81, 43, 77, 90, 23, 88, 56],⟨areaIndex (4,7,8),true,(231563/1000000)⟩⟩, .regular ⟨.polynomial 15,[110, 78, 89, 9, 108, 6, 55],⟨areaIndex (0,3,7),true,(188323/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[87, 68, 77, 78, 84, 22, 23],⟨areaIndex (4,7,9),true,(12797/125000)⟩⟩, .regular ⟨.polynomial 18,[104, 1, 4],⟨areaIndex (0,2,3),true,(136481/250000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 97, 24],⟨areaIndex (0,3,9),true,(210139/500000)⟩⟩, .regular ⟨.polynomial 21,[101, 98, 2],⟨areaIndex (0,4,9),true,(571263/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 99, 72],⟨areaIndex (0,5,9),true,(264959/500000)⟩⟩, .regular ⟨.polynomial 24,[88, 84, 6],⟨areaIndex (2,4,8),true,(417563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[27, 85, 19, 109, 3, 91, 79],⟨areaIndex (3,7,9),true,(18047/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[70, 82, 103, 107, 116, 97, 11],⟨areaIndex (1,7,8),true,(32719/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(32719/250000)⟩, ⟨areaIndex (3,7,9),true,(18047/125000)⟩, ⟨areaIndex (2,4,8),true,(417563/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(264959/500000)⟩, ⟨areaIndex (0,4,9),true,(571263/1000000)⟩, ⟨areaIndex (0,3,9),true,(210139/500000)⟩,
   ⟨areaIndex (0,2,3),true,(136481/250000)⟩, ⟨areaIndex (4,7,9),true,(12797/125000)⟩, ⟨areaIndex (0,3,7),true,(188323/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(231563/1000000)⟩, ⟨areaIndex (0,5,7),true,(171959/500000)⟩, ⟨areaIndex (2,3,7),true,(77339/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[71, 83, 104, 108, 6, 94],⟨areaIndex (2,3,8),true,(80199/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, false⟩,[70, 8, 104, 107, 69, 15],⟨areaIndex (5,7,9),false,(250503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[68, 13, 100, 15, 118, 20, 110],⟨areaIndex (0,7,8),true,(1211/6250)⟩⟩, .regular ⟨.polynomial 28,[114, 0, 90],⟨areaIndex (0,2,8),true,(489683/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 107, 5],⟨areaIndex (0,3,9),true,(425699/1000000)⟩⟩, .regular ⟨.polynomial 2,[18, 5, 92],⟨areaIndex (1,2,8),true,(77733/200000)⟩⟩,
   .regular ⟨.polynomial 32,[119, 86, 113, 8, 34],⟨areaIndex (2,4,5),true,(142067/1000000)⟩⟩, .regular ⟨.polynomial 30,[114, 85, 11, 87, 35],⟨areaIndex (4,5,9),true,(109177/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[95, 123, 8, 117, 2, 111, 75],⟨areaIndex (1,2,7),true,(169011/1000000)⟩⟩, .regular ⟨.polynomial 9,[108, 112, 41, 124, 107, 12, 79],⟨areaIndex (1,5,7),true,(193481/500000)⟩⟩,
   .regular ⟨.polynomial 31,[92, 119, 97, 5, 9, 113, 77],⟨areaIndex (2,3,7),true,(157681/1000000)⟩⟩, .regular ⟨.polynomial 11,[87, 130, 114, 110, 14, 109, 73],⟨areaIndex (0,5,7),true,(172633/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(172633/500000)⟩, ⟨areaIndex (2,3,7),true,(157681/1000000)⟩, ⟨areaIndex (1,5,7),true,(193481/500000)⟩,
   ⟨areaIndex (1,2,7),true,(169011/1000000)⟩, ⟨areaIndex (4,5,9),true,(109177/1000000)⟩, ⟨areaIndex (2,4,5),true,(142067/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(77733/200000)⟩, ⟨areaIndex (0,3,9),true,(425699/1000000)⟩, ⟨areaIndex (0,2,8),true,(489683/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(1211/6250)⟩, ⟨areaIndex (5,7,9),false,(250503/1000000)⟩, ⟨areaIndex (2,3,8),true,(80199/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[103, 65, 99, 112, 14, 110, 78],⟨areaIndex (4,7,8),true,(116989/500000)⟩⟩, .regular ⟨.polynomial 15,[132, 100, 111, 9, 130, 12, 77],⟨areaIndex (0,3,7),true,(189707/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[131, 37, 117, 8, 129, 101, 43],⟨areaIndex (1,7,9),true,(114419/1000000)⟩⟩, .regular ⟨.polynomial 17,[110, 91, 100, 101, 8, 16, 46],⟨areaIndex (4,7,9),true,(103309/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[127, 2, 5],⟨areaIndex (0,2,3),true,(550311/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 120, 18],⟨areaIndex (0,3,9),true,(427083/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[124, 121, 2],⟨areaIndex (0,4,9),true,(143049/250000)⟩⟩, .regular ⟨.polynomial 22,[7, 122, 95],⟨areaIndex (0,5,9),true,(265633/500000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 118, 9],⟨areaIndex (1,2,3),true,(104923/250000)⟩⟩, .regular ⟨.polynomial 34,[119, 6, 22],⟨areaIndex (1,3,9),true,(70359/200000)⟩⟩,
   .regular ⟨.polynomial 24,[113, 109, 9],⟨areaIndex (2,4,8),true,(209989/500000)⟩⟩, .regular ⟨.polynomial 35,[55, 24, 21],⟨areaIndex (3,5,9),true,(359531/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(359531/1000000)⟩, ⟨areaIndex (2,4,8),true,(209989/500000)⟩, ⟨areaIndex (1,3,9),true,(70359/200000)⟩,
   ⟨areaIndex (1,2,3),true,(104923/250000)⟩, ⟨areaIndex (0,5,9),true,(265633/500000)⟩, ⟨areaIndex (0,4,9),true,(143049/250000)⟩,
   ⟨areaIndex (0,3,9),true,(427083/1000000)⟩, ⟨areaIndex (0,2,3),true,(550311/1000000)⟩, ⟨areaIndex (4,7,9),true,(103309/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(114419/1000000)⟩, ⟨areaIndex (0,3,7),true,(189707/1000000)⟩, ⟨areaIndex (4,7,8),true,(116989/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 36,[3],⟨areaIndex (1,2,5),true,(104923/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[96, 108, 129, 133, 142, 123, 15],⟨areaIndex (1,7,8),true,(2047/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[97, 109, 130, 134, 9, 120],⟨areaIndex (2,3,8),true,(4023/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[98, 110, 131, 135, 9, 3],⟨areaIndex (3,8,9),true,(46831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, false⟩,[97, 12, 131, 134, 96, 20],⟨areaIndex (5,7,9),false,(125191/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[95, 18, 127, 20, 145, 25, 137],⟨areaIndex (0,7,8),true,(195159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[94, 117, 4, 21, 8, 123, 2],⟨areaIndex (3,7,9),true,(145673/1000000)⟩⟩, .regular ⟨.polynomial 28,[142, 1, 118],⟨areaIndex (0,2,8),true,(245541/500000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 135, 1],⟨areaIndex (0,3,9),true,(21419/50000)⟩⟩, .regular ⟨.polynomial 2,[24, 7, 120],⟨areaIndex (1,2,8),true,(393019/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[141, 112, 15, 114, 62],⟨areaIndex (4,5,9),true,(109331/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 115, 132, 124, 62],⟨areaIndex (2,4,5),true,(28519/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(28519/200000)⟩, ⟨areaIndex (4,5,9),true,(109331/1000000)⟩, ⟨areaIndex (1,2,8),true,(393019/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(21419/50000)⟩, ⟨areaIndex (0,2,8),true,(245541/500000)⟩, ⟨areaIndex (3,7,9),true,(145673/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(195159/1000000)⟩, ⟨areaIndex (5,7,9),false,(125191/500000)⟩, ⟨areaIndex (3,8,9),true,(46831/500000)⟩,
   ⟨areaIndex (2,3,8),true,(4023/25000)⟩, ⟨areaIndex (1,7,8),true,(2047/15625)⟩, ⟨areaIndex (1,2,5),true,(104923/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 8,[123, 151, 10, 145, 2, 139, 103],⟨areaIndex (1,2,7),true,(16991/100000)⟩⟩, .regular ⟨.polynomial 9,[136, 140, 69, 152, 135, 17, 107],⟨areaIndex (1,5,7),true,(387207/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[120, 147, 125, 5, 11, 141, 105],⟨areaIndex (2,3,7),true,(31659/200000)⟩⟩, .regular ⟨.polynomial 11,[115, 158, 142, 138, 19, 137, 101],⟨areaIndex (0,5,7),true,(172781/500000)⟩⟩,
   .regular ⟨.polynomial 12,[131, 93, 127, 140, 17, 138, 106],⟨areaIndex (4,7,8),true,(29303/125000)⟩⟩, .regular ⟨.polynomial 15,[160, 128, 139, 9, 158, 14, 105],⟨areaIndex (0,3,7),true,(1521/8000)⟩⟩,
   .regular ⟨.polynomial 33,[159, 65, 145, 8, 157, 129, 71],⟨areaIndex (1,7,9),true,(115103/1000000)⟩⟩, .regular ⟨.polynomial 17,[138, 119, 128, 129, 7, 12, 74],⟨areaIndex (4,7,9),true,(103597/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[155, 2, 5],⟨areaIndex (0,2,3),true,(551343/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 148, 14],⟨areaIndex (0,3,9),true,(214399/500000)⟩⟩,
   .regular ⟨.polynomial 21,[152, 149, 2],⟨areaIndex (0,4,9),true,(143121/250000)⟩⟩, .regular ⟨.polynomial 22,[7, 150, 123],⟨areaIndex (0,5,9),true,(265781/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(265781/500000)⟩, ⟨areaIndex (0,4,9),true,(143121/250000)⟩, ⟨areaIndex (0,3,9),true,(214399/500000)⟩,
   ⟨areaIndex (0,2,3),true,(551343/1000000)⟩, ⟨areaIndex (4,7,9),true,(103597/1000000)⟩, ⟨areaIndex (1,7,9),true,(115103/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(1521/8000)⟩, ⟨areaIndex (4,7,8),true,(29303/125000)⟩, ⟨areaIndex (0,5,7),true,(172781/500000)⟩,
   ⟨areaIndex (2,3,7),true,(31659/200000)⟩, ⟨areaIndex (1,5,7),true,(387207/1000000)⟩, ⟨areaIndex (1,2,7),true,(16991/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[11, 146, 9],⟨areaIndex (1,2,3),true,(84241/200000)⟩⟩, .regular ⟨.polynomial 34,[147, 6, 18],⟨areaIndex (1,3,9),true,(22111/62500)⟩⟩,
   .regular ⟨.polynomial 24,[141, 137, 9],⟨areaIndex (2,4,8),true,(52553/125000)⟩⟩, .regular ⟨.polynomial 35,[83, 20, 22],⟨areaIndex (3,5,9),true,(360949/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3],⟨areaIndex (1,2,5),true,(84241/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[124, 136, 157, 161, 170, 151, 15],⟨areaIndex (1,7,8),true,(65519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[125, 137, 158, 162, 9, 148],⟨areaIndex (2,3,8),true,(161043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[126, 138, 159, 163, 9, 3],⟨areaIndex (3,8,9),true,(18807/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, false⟩,[125, 12, 159, 162, 124, 21],⟨areaIndex (5,7,9),false,(250363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[123, 18, 155, 20, 173, 25, 165],⟨areaIndex (0,7,8),true,(19553/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[122, 145, 4, 21, 8, 151, 2],⟨areaIndex (3,7,9),true,(73107/500000)⟩⟩, .regular ⟨.polynomial 28,[170, 1, 146],⟨areaIndex (0,2,8),true,(491453/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(491453/1000000)⟩, ⟨areaIndex (3,7,9),true,(73107/500000)⟩, ⟨areaIndex (0,7,8),true,(19553/100000)⟩,
   ⟨areaIndex (5,7,9),false,(250363/1000000)⟩, ⟨areaIndex (3,8,9),true,(18807/200000)⟩, ⟨areaIndex (2,3,8),true,(161043/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(65519/500000)⟩, ⟨areaIndex (1,2,5),true,(84241/200000)⟩, ⟨areaIndex (3,5,9),true,(360949/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(52553/125000)⟩, ⟨areaIndex (1,3,9),true,(22111/62500)⟩, ⟨areaIndex (1,2,3),true,(84241/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 29,[18, 163, 1],⟨areaIndex (0,3,9),true,(429339/1000000)⟩⟩, .regular ⟨.polynomial 2,[24, 7, 148],⟨areaIndex (1,2,8),true,(98487/250000)⟩⟩,
   .regular ⟨.polynomial 30,[169, 140, 15, 142, 90],⟨areaIndex (4,5,9),true,(54689/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 143, 160, 152, 90],⟨areaIndex (2,4,5),true,(71397/500000)⟩⟩,
   .regular ⟨.polynomial 8,[151, 179, 10, 173, 2, 167, 131],⟨areaIndex (1,2,7),true,(85051/500000)⟩⟩, .regular ⟨.polynomial 9,[164, 168, 97, 180, 163, 17, 135],⟨areaIndex (1,5,7),true,(19363/50000)⟩⟩,
   .regular ⟨.polynomial 31,[148, 175, 153, 5, 11, 169, 133],⟨areaIndex (2,3,7),true,(158503/1000000)⟩⟩, .regular ⟨.polynomial 11,[143, 186, 170, 166, 19, 165, 129],⟨areaIndex (0,5,7),true,(345627/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[159, 121, 155, 168, 17, 166, 134],⟨areaIndex (4,7,8),true,(234507/1000000)⟩⟩, .regular ⟨.polynomial 15,[188, 156, 167, 9, 186, 14, 133],⟨areaIndex (0,3,7),true,(23779/125000)⟩⟩,
   .regular ⟨.polynomial 33,[187, 93, 173, 8, 185, 157, 99],⟨areaIndex (1,7,9),true,(7203/62500)⟩⟩, .regular ⟨.polynomial 17,[166, 147, 156, 157, 7, 12, 102],⟨areaIndex (4,7,9),true,(51857/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(51857/500000)⟩, ⟨areaIndex (1,7,9),true,(7203/62500)⟩, ⟨areaIndex (0,3,7),true,(23779/125000)⟩,
   ⟨areaIndex (4,7,8),true,(234507/1000000)⟩, ⟨areaIndex (0,5,7),true,(345627/1000000)⟩, ⟨areaIndex (2,3,7),true,(158503/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(19363/50000)⟩, ⟨areaIndex (1,2,7),true,(85051/500000)⟩, ⟨areaIndex (2,4,5),true,(71397/500000)⟩,
   ⟨areaIndex (4,5,9),true,(54689/500000)⟩, ⟨areaIndex (1,2,8),true,(98487/250000)⟩, ⟨areaIndex (0,3,9),true,(429339/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 18,[183, 2, 5],⟨areaIndex (0,2,3),true,(275829/500000)⟩⟩, .regular ⟨.polynomial 20,[3, 176, 14],⟨areaIndex (0,3,9),true,(214723/500000)⟩⟩,
   .regular ⟨.polynomial 21,[180, 177, 2],⟨areaIndex (0,4,9),true,(572601/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 178, 151],⟨areaIndex (0,5,9),true,(531627/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 174, 9],⟨areaIndex (1,2,3),true,(84321/200000)⟩⟩, .regular ⟨.polynomial 34,[175, 6, 18],⟨areaIndex (1,3,9),true,(177231/500000)⟩⟩,
   .regular ⟨.polynomial 24,[169, 165, 9],⟨areaIndex (2,4,8),true,(420507/1000000)⟩⟩, .regular ⟨.polynomial 35,[111, 20, 22],⟨areaIndex (3,5,9),true,(361509/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3],⟨areaIndex (1,2,5),true,(84321/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[152, 164, 185, 189, 198, 179, 15],⟨areaIndex (1,7,8),true,(32761/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[153, 165, 186, 190, 9, 176],⟨areaIndex (2,3,8),true,(4027/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[154, 166, 187, 191, 9, 3],⟨areaIndex (3,8,9),true,(94179/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(94179/1000000)⟩, ⟨areaIndex (2,3,8),true,(4027/25000)⟩, ⟨areaIndex (1,7,8),true,(32761/250000)⟩,
   ⟨areaIndex (1,2,5),true,(84321/200000)⟩, ⟨areaIndex (3,5,9),true,(361509/1000000)⟩, ⟨areaIndex (2,4,8),true,(420507/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(177231/500000)⟩, ⟨areaIndex (1,2,3),true,(84321/200000)⟩, ⟨areaIndex (0,5,9),true,(531627/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(572601/1000000)⟩, ⟨areaIndex (0,3,9),true,(214723/500000)⟩, ⟨areaIndex (0,2,3),true,(275829/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,5,9, false⟩,[153, 12, 187, 190, 152, 21],⟨areaIndex (5,7,9),false,(250357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[151, 18, 183, 20, 201, 25, 193],⟨areaIndex (0,7,8),true,(195637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[150, 173, 4, 21, 8, 179, 2],⟨areaIndex (3,7,9),true,(146407/1000000)⟩⟩, .regular ⟨.polynomial 28,[198, 1, 174],⟨areaIndex (0,2,8),true,(12289/25000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 191, 1],⟨areaIndex (0,3,9),true,(429639/1000000)⟩⟩, .regular ⟨.polynomial 2,[24, 7, 176],⟨areaIndex (1,2,8),true,(197073/500000)⟩⟩,
   .regular ⟨.polynomial 30,[197, 168, 15, 170, 118],⟨areaIndex (4,5,9),true,(109397/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 171, 188, 180, 118],⟨areaIndex (2,4,5),true,(71423/500000)⟩⟩,
   .regular ⟨.polynomial 8,[179, 207, 10, 201, 2, 195, 159],⟨areaIndex (1,2,7),true,(170143/1000000)⟩⟩, .regular ⟨.polynomial 9,[192, 196, 125, 208, 191, 17, 163],⟨areaIndex (1,5,7),true,(48409/125000)⟩⟩,
   .regular ⟨.polynomial 31,[176, 203, 181, 5, 11, 197, 161],⟨areaIndex (2,3,7),true,(158567/1000000)⟩⟩, .regular ⟨.polynomial 11,[171, 214, 198, 194, 19, 193, 157],⟨areaIndex (0,5,7),true,(345641/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(345641/1000000)⟩, ⟨areaIndex (2,3,7),true,(158567/1000000)⟩, ⟨areaIndex (1,5,7),true,(48409/125000)⟩,
   ⟨areaIndex (1,2,7),true,(170143/1000000)⟩, ⟨areaIndex (2,4,5),true,(71423/500000)⟩, ⟨areaIndex (4,5,9),true,(109397/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(197073/500000)⟩, ⟨areaIndex (0,3,9),true,(429639/1000000)⟩, ⟨areaIndex (0,2,8),true,(12289/25000)⟩,
   ⟨areaIndex (3,7,9),true,(146407/1000000)⟩, ⟨areaIndex (0,7,8),true,(195637/1000000)⟩, ⟨areaIndex (5,7,9),false,(250357/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 12,[187, 149, 183, 196, 17, 194, 162],⟨areaIndex (4,7,8),true,(117261/500000)⟩⟩, .regular ⟨.polynomial 15,[216, 184, 195, 9, 214, 14, 161],⟨areaIndex (0,3,7),true,(190263/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[215, 121, 201, 8, 213, 185, 127],⟨areaIndex (1,7,9),true,(1441/12500)⟩⟩, .regular ⟨.polynomial 17,[194, 175, 184, 185, 7, 12, 130],⟨areaIndex (4,7,9),true,(103753/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[211, 2, 5],⟨areaIndex (0,2,3),true,(551753/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 204, 14],⟨areaIndex (0,3,9),true,(42967/100000)⟩⟩,
   .regular ⟨.polynomial 21,[208, 205, 2],⟨areaIndex (0,4,9),true,(3579/6250)⟩⟩, .regular ⟨.polynomial 22,[7, 206, 179],⟨areaIndex (0,5,9),true,(531641/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 202, 9],⟨areaIndex (1,2,3),true,(42171/100000)⟩⟩, .regular ⟨.polynomial 34,[203, 6, 18],⟨areaIndex (1,3,9),true,(354687/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[197, 193, 9],⟨areaIndex (2,4,8),true,(210261/500000)⟩⟩, .regular ⟨.polynomial 35,[139, 20, 22],⟨areaIndex (3,5,9),true,(90427/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(90427/250000)⟩, ⟨areaIndex (2,4,8),true,(210261/500000)⟩, ⟨areaIndex (1,3,9),true,(354687/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(42171/100000)⟩, ⟨areaIndex (0,5,9),true,(531641/1000000)⟩, ⟨areaIndex (0,4,9),true,(3579/6250)⟩,
   ⟨areaIndex (0,3,9),true,(42967/100000)⟩, ⟨areaIndex (0,2,3),true,(551753/1000000)⟩, ⟨areaIndex (4,7,9),true,(103753/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(1441/12500)⟩, ⟨areaIndex (0,3,7),true,(190263/1000000)⟩, ⟨areaIndex (4,7,8),true,(117261/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[3],⟨areaIndex (1,2,5),true,(42171/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[180, 192, 213, 217, 226, 207, 15],⟨areaIndex (1,7,8),true,(26209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[181, 193, 214, 218, 9, 204],⟨areaIndex (2,3,8),true,(40273/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[182, 194, 215, 219, 9, 3],⟨areaIndex (3,8,9),true,(94229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, false⟩,[181, 12, 215, 218, 180, 21],⟨areaIndex (5,7,9),false,(50071/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[179, 18, 211, 20, 229, 25, 221],⟨areaIndex (0,7,8),true,(48917/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[178, 201, 4, 21, 8, 207, 2],⟨areaIndex (3,7,9),true,(146471/1000000)⟩⟩, .regular ⟨.polynomial 28,[226, 1, 202],⟨areaIndex (0,2,8),true,(491591/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 219, 1],⟨areaIndex (0,3,9),true,(214867/500000)⟩⟩, .regular ⟨.polynomial 2,[24, 7, 204],⟨areaIndex (1,2,8),true,(98547/250000)⟩⟩,
   .regular ⟨.polynomial 30,[225, 196, 15, 198, 146],⟨areaIndex (4,5,9),true,(27351/250000)⟩⟩, .regular ⟨.polynomial 37,[10, 199, 216, 208, 146],⟨areaIndex (2,4,5),true,(7143/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(7143/50000)⟩, ⟨areaIndex (4,5,9),true,(27351/250000)⟩, ⟨areaIndex (1,2,8),true,(98547/250000)⟩,
   ⟨areaIndex (0,3,9),true,(214867/500000)⟩, ⟨areaIndex (0,2,8),true,(491591/1000000)⟩, ⟨areaIndex (3,7,9),true,(146471/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(48917/250000)⟩, ⟨areaIndex (5,7,9),false,(50071/200000)⟩, ⟨areaIndex (3,8,9),true,(94229/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(40273/250000)⟩, ⟨areaIndex (1,7,8),true,(26209/200000)⟩, ⟨areaIndex (1,2,5),true,(42171/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 8,[207, 235, 10, 229, 2, 223, 187],⟨areaIndex (1,2,7),true,(21269/125000)⟩⟩, .regular ⟨.polynomial 9,[220, 224, 153, 236, 219, 17, 191],⟨areaIndex (1,5,7),true,(15491/40000)⟩⟩,
   .regular ⟨.polynomial 31,[204, 231, 209, 5, 11, 225, 189],⟨areaIndex (2,3,7),true,(39647/250000)⟩⟩, .regular ⟨.polynomial 12,[214, 176, 210, 223, 16, 221, 189],⟨areaIndex (4,7,8),true,(9381/40000)⟩⟩,
   .regular ⟨.polynomial 15,[243, 211, 222, 8, 241, 13, 188],⟨areaIndex (0,3,7),true,(190273/1000000)⟩⟩, .regular ⟨.polynomial 33,[242, 148, 228, 7, 240, 212, 154],⟨areaIndex (1,7,9),true,(57643/500000)⟩⟩,
   .regular ⟨.polynomial 17,[221, 202, 211, 212, 6, 11, 157],⟨areaIndex (4,7,9),true,(51883/500000)⟩⟩, .regular ⟨.polynomial 18,[238, 2, 4],⟨areaIndex (0,2,3),true,(68973/125000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 231, 13],⟨areaIndex (0,3,9),true,(26859/62500)⟩⟩, .regular ⟨.polynomial 21,[235, 232, 2],⟨areaIndex (0,4,9),true,(572653/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 228, 7],⟨areaIndex (1,2,3),true,(21087/50000)⟩⟩, .regular ⟨.polynomial 34,[229, 5, 16],⟨areaIndex (1,3,9),true,(354757/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(354757/1000000)⟩, ⟨areaIndex (1,2,3),true,(21087/50000)⟩, ⟨areaIndex (0,4,9),true,(572653/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(26859/62500)⟩, ⟨areaIndex (0,2,3),true,(68973/125000)⟩, ⟨areaIndex (4,7,9),true,(51883/500000)⟩,
   ⟨areaIndex (1,7,9),true,(57643/500000)⟩, ⟨areaIndex (0,3,7),true,(190273/1000000)⟩, ⟨areaIndex (4,7,8),true,(9381/40000)⟩,
   ⟨areaIndex (2,3,7),true,(39647/250000)⟩, ⟨areaIndex (1,5,7),true,(15491/40000)⟩, ⟨areaIndex (1,2,7),true,(21269/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 38,[216, 214, 8],⟨areaIndex (3,4,7),true,(16821/40000)⟩⟩, .regular ⟨.polynomial 35,[165, 18, 20],⟨areaIndex (3,5,9),true,(180887/500000)⟩⟩,
   .regular ⟨.polynomial 36,[3],⟨areaIndex (1,2,5),true,(21087/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[206, 218, 239, 243, 252, 233, 13],⟨areaIndex (1,7,8),true,(65523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[207, 219, 240, 244, 8, 230],⟨areaIndex (2,3,8),true,(32219/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[208, 220, 241, 245, 8, 3],⟨areaIndex (3,8,9),true,(47123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, false⟩,[207, 11, 241, 244, 206, 19],⟨areaIndex (5,7,9),false,(125177/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[205, 16, 237, 18, 255, 23, 247],⟨areaIndex (0,7,8),true,(97839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[204, 227, 4, 19, 8, 233, 2],⟨areaIndex (3,7,9),true,(146491/1000000)⟩⟩, .regular ⟨.polynomial 28,[252, 1, 228],⟨areaIndex (0,2,8),true,(491601/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 245, 1],⟨areaIndex (0,3,9),true,(107441/250000)⟩⟩, .regular ⟨.polynomial 2,[22, 7, 230],⟨areaIndex (1,2,8),true,(197099/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(197099/500000)⟩, ⟨areaIndex (0,3,9),true,(107441/250000)⟩, ⟨areaIndex (0,2,8),true,(491601/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(146491/1000000)⟩, ⟨areaIndex (0,7,8),true,(97839/500000)⟩, ⟨areaIndex (5,7,9),false,(125177/500000)⟩,
   ⟨areaIndex (3,8,9),true,(47123/500000)⟩, ⟨areaIndex (2,3,8),true,(32219/200000)⟩, ⟨areaIndex (1,7,8),true,(65523/500000)⟩,
   ⟨areaIndex (1,2,5),true,(21087/50000)⟩, ⟨areaIndex (3,5,9),true,(180887/500000)⟩, ⟨areaIndex (3,4,7),true,(16821/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 30,[251, 222, 14, 224, 172],⟨areaIndex (4,5,9),true,(54703/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 225, 242, 234, 172],⟨areaIndex (2,4,5),true,(8929/62500)⟩⟩,
   .regular ⟨.polynomial 8,[233, 261, 10, 255, 2, 249, 213],⟨areaIndex (1,2,7),true,(85077/500000)⟩⟩, .regular ⟨.polynomial 31,[229, 256, 234, 4, 10, 250, 214],⟨areaIndex (2,3,7),true,(79297/500000)⟩⟩,
   .regular ⟨.polynomial 15,[267, 235, 246, 6, 265, 11, 212],⟨areaIndex (0,3,7),true,(47569/250000)⟩⟩, .regular ⟨.polynomial 33,[266, 172, 252, 5, 264, 236, 178],⟨areaIndex (1,7,9),true,(14411/125000)⟩⟩,
   .regular ⟨.polynomial 17,[245, 226, 235, 236, 4, 9, 181],⟨areaIndex (4,7,9),true,(103769/1000000)⟩⟩, .regular ⟨.polynomial 18,[262, 2, 3],⟨areaIndex (0,2,3),true,(551793/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 255, 11],⟨areaIndex (0,3,9),true,(429767/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 17, 240],⟨areaIndex (1,2,8),true,(1971/5000)⟩⟩,
   .regular ⟨.polynomial 34,[252, 4, 13],⟨areaIndex (1,3,9),true,(354779/1000000)⟩⟩, .regular ⟨.polynomial 35,[187, 14, 16],⟨areaIndex (3,5,9),true,(72359/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(72359/200000)⟩, ⟨areaIndex (1,3,9),true,(354779/1000000)⟩, ⟨areaIndex (1,2,8),true,(1971/5000)⟩,
   ⟨areaIndex (0,3,9),true,(429767/1000000)⟩, ⟨areaIndex (0,2,3),true,(551793/1000000)⟩, ⟨areaIndex (4,7,9),true,(103769/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(14411/125000)⟩, ⟨areaIndex (0,3,7),true,(47569/250000)⟩, ⟨areaIndex (2,3,7),true,(79297/500000)⟩,
   ⟨areaIndex (1,2,7),true,(85077/500000)⟩, ⟨areaIndex (2,4,5),true,(8929/62500)⟩, ⟨areaIndex (4,5,9),true,(54703/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[227, 239, 260, 264, 4, 250],⟨areaIndex (2,3,8),true,(20137/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[228, 240, 261, 265, 4, 1],⟨areaIndex (3,8,9),true,(94251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, false⟩,[227, 7, 261, 264, 226, 13],⟨areaIndex (5,7,9),false,(250353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[225, 11, 257, 12, 275, 17, 267],⟨areaIndex (0,7,8),true,(195681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[224, 247, 24, 13, 5, 253, 2],⟨areaIndex (3,7,9),true,(73249/500000)⟩⟩, .regular ⟨.polynomial 28,[272, 1, 248],⟨areaIndex (0,2,8),true,(122901/250000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 265, 1],⟨areaIndex (0,3,9),true,(214887/500000)⟩⟩, .regular ⟨.polynomial 40,[261, 13, 2],⟨areaIndex (1,3,9),true,(177393/500000)⟩⟩,
   .regular ⟨.polynomial 8,[251, 279, 28, 273, 10, 267, 231],⟨areaIndex (1,2,7),true,(34031/200000)⟩⟩, .regular ⟨.polynomial 31,[247, 274, 252, 2, 8, 268, 232],⟨areaIndex (2,3,7),true,(39649/250000)⟩⟩,
   .regular ⟨.polynomial 18,[277, 17, 0],⟨areaIndex (0,2,3),true,(110359/200000)⟩⟩, .regular ⟨.polynomial 39,[2, 31, 254],⟨areaIndex (1,2,8),true,(394201/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(394201/1000000)⟩, ⟨areaIndex (0,2,3),true,(110359/200000)⟩, ⟨areaIndex (2,3,7),true,(39649/250000)⟩,
   ⟨areaIndex (1,2,7),true,(34031/200000)⟩, ⟨areaIndex (1,3,9),true,(177393/500000)⟩, ⟨areaIndex (0,3,9),true,(214887/500000)⟩,
   ⟨areaIndex (0,2,8),true,(122901/250000)⟩, ⟨areaIndex (3,7,9),true,(73249/500000)⟩, ⟨areaIndex (0,7,8),true,(195681/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(250353/1000000)⟩, ⟨areaIndex (3,8,9),true,(94251/1000000)⟩, ⟨areaIndex (2,3,8),true,(20137/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 35,[200, 7, 9],⟨areaIndex (3,5,9),true,(361803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[240, 252, 273, 277, 2, 263],⟨areaIndex (2,3,8),true,(161097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[241, 253, 274, 278, 7, 1],⟨areaIndex (3,8,9),true,(94253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[237, 5, 269, 6, 287, 9, 279],⟨areaIndex (0,7,8),true,(97841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[236, 259, 36, 7, 8, 265, 1],⟨areaIndex (3,7,9),true,(293/2000)⟩⟩, .regular ⟨.polynomial 28,[284, 1, 260],⟨areaIndex (0,2,8),true,(98321/200000)⟩⟩,
   .regular ⟨.polynomial 29,[25, 277, 1],⟨areaIndex (0,3,9),true,(26861/62500)⟩⟩, .regular ⟨.polynomial 40,[273, 25, 2],⟨areaIndex (1,3,9),true,(88697/250000)⟩⟩,
   .regular ⟨.polynomial 31,[258, 285, 263, 1, 6, 279, 243],⟨areaIndex (2,3,7),true,(158597/1000000)⟩⟩, .regular ⟨.polynomial 15,[296, 264, 275, 3, 294, 7, 241],⟨areaIndex (0,3,7),true,(190277/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 281, 5],⟨areaIndex (0,3,9),true,(429777/1000000)⟩⟩, .regular ⟨.polynomial 23,[14, 277, 2],⟨areaIndex (1,2,3),true,(52719/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(52719/125000)⟩, ⟨areaIndex (0,3,9),true,(429777/1000000)⟩, ⟨areaIndex (0,3,7),true,(190277/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(158597/1000000)⟩, ⟨areaIndex (1,3,9),true,(88697/250000)⟩, ⟨areaIndex (0,3,9),true,(26861/62500)⟩,
   ⟨areaIndex (0,2,8),true,(98321/200000)⟩, ⟨areaIndex (3,7,9),true,(293/2000)⟩, ⟨areaIndex (0,7,8),true,(97841/500000)⟩,
   ⟨areaIndex (3,8,9),true,(94253/1000000)⟩, ⟨areaIndex (2,3,8),true,(161097/1000000)⟩, ⟨areaIndex (3,5,9),true,(361803/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(429777/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(52719/125000)⟩,
   ⟨areaIndex (1,2,4),false,(277583/500000)⟩, ⟨areaIndex (1,2,8),true,(394201/1000000)⟩, ⟨areaIndex (1,2,9),true,(11343187283/100000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(88697/250000)⟩, ⟨areaIndex (1,7,8),true,(65523/500000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(161097/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(16821/40000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhlllStage0
