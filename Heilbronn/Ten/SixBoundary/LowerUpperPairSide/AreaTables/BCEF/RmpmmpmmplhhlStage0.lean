module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHHL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhlStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((15977/125000),(697543/2000000)), ((108317/1000000),(268273/1000000)), ((673943/1000000),(26121/31250)), ((69043/100000),(907/1000)), ((108317/1000000),(268273/1000000)), ((69043/100000),(52401/62500)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((270489/500000),(90807/125000)), ((83949/250000),(524461/1000000)), ((547051/1000000),(26121/31250)), ((625031/1000000),(424973/500000)), ((449419/500000),(1)), ((680741/2000000),(556941/1000000))]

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
  [⟨areaIndex (2,3,4),false,(419539891/500000000)⟩, ⟨areaIndex (1,3,5),false,(107101904429/125000000000)⟩, ⟨areaIndex (1,3,4),false,(891683/1000000)⟩,
   ⟨areaIndex (1,2,5),false,(7624921911/12500000000)⟩, ⟨areaIndex (1,2,4),false,(145511/200000)⟩, ⟨areaIndex (1,2,3),false,(131978477/200000000)⟩,
   ⟨areaIndex (0,4,9),false,(1698321468447/2000000000000)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩, ⟨areaIndex (0,3,5),false,(3553/5000)⟩,
   ⟨areaIndex (0,3,4),false,(405621669681/500000000000)⟩, ⟨areaIndex (0,2,8),false,(11100719733/15625000000)⟩, ⟨areaIndex (0,2,5),false,(92807913/156250000)⟩,
   ⟨areaIndex (0,2,3),false,(50961192047/62500000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(121420052887/1000000000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(17898095571/125000000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(17518360281/62500000000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(6241034737/31250000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(360155636003/1000000000000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(69043/100000)⟩,
   ⟨areaIndex (1,3,4),true,(731727/1000000)⟩, ⟨areaIndex (1,2,9),true,(27615620147/200000000000)⟩, ⟨areaIndex (1,2,7),true,(3405559083/25000000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(373809248167/2000000000000)⟩, ⟨areaIndex (0,5,7),true,(184829732013/1000000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(1002941731239/2000000000000)⟩,
   ⟨areaIndex (0,2,9),true,(516270990403/2000000000000)⟩, ⟨areaIndex (0,2,8),true,(75395790811/200000000000)⟩, ⟨areaIndex (0,2,7),true,(177831851391/1000000000000)⟩,
   ⟨areaIndex (0,2,5),true,(460516708931/2000000000000)⟩, ⟨areaIndex (0,2,4),true,(476668771541/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(253492883501/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(123778707771/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(108317/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(94378330319/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (419539891/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (107101904429/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (891683/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (7624921911/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (145511/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (131978477/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (1698321468447/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[0])] (3553/5000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (405621669681/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (11100719733/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (92807913/156250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (50961192047/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (121420052887/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,5) true true
      [((-1),[4, 5]), ((1),[3, 4]), ((1),[5]), ((-1),[])] (17898095571/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (17518360281/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (6241034737/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (360155636003/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (69043/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (731727/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (27615620147/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (3405559083/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (373809248167/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (184829732013/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1002941731239/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (516270990403/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (75395790811/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (177831851391/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (460516708931/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (476668771541/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (253492883501/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (123778707771/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (108317/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (94378330319/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,3,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 9 2 4 5 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 0 2 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 2 5 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 0 3 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 0 3 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 7 1 3 4 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 1 3 5 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 7 0 1 2 4

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,3,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,4,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,4,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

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

def relation28 : Relation := .fan (0,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,2,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,3,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,5,8) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 8 0 1 3 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,2,4,5)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (3,5,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 43, 20],⟨areaIndex (0,4,8),false,(156311/250000)⟩⟩, .regular ⟨.polynomial 1,[44, 41, 20],⟨areaIndex (0,3,5),true,(46613/125000)⟩⟩,
   .regular ⟨.polynomial 2,[43, 41, 15],⟨areaIndex (0,5,9),true,(370829/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 36, 22],⟨areaIndex (1,5,8),false,(20963/31250)⟩⟩,
   .regular ⟨.polynomial 4,[58, 23, 47, 39, 12],⟨areaIndex (1,3,8),true,(115063/1000000)⟩⟩, .regular ⟨.polynomial 5,[55, 24, 48, 34, 13],⟨areaIndex (2,3,8),true,(157179/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 25, 1, 28, 7],⟨areaIndex (3,4,8),true,(98651/1000000)⟩⟩, .regular ⟨.polynomial 7,[59, 29, 49, 42, 15],⟨areaIndex (1,4,5),true,(109099/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 47, 23, 53, 34, 5, 14],⟨areaIndex (2,5,7),true,(24849/250000)⟩⟩, .regular ⟨.polynomial 9,[56, 4, 32, 63, 55, 43, 14],⟨areaIndex (0,7,8),true,(55369/500000)⟩⟩,
   .regular ⟨.polynomial 10,[36, 5, 33, 46, 35, 44, 15],⟨areaIndex (4,7,8),true,(158659/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 6, 34, 46, 35, 45, 16],⟨areaIndex (5,7,8),true,(154137/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(154137/1000000)⟩, ⟨areaIndex (4,7,8),true,(158659/1000000)⟩, ⟨areaIndex (0,7,8),true,(55369/500000)⟩,
   ⟨areaIndex (2,5,7),true,(24849/250000)⟩, ⟨areaIndex (1,4,5),true,(109099/1000000)⟩, ⟨areaIndex (3,4,8),true,(98651/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(157179/1000000)⟩, ⟨areaIndex (1,3,8),true,(115063/1000000)⟩, ⟨areaIndex (1,5,8),false,(20963/31250)⟩,
   ⟨areaIndex (0,5,9),true,(370829/1000000)⟩, ⟨areaIndex (0,3,5),true,(46613/125000)⟩, ⟨areaIndex (0,4,8),false,(156311/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[10, 37, 31, 61, 55, 39, 12],⟨areaIndex (0,5,8),true,(2487/12500)⟩⟩, .regular ⟨.polynomial 13,[57, 36, 6, 60, 56, 39, 12],⟨areaIndex (2,3,7),true,(116481/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[36, 52, 6, 0, 49, 40, 16],⟨areaIndex (2,5,7),true,(21627/200000)⟩⟩, .regular ⟨.polynomial 15,[50, 38, 34, 53, 10, 0, 11],⟨areaIndex (2,3,7),true,(4161/31250)⟩⟩,
   .regular ⟨.polynomial 16,[71, 37, 65, 50, 69, 0, 20],⟨areaIndex (0,3,7),true,(116417/1000000)⟩⟩, .regular ⟨.polynomial 17,[64, 7, 40],⟨areaIndex (0,2,8),true,(381569/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[61, 5, 37],⟨areaIndex (0,3,5),true,(1203/3125)⟩⟩, .regular ⟨.polynomial 19,[2, 58, 36],⟨areaIndex (0,3,9),true,(302417/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[58, 54, 4],⟨areaIndex (1,2,3),true,(181187/500000)⟩⟩, .regular ⟨.polynomial 21,[47, 44, 10],⟨areaIndex (2,4,8),true,(344659/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 45, 10],⟨areaIndex (2,5,8),true,(44409/125000)⟩⟩, .regular ⟨.polynomial 23,[16, 41, 12],⟨areaIndex (3,4,7),true,(35031/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(35031/100000)⟩, ⟨areaIndex (2,5,8),true,(44409/125000)⟩, ⟨areaIndex (2,4,8),true,(344659/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(181187/500000)⟩, ⟨areaIndex (0,3,9),true,(302417/1000000)⟩, ⟨areaIndex (0,3,5),true,(1203/3125)⟩,
   ⟨areaIndex (0,2,8),true,(381569/1000000)⟩, ⟨areaIndex (0,3,7),true,(116417/1000000)⟩, ⟨areaIndex (2,3,7),true,(4161/31250)⟩,
   ⟨areaIndex (2,5,7),true,(21627/200000)⟩, ⟨areaIndex (2,3,7),true,(116481/1000000)⟩, ⟨areaIndex (0,5,8),true,(2487/12500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[17, 40, 38],⟨areaIndex (3,4,9),true,(284651/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (1,2,5),true,(181187/500000)⟩⟩,
   .regular ⟨.polynomial 25,[29],⟨areaIndex (1,2,3),false,(304997/500000)⟩⟩, .regular ⟨.polynomial 26,[49],⟨areaIndex (2,3,5),false,(53551/62500)⟩⟩,
   .regular ⟨.polynomial 27,[58],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 27,[56],⟨areaIndex (2,3,4),false,(800287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[40, 53, 20, 77, 10, 58, 46],⟨areaIndex (3,7,9),true,(120413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[39, 50, 18, 74, 43, 42],⟨areaIndex (0,2,8),false,(67969/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[40, 51, 19, 75, 81, 2, 59],⟨areaIndex (2,4,8),false,(50229/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[40, 2, 72, 16, 88, 12, 70],⟨areaIndex (1,2,7),true,(146473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[7, 18, 68, 0, 85, 16, 77],⟨areaIndex (0,7,8),true,(143713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,2, true⟩,[36, 54, 67, 30, 8, 38],⟨areaIndex (1,2,8),false,(108757/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(108757/200000)⟩, ⟨areaIndex (0,7,8),true,(143713/1000000)⟩, ⟨areaIndex (1,2,7),true,(146473/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(50229/100000)⟩, ⟨areaIndex (0,2,8),false,(67969/100000)⟩, ⟨areaIndex (3,7,9),true,(120413/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(800287/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(53551/62500)⟩,
   ⟨areaIndex (1,2,3),false,(304997/500000)⟩, ⟨areaIndex (1,2,5),true,(181187/500000)⟩, ⟨areaIndex (3,4,9),true,(284651/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 12, 62, 20, 91, 90, 89],⟨areaIndex (0,1,7),true,(26669/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 13, 63, 21, 11, 72, 29],⟨areaIndex (1,5,7),true,(1797/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 14, 64, 22, 67, 65],⟨areaIndex (2,5,7),true,(28469/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[9, 32, 17, 33, 94, 93, 92],⟨areaIndex (0,1,8),true,(137247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[10, 33, 18, 34, 88, 21, 82],⟨areaIndex (0,5,8),true,(235657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[13, 60, 18, 35, 71, 63],⟨areaIndex (3,4,8),true,(50797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[9, 31, 65, 68, 72, 36],⟨areaIndex (2,3,7),true,(157597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[10, 32, 66, 69, 71, 18, 59],⟨areaIndex (3,7,9),true,(32121/250000)⟩⟩,
   .regular ⟨.polynomial 28,[91, 9, 67],⟨areaIndex (0,2,8),true,(25909/62500)⟩⟩, .regular ⟨.polynomial 1,[88, 4, 64],⟨areaIndex (0,3,5),true,(421657/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 80, 3],⟨areaIndex (1,2,3),true,(39707/100000)⟩⟩, .regular ⟨.polynomial 30,[81, 78, 3],⟨areaIndex (1,3,9),true,(78621/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(78621/250000)⟩, ⟨areaIndex (1,2,3),true,(39707/100000)⟩, ⟨areaIndex (0,3,5),true,(421657/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(25909/62500)⟩, ⟨areaIndex (3,7,9),true,(32121/250000)⟩, ⟨areaIndex (2,3,7),true,(157597/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(50797/500000)⟩, ⟨areaIndex (0,5,8),true,(235657/1000000)⟩, ⟨areaIndex (0,1,8),true,(137247/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(28469/250000)⟩, ⟨areaIndex (1,5,7),true,(1797/6250)⟩, ⟨areaIndex (0,1,7),true,(26669/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[9, 71, 36],⟨areaIndex (2,5,8),true,(361013/1000000)⟩⟩, .regular ⟨.polynomial 32,[78, 75, 6, 76, 19],⟨areaIndex (2,5,7),true,(119977/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[76, 45, 73, 86, 28, 84, 23],⟨areaIndex (4,7,8),true,(11353/62500)⟩⟩, .regular ⟨.polynomial 11,[1, 46, 74, 86, 2, 85, 24],⟨areaIndex (5,7,8),true,(91467/500000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 30, 71, 101, 95, 79, 22],⟨areaIndex (0,5,8),true,(52039/200000)⟩⟩, .regular ⟨.polynomial 33,[107, 76, 87, 8, 16, 47, 17],⟨areaIndex (0,3,7),true,(33503/250000)⟩⟩,
   .regular ⟨.polynomial 34,[103, 96, 25],⟨areaIndex (0,2,5),true,(65917/250000)⟩⟩, .regular ⟨.polynomial 18,[98, 2, 74],⟨areaIndex (0,3,5),true,(89239/200000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 95, 12],⟨areaIndex (0,3,9),true,(44437/125000)⟩⟩, .regular ⟨.polynomial 21,[83, 80, 6],⟨areaIndex (2,4,8),true,(11489/31250)⟩⟩,
   .regular ⟨.polynomial 22,[8, 81, 6],⟨areaIndex (2,5,8),true,(395911/1000000)⟩⟩, .regular ⟨.polynomial 23,[17, 77, 8],⟨areaIndex (3,4,7),true,(188121/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(188121/500000)⟩, ⟨areaIndex (2,5,8),true,(395911/1000000)⟩, ⟨areaIndex (2,4,8),true,(11489/31250)⟩,
   ⟨areaIndex (0,3,9),true,(44437/125000)⟩, ⟨areaIndex (0,3,5),true,(89239/200000)⟩, ⟨areaIndex (0,2,5),true,(65917/250000)⟩,
   ⟨areaIndex (0,3,7),true,(33503/250000)⟩, ⟨areaIndex (0,5,8),true,(52039/200000)⟩, ⟨areaIndex (5,7,8),true,(91467/500000)⟩,
   ⟨areaIndex (4,7,8),true,(11353/62500)⟩, ⟨areaIndex (2,5,7),true,(119977/1000000)⟩, ⟨areaIndex (2,5,8),true,(361013/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 25,[13],⟨areaIndex (1,2,5),true,(39707/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[29, 84, 26, 108, 4, 89, 77],⟨areaIndex (3,7,9),true,(32229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[70, 81, 9, 105, 25, 96, 24],⟨areaIndex (1,7,8),true,(120247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[70, 1, 102, 9, 118, 16, 100],⟨areaIndex (1,2,7),true,(153567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[37, 21, 98, 0, 24, 19, 107],⟨areaIndex (0,7,8),true,(76727/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[29, 88, 2, 1, 17, 93, 81],⟨areaIndex (3,7,9),true,(65439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[36, 6, 92, 23, 121, 120, 119],⟨areaIndex (0,1,7),true,(13393/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[37, 7, 93, 24, 6, 102, 59],⟨areaIndex (1,5,7),true,(312039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[38, 26, 10, 62, 123, 122, 121],⟨areaIndex (0,1,8),true,(69999/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[39, 27, 11, 63, 14, 13, 111],⟨areaIndex (0,5,8),true,(276921/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[117, 5, 93],⟨areaIndex (0,2,8),true,(84857/200000)⟩⟩, .regular ⟨.polynomial 1,[114, 1, 90],⟨areaIndex (0,3,5),true,(462921/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(462921/1000000)⟩, ⟨areaIndex (0,2,8),true,(84857/200000)⟩, ⟨areaIndex (0,5,8),true,(276921/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(69999/500000)⟩, ⟨areaIndex (1,5,7),true,(312039/1000000)⟩, ⟨areaIndex (0,1,7),true,(13393/125000)⟩,
   ⟨areaIndex (3,7,9),true,(65439/500000)⟩, ⟨areaIndex (0,7,8),true,(76727/500000)⟩, ⟨areaIndex (1,2,7),true,(153567/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(120247/1000000)⟩, ⟨areaIndex (3,7,9),true,(32229/250000)⟩, ⟨areaIndex (1,2,5),true,(39707/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 29,[8, 106, 29],⟨areaIndex (1,2,3),true,(101041/250000)⟩⟩, .regular ⟨.polynomial 30,[107, 104, 7],⟨areaIndex (1,3,9),true,(158439/500000)⟩⟩,
   .regular ⟨.polynomial 35,[126, 103, 2, 13, 75],⟨areaIndex (0,2,5),true,(289857/1000000)⟩⟩, .regular ⟨.polynomial 10,[101, 70, 98, 111, 17, 109, 48],⟨areaIndex (4,7,8),true,(185153/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[26, 71, 99, 111, 17, 110, 49],⟨areaIndex (5,7,8),true,(37651/200000)⟩⟩, .regular ⟨.polynomial 12,[5, 19, 96, 126, 120, 104, 47],⟨areaIndex (0,5,8),true,(4551/15625)⟩⟩,
   .regular ⟨.polynomial 33,[132, 101, 112, 7, 11, 72, 42],⟨areaIndex (0,3,7),true,(67907/500000)⟩⟩, .regular ⟨.polynomial 18,[122, 1, 98],⟨areaIndex (0,3,5),true,(29829/62500)⟩⟩,
   .regular ⟨.polynomial 21,[106, 103, 4],⟨areaIndex (2,4,8),true,(371153/1000000)⟩⟩, .regular ⟨.polynomial 22,[31, 104, 4],⟨areaIndex (2,5,8),true,(25077/62500)⟩⟩,
   .regular ⟨.polynomial 23,[40, 100, 6],⟨areaIndex (3,4,7),true,(379747/1000000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (1,2,5),true,(101041/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(101041/250000)⟩, ⟨areaIndex (3,4,7),true,(379747/1000000)⟩, ⟨areaIndex (2,5,8),true,(25077/62500)⟩,
   ⟨areaIndex (2,4,8),true,(371153/1000000)⟩, ⟨areaIndex (0,3,5),true,(29829/62500)⟩, ⟨areaIndex (0,3,7),true,(67907/500000)⟩,
   ⟨areaIndex (0,5,8),true,(4551/15625)⟩, ⟨areaIndex (5,7,8),true,(37651/200000)⟩, ⟨areaIndex (4,7,8),true,(185153/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(289857/1000000)⟩, ⟨areaIndex (1,3,9),true,(158439/500000)⟩, ⟨areaIndex (1,2,3),true,(101041/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[92, 103, 6, 127, 17, 118, 16],⟨areaIndex (1,7,8),true,(123517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[92, 19, 124, 6, 140, 12, 122],⟨areaIndex (1,2,7),true,(1239/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[59, 43, 120, 0, 17, 15, 129],⟨areaIndex (0,7,8),true,(3113/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[51, 110, 2, 1, 13, 115, 103],⟨areaIndex (3,7,9),true,(16411/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[58, 5, 114, 45, 4, 123, 80],⟨areaIndex (1,5,7),true,(158333/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[59, 47, 8, 83, 144, 143, 142],⟨areaIndex (0,1,8),true,(140417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[60, 48, 9, 84, 15, 10, 132],⟨areaIndex (0,5,8),true,(148101/500000)⟩⟩, .regular ⟨.polynomial 28,[138, 4, 114],⟨areaIndex (0,2,8),true,(426481/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[135, 1, 111],⟨areaIndex (0,3,5),true,(241101/500000)⟩⟩, .regular ⟨.polynomial 29,[7, 127, 50],⟨areaIndex (1,2,3),true,(12671/31250)⟩⟩,
   .regular ⟨.polynomial 30,[128, 125, 6],⟨areaIndex (1,3,9),true,(39661/125000)⟩⟩, .regular ⟨.polynomial 35,[147, 124, 2, 11, 96],⟨areaIndex (0,2,5),true,(4731/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(4731/15625)⟩, ⟨areaIndex (1,3,9),true,(39661/125000)⟩, ⟨areaIndex (1,2,3),true,(12671/31250)⟩,
   ⟨areaIndex (0,3,5),true,(241101/500000)⟩, ⟨areaIndex (0,2,8),true,(426481/1000000)⟩, ⟨areaIndex (0,5,8),true,(148101/500000)⟩,
   ⟨areaIndex (0,1,8),true,(140417/1000000)⟩, ⟨areaIndex (1,5,7),true,(158333/500000)⟩, ⟨areaIndex (3,7,9),true,(16411/125000)⟩,
   ⟨areaIndex (0,7,8),true,(3113/20000)⟩, ⟨areaIndex (1,2,7),true,(1239/8000)⟩, ⟨areaIndex (1,7,8),true,(123517/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 10,[122, 91, 119, 132, 15, 130, 69],⟨areaIndex (4,7,8),true,(23211/125000)⟩⟩, .regular ⟨.polynomial 11,[47, 92, 120, 132, 15, 131, 70],⟨areaIndex (5,7,8),true,(94533/500000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 17, 117, 147, 141, 125, 68],⟨areaIndex (0,5,8),true,(151117/500000)⟩⟩, .regular ⟨.polynomial 33,[153, 122, 133, 7, 32, 93, 63],⟨areaIndex (0,3,7),true,(136189/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[143, 1, 119],⟨areaIndex (0,3,5),true,(244117/500000)⟩⟩, .regular ⟨.polynomial 21,[127, 124, 4],⟨areaIndex (2,4,8),true,(46461/125000)⟩⟩,
   .regular ⟨.polynomial 22,[52, 125, 4],⟨areaIndex (2,5,8),true,(402043/1000000)⟩⟩, .regular ⟨.polynomial 23,[61, 121, 6],⟨areaIndex (3,4,7),true,(190141/500000)⟩⟩,
   .regular ⟨.polynomial 25,[10],⟨areaIndex (1,2,5),true,(12671/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[113, 124, 6, 148, 38, 139, 16],⟨areaIndex (1,7,8),true,(124123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[113, 18, 145, 6, 161, 12, 143],⟨areaIndex (1,2,7),true,(1939/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[80, 64, 141, 0, 17, 15, 150],⟨areaIndex (0,7,8),true,(156093/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(156093/1000000)⟩, ⟨areaIndex (1,2,7),true,(1939/12500)⟩, ⟨areaIndex (1,7,8),true,(124123/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(12671/31250)⟩, ⟨areaIndex (3,4,7),true,(190141/500000)⟩, ⟨areaIndex (2,5,8),true,(402043/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(46461/125000)⟩, ⟨areaIndex (0,3,5),true,(244117/500000)⟩, ⟨areaIndex (0,3,7),true,(136189/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(151117/500000)⟩, ⟨areaIndex (5,7,8),true,(94533/500000)⟩, ⟨areaIndex (4,7,8),true,(23211/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[72, 131, 2, 1, 13, 136, 124],⟨areaIndex (3,7,9),true,(65679/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[79, 5, 135, 66, 4, 144, 101],⟨areaIndex (1,5,7),true,(63497/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[80, 68, 8, 104, 165, 164, 163],⟨areaIndex (0,1,8),true,(140481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[81, 69, 9, 105, 15, 10, 153],⟨areaIndex (0,5,8),true,(60639/200000)⟩⟩,
   .regular ⟨.polynomial 28,[159, 4, 135],⟨areaIndex (0,2,8),true,(106731/250000)⟩⟩, .regular ⟨.polynomial 1,[156, 1, 132],⟨areaIndex (0,3,5),true,(97839/200000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 148, 71],⟨areaIndex (1,2,3),true,(405717/1000000)⟩⟩, .regular ⟨.polynomial 30,[149, 146, 6],⟨areaIndex (1,3,9),true,(158679/500000)⟩⟩,
   .regular ⟨.polynomial 10,[142, 111, 139, 152, 14, 150, 89],⟨areaIndex (4,7,8),true,(185769/1000000)⟩⟩, .regular ⟨.polynomial 11,[67, 112, 140, 152, 14, 151, 90],⟨areaIndex (5,7,8),true,(18919/100000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 16, 137, 167, 161, 145, 88],⟨areaIndex (0,5,8),true,(76451/250000)⟩⟩, .regular ⟨.polynomial 33,[173, 142, 153, 6, 52, 113, 83],⟨areaIndex (0,3,7),true,(27253/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(27253/200000)⟩, ⟨areaIndex (0,5,8),true,(76451/250000)⟩, ⟨areaIndex (5,7,8),true,(18919/100000)⟩,
   ⟨areaIndex (4,7,8),true,(185769/1000000)⟩, ⟨areaIndex (1,3,9),true,(158679/500000)⟩, ⟨areaIndex (1,2,3),true,(405717/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(97839/200000)⟩, ⟨areaIndex (0,2,8),true,(106731/250000)⟩, ⟨areaIndex (0,5,8),true,(60639/200000)⟩,
   ⟨areaIndex (0,1,8),true,(140481/1000000)⟩, ⟨areaIndex (1,5,7),true,(63497/200000)⟩, ⟨areaIndex (3,7,9),true,(65679/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 18,[163, 1, 139],⟨areaIndex (0,3,5),true,(122951/250000)⟩⟩, .regular ⟨.polynomial 21,[147, 144, 4],⟨areaIndex (2,4,8),true,(371769/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[72, 145, 4],⟨areaIndex (2,5,8),true,(402167/1000000)⟩⟩, .regular ⟨.polynomial 23,[81, 141, 6],⟨areaIndex (3,4,7),true,(380363/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (1,2,5),true,(405717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[133, 144, 6, 168, 58, 159, 15],⟨areaIndex (1,7,8),true,(12423/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[133, 17, 165, 6, 181, 11, 163],⟨areaIndex (1,2,7),true,(77583/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[100, 84, 161, 0, 16, 14, 170],⟨areaIndex (0,7,8),true,(156177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[92, 151, 2, 1, 12, 156, 144],⟨areaIndex (3,7,9),true,(13137/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[99, 5, 155, 86, 4, 164, 121],⟨areaIndex (1,5,7),true,(4963/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[100, 88, 8, 124, 185, 184, 183],⟨areaIndex (0,1,8),true,(140491/1000000)⟩⟩, .regular ⟨.polynomial 28,[178, 3, 154],⟨areaIndex (0,2,8),true,(6672/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(6672/15625)⟩, ⟨areaIndex (0,1,8),true,(140491/1000000)⟩, ⟨areaIndex (1,5,7),true,(4963/15625)⟩,
   ⟨areaIndex (3,7,9),true,(13137/100000)⟩, ⟨areaIndex (0,7,8),true,(156177/1000000)⟩, ⟨areaIndex (1,2,7),true,(77583/500000)⟩,
   ⟨areaIndex (1,7,8),true,(12423/100000)⟩, ⟨areaIndex (1,2,5),true,(405717/1000000)⟩, ⟨areaIndex (3,4,7),true,(380363/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(402167/1000000)⟩, ⟨areaIndex (2,4,8),true,(371769/1000000)⟩, ⟨areaIndex (0,3,5),true,(122951/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 29,[5, 166, 89],⟨areaIndex (1,2,3),true,(405763/1000000)⟩⟩, .regular ⟨.polynomial 30,[167, 164, 4],⟨areaIndex (1,3,9),true,(31737/100000)⟩⟩,
   .regular ⟨.polynomial 10,[160, 129, 157, 170, 12, 168, 107],⟨areaIndex (4,7,8),true,(92891/500000)⟩⟩, .regular ⟨.polynomial 11,[85, 130, 158, 170, 12, 169, 108],⟨areaIndex (5,7,8),true,(189209/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 14, 155, 185, 179, 163, 106],⟨areaIndex (0,5,8),true,(153533/500000)⟩⟩, .regular ⟨.polynomial 33,[191, 160, 171, 5, 70, 131, 101],⟨areaIndex (0,3,7),true,(136279/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[181, 1, 157],⟨areaIndex (0,3,5),true,(246533/500000)⟩⟩, .regular ⟨.polynomial 21,[165, 162, 4],⟨areaIndex (2,4,8),true,(185891/500000)⟩⟩,
   .regular ⟨.polynomial 22,[90, 163, 4],⟨areaIndex (2,5,8),true,(201093/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[149, 160, 4, 184, 74, 175, 11],⟨areaIndex (1,7,8),true,(124249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[149, 13, 181, 4, 197, 9, 179],⟨areaIndex (1,2,7),true,(77587/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[116, 100, 177, 0, 12, 11, 186],⟨areaIndex (0,7,8),true,(4881/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(4881/31250)⟩, ⟨areaIndex (1,2,7),true,(77587/500000)⟩, ⟨areaIndex (1,7,8),true,(124249/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(201093/500000)⟩, ⟨areaIndex (2,4,8),true,(185891/500000)⟩, ⟨areaIndex (0,3,5),true,(246533/500000)⟩,
   ⟨areaIndex (0,3,7),true,(136279/1000000)⟩, ⟨areaIndex (0,5,8),true,(153533/500000)⟩, ⟨areaIndex (5,7,8),true,(189209/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(92891/500000)⟩, ⟨areaIndex (1,3,9),true,(31737/100000)⟩, ⟨areaIndex (1,2,3),true,(405763/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[108, 167, 2, 1, 10, 172, 160],⟨areaIndex (3,7,9),true,(32843/250000)⟩⟩, .regular ⟨.polynomial 28,[192, 1, 168],⟨areaIndex (0,2,8),true,(427023/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 180, 103],⟨areaIndex (1,2,3),true,(405771/1000000)⟩⟩, .regular ⟨.polynomial 30,[181, 178, 2],⟨areaIndex (1,3,9),true,(79343/250000)⟩⟩,
   .regular ⟨.polynomial 10,[174, 143, 171, 184, 8, 182, 121],⟨areaIndex (4,7,8),true,(23223/125000)⟩⟩, .regular ⟨.polynomial 11,[99, 144, 172, 184, 8, 183, 122],⟨areaIndex (5,7,8),true,(47303/250000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 10, 169, 199, 193, 177, 120],⟨areaIndex (0,5,8),true,(15383/50000)⟩⟩, .regular ⟨.polynomial 33,[205, 174, 185, 5, 84, 145, 115],⟨areaIndex (0,3,7),true,(68141/500000)⟩⟩,
   .regular ⟨.polynomial 18,[195, 1, 171],⟨areaIndex (0,3,5),true,(24683/50000)⟩⟩, .regular ⟨.polynomial 21,[179, 176, 4],⟨areaIndex (2,4,8),true,(46473/125000)⟩⟩,
   .regular ⟨.polynomial 23,[112, 172, 5],⟨areaIndex (3,4,7),true,(190189/500000)⟩⟩, .regular ⟨.polynomial 36,[174, 173, 5],⟨areaIndex (3,5,7),true,(93803/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(93803/250000)⟩, ⟨areaIndex (3,4,7),true,(190189/500000)⟩, ⟨areaIndex (2,4,8),true,(46473/125000)⟩,
   ⟨areaIndex (0,3,5),true,(24683/50000)⟩, ⟨areaIndex (0,3,7),true,(68141/500000)⟩, ⟨areaIndex (0,5,8),true,(15383/50000)⟩,
   ⟨areaIndex (5,7,8),true,(47303/250000)⟩, ⟨areaIndex (4,7,8),true,(23223/125000)⟩, ⟨areaIndex (1,3,9),true,(79343/250000)⟩,
   ⟨areaIndex (1,2,3),true,(405771/1000000)⟩, ⟨areaIndex (0,2,8),true,(427023/1000000)⟩, ⟨areaIndex (3,7,9),true,(32843/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[163, 11, 195, 4, 211, 9, 193],⟨areaIndex (1,2,7),true,(19397/125000)⟩⟩, .regular ⟨.polynomial 29,[0, 191, 114],⟨areaIndex (1,2,3),true,(405773/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 4, 177, 207, 201, 185, 128],⟨areaIndex (0,5,8),true,(307937/1000000)⟩⟩, .regular ⟨.polynomial 18,[202, 0, 178],⟨areaIndex (0,3,5),true,(493937/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (1,2,5),true,(405773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[131, 6, 187, 118, 0, 196, 153],⟨areaIndex (1,5,7),true,(9927/31250)⟩⟩,
   .regular ⟨.polynomial 12,[2, 8, 181, 211, 205, 189, 132],⟨areaIndex (0,5,8),true,(154033/500000)⟩⟩, .regular ⟨.polynomial 18,[206, 0, 182],⟨areaIndex (0,3,5),true,(247033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[172, 183, 1, 207, 97, 198, 2],⟨areaIndex (1,7,8),true,(62127/500000)⟩⟩, .regular ⟨.polynomial 37,[219, 9, 1, 199, 166],⟨areaIndex (0,3,7),true,(27257/200000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 12, 185, 215, 209, 193, 136],⟨areaIndex (0,5,8),true,(154063/500000)⟩⟩, .regular ⟨.polynomial 18,[210, 0, 186],⟨areaIndex (0,3,5),true,(247063/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(247063/500000)⟩, ⟨areaIndex (0,5,8),true,(154063/500000)⟩, ⟨areaIndex (0,3,7),true,(27257/200000)⟩,
   ⟨areaIndex (1,7,8),true,(62127/500000)⟩, ⟨areaIndex (0,3,5),true,(247033/500000)⟩, ⟨areaIndex (0,5,8),true,(154033/500000)⟩,
   ⟨areaIndex (1,5,7),true,(9927/31250)⟩, ⟨areaIndex (1,2,5),true,(405773/1000000)⟩, ⟨areaIndex (0,3,5),true,(493937/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(307937/1000000)⟩, ⟨areaIndex (1,2,3),true,(405773/1000000)⟩, ⟨areaIndex (1,2,7),true,(19397/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 19,[2, 207, 23],⟨areaIndex (0,3,9),true,(360657/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(360657/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(247063/500000)⟩,
   ⟨areaIndex (0,3,9),true,(360657/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),false,(145511/200000)⟩, ⟨areaIndex (1,2,9),true,(27615620147/200000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(79343/250000)⟩, ⟨areaIndex (1,7,8),true,(62127/500000)⟩, ⟨areaIndex (2,3,8),true,(157179/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,4,8),true,(46473/125000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(17898095571/125000000000)⟩, ⟨areaIndex (3,4,7),true,(190189/500000)⟩,
   ⟨areaIndex (3,4,8),true,(50797/500000)⟩, ⟨areaIndex (3,5,7),true,(93803/250000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state14.contains) = true := by decide +kernel
  intro e he
  exact hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhlStage0
