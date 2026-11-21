module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHHHLH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhlhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((953339/4000000),(697543/2000000)), ((54387/500000),(268273/1000000)), ((673943/1000000),(26121/31250)), ((140059/200000),(907/1000)), ((108773/1000000),(268273/1000000)), ((52401/62500),(245699/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((541393/1000000),(669089/1000000)), ((167963/500000),(232941/500000)), ((274461/500000),(69159/100000)), ((315557/500000),(848191/1000000)), ((449419/500000),(1)), ((680741/2000000),(69291/125000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (2,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false,
   Bracket.fact (0,6,8) false, Bracket.fact (0,4,6) false, Bracket.fact (1,6,8) false,
   Bracket.fact (1,4,6) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,6,7) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(942361261/1600000000)⟩, ⟨areaIndex (2,4,8),false,(49701910747/100000000000)⟩, ⟨areaIndex (2,4,5),false,(22499244801/62500000000)⟩,
   ⟨areaIndex (2,3,5),false,(232928454093/250000000000)⟩, ⟨areaIndex (2,3,4),false,(83866619/100000000)⟩, ⟨areaIndex (1,5,8),false,(66505036137/100000000000)⟩,
   ⟨areaIndex (1,4,9),false,(111403319291/125000000000)⟩, ⟨areaIndex (1,4,8),false,(582816848191/1000000000000)⟩, ⟨areaIndex (1,4,7),false,(280157732941/500000000000)⟩,
   ⟨areaIndex (1,3,9),false,(504994942767/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(121818920737/125000000000)⟩, ⟨areaIndex (1,3,4),false,(891226907/1000000000)⟩,
   ⟨areaIndex (1,2,5),false,(89323625751/125000000000)⟩, ⟨areaIndex (1,2,4),false,(363549/500000)⟩, ⟨areaIndex (1,2,3),false,(329738943/500000000)⟩,
   ⟨areaIndex (0,5,8),false,(41188956471/80000000000)⟩, ⟨areaIndex (0,5,7),false,(398488666641/800000000000)⟩, ⟨areaIndex (0,4,9),false,(3002266061461/4000000000000)⟩,
   ⟨areaIndex (0,4,8),false,(1936145171549/4000000000000)⟩, ⟨areaIndex (0,4,7),false,(499006547421/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩,
   ⟨areaIndex (0,3,5),false,(595569/800000)⟩, ⟨areaIndex (0,3,4),false,(2845665790907/4000000000000)⟩, ⟨areaIndex (0,2,8),false,(269836677261/400000000000)⟩,
   ⟨areaIndex (0,2,5),false,(15556857849/25000000000)⟩, ⟨areaIndex (0,2,4),false,(2802373736939/4000000000000)⟩, ⟨areaIndex (0,2,3),false,(50961192047/62500000000)⟩,
   ⟨areaIndex (0,1,5),false,(159775082337/800000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(2962404617/25000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(94886654249/500000000000)⟩, ⟨areaIndex (2,3,7),true,(3529070491/31250000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(801361864967/1000000000000)⟩,
   ⟨areaIndex (1,3,4),true,(731727/1000000)⟩, ⟨areaIndex (1,2,7),true,(6813755021/50000000000)⟩, ⟨areaIndex (1,2,4),true,(40567/100000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,7),true,(160576483067/500000000000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(1131962437931/4000000000000)⟩, ⟨areaIndex (0,2,8),true,(763462201601/2000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(95365562269/200000000000)⟩, ⟨areaIndex (0,2,3),true,(2198678507063/4000000000000)⟩, ⟨areaIndex (0,1,9),true,(225323166691/1000000000000)⟩,
   ⟨areaIndex (0,1,8),true,(173551357779/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(558592623737/4000000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(577168028467/2000000000000)⟩, ⟨areaIndex (0,1,2),true,(38674103213/400000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (942361261/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (49701910747/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (22499244801/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (232928454093/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (83866619/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (66505036137/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (111403319291/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false false
      [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (582816848191/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (280157732941/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (504994942767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (121818920737/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (891226907/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (89323625751/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (363549/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (329738943/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (41188956471/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (398488666641/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (3002266061461/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false false
      [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10])] (1936145171549/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (499006547421/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[0])] (595569/800000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (2845665790907/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (269836677261/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (15556857849/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (2802373736939/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (159775082337/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (2962404617/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (94886654249/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true true
      [((-1),[9]), ((1),[2, 9]), ((1),[3, 8]), ((-1),[2, 3])] (3529070491/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (801361864967/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (6813755021/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (40567/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (160576483067/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (1131962437931/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (763462201601/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (95365562269/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (2198678507063/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (225323166691/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (173551357779/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (558592623737/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (577168028467/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (38674103213/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,8) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,6) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,4,8) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,3,4,6,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨0,3,4,6,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨0,4,5,6,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨0,4,6,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨4,2,3,5,6⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨5,0,2,3,6⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 3 1 4 5 6

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 3 2 4 5 6

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 0 3 2 4 5 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 3 4 5 6 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 0 3 4 5 8 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 0 8 1 2 4 6

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 0 8 1 3 5 6

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 0 9 1 2 3 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 0 9 1 3 4 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 0 9 1 3 5 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 0 9 1 3 7 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 0 9 2 3 4 6

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 0 9 2 4 5 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 0 9 2 4 6 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 1 3 0 2 7 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 1 3 0 5 7 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 1 3 2 4 7 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 1 3 2 5 7 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 1 3 2 6 7 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 1 4 0 2 6 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 1 4 0 3 5 6

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 1 4 0 6 7 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 1 4 2 3 5 6

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 1 7 0 3 5 6

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 2 7 0 1 3 4

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 7 0 3 4 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 3 4 1 2 5 6

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 3 5 0 4 8 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 3 9 2 5 7 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 4 6 0 1 3 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 4 8 0 3 5 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 4 8 1 2 3 5

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 4 8 1 2 5 6

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 5 6 0 2 3 4

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 5 6 1 2 4 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 7 8 0 1 3 4

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 7 9 0 3 4 5

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (0,1,5,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,2,4,6)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,2,5,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,2,7,8)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,3,4,7)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,3,4,9)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,3,7,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,4,6,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,4,6,8)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,5,6,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (0,7,8,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (1,2,3,7)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (1,2,5,6)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (1,2,7,8)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (1,5,6,7)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (2,4,7,8)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (2,4,7,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (3,5,7,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def terms80 : SignedPoly := [((1),[(0,3,5),(0,3,4)]), ((-897/1000),[(0,3,5)]), ((897/1000),[(0,4,5)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 0) (b := 3) (c := 4) (d := 5) (sg := true) (ps := [6, 8]) (i := 2) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms81 : SignedPoly := [((1),[(0,3,4),(0,3,5)]), ((-897/1000),[(0,3,4)]), ((897/1000),[(3,4,5)])]

def clause81 : Clause := [(terms81.index facts).getD []]

theorem clause81_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause81).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms81 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 3) (b := 0) (c := 5) (d := 4) (sg := false) (ps := [6, 8]) (i := 2) (by decide +kernel)
  norm_num [terms81,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms82 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause82 : Clause := [(terms82.index facts).getD []]

theorem clause82_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause82).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms82 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms82,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation83 : Relation := .fan (0,2,5) 6

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (0,3,5) 6

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (0,3,9) 7

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .fan (0,5,7) 6

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .fan (0,8,9) 7

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .fan (1,2,4) 6

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .fan (1,2,5) 6

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (1,4,9) 6

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .fan (1,5,7) 6

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨0,2,3,4,5⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨0,3,4,5,7⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨0,3,4,5,9⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨0,3,5,6,8⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨0,5,6,8,9⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨4,0,1,3,6⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨4,0,3,5,7⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .plucker ⟨9,0,4,5,8⟩

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .six 0 3 1 2 4 6

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .six 0 3 1 5 6 7

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .six 0 4 2 3 5 6

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .six 0 6 1 2 3 5

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .six 0 9 2 3 4 5

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .six 1 6 0 4 5 9

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .six 2 7 0 3 4 5

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .six 2 7 0 3 5 8

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .six 2 8 0 1 3 4

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .six 3 4 0 2 5 6

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .six 3 5 0 2 4 8

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .six 4 8 0 2 5 6

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .six 5 6 0 2 4 8

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .six 5 6 0 2 4 9

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .six 5 8 0 3 6 9

def clause124 : Clause := [(relation124.index facts true).getD []]

def relation125 : Relation := .six 6 8 0 1 4 9

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .six 6 9 0 3 4 5

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .six 7 8 0 3 4 5

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .six 7 8 2 3 5 9

def clause128 : Clause := [(relation128.index facts false).getD []]

def relation129 : Relation := .affine (0,2,3,4)

def clause129 : Clause := [(relation129.index facts false).getD []]

def relation130 : Relation := .affine (0,2,5,6)

def clause130 : Clause := [(relation130.index facts true).getD []]

def relation131 : Relation := .affine (1,3,5,6)

def clause131 : Clause := [(relation131.index facts true).getD []]

def relation132 : Relation := .affine (1,3,7,9)

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .affine (1,4,6,9)

def clause133 : Clause := [(relation133.index facts true).getD []]

def relation134 : Relation := .affine (1,5,6,9)

def clause134 : Clause := [(relation134.index facts true).getD []]

def relation135 : Relation := .affine (2,3,5,7)

def clause135 : Clause := [(relation135.index facts true).getD []]

def relation136 : Relation := .affine (2,5,7,8)

def clause136 : Clause := [(relation136.index facts true).getD []]

def terms137 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause137 : Clause := [(terms137.index facts).getD []]

theorem clause137_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause137).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms137 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms137,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation138 : Relation := .fan (0,2,3) 7

def clause138 : Clause := [(relation138.index facts true).getD []]

def relation139 : Relation := .fan (0,2,8) 7

def clause139 : Clause := [(relation139.index facts true).getD []]

def relation140 : Relation := .fan (0,4,8) 6

def clause140 : Clause := [(relation140.index facts false).getD []]

def relation141 : Relation := .fan (0,5,8) 6

def clause141 : Clause := [(relation141.index facts false).getD []]

def relation142 : Relation := .fan (1,3,4) 6

def clause142 : Clause := [(relation142.index facts true).getD []]

def relation143 : Relation := .fan (1,3,9) 7

def clause143 : Clause := [(relation143.index facts false).getD []]

def relation144 : Relation := .fan (1,5,8) 6

def clause144 : Clause := [(relation144.index facts false).getD []]

def relation145 : Relation := .fan (2,5,9) 7

def clause145 : Clause := [(relation145.index facts false).getD []]

def relation146 : Relation := .fan (2,6,8) 7

def clause146 : Clause := [(relation146.index facts false).getD []]

def relation147 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause147 : Clause := [(relation147.index facts false).getD []]

def relation148 : Relation := .plucker ⟨0,1,4,8,9⟩

def clause148 : Clause := [(relation148.index facts true).getD []]

def relation149 : Relation := .plucker ⟨0,1,5,7,9⟩

def clause149 : Clause := [(relation149.index facts true).getD []]

def relation150 : Relation := .plucker ⟨0,3,5,6,9⟩

def clause150 : Clause := [(relation150.index facts false).getD []]

def relation151 : Relation := .plucker ⟨0,4,5,8,9⟩

def clause151 : Clause := [(relation151.index facts true).getD []]

def relation152 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause152 : Clause := [(relation152.index facts false).getD []]

def relation153 : Relation := .plucker ⟨3,0,4,6,9⟩

def clause153 : Clause := [(relation153.index facts false).getD []]

def relation154 : Relation := .plucker ⟨4,0,3,5,6⟩

def clause154 : Clause := [(relation154.index facts true).getD []]

def relation155 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause155 : Clause := [(relation155.index facts false).getD []]

def relation156 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause156 : Clause := [(relation156.index facts false).getD []]

def relation157 : Relation := .plucker ⟨5,1,2,6,8⟩

def clause157 : Clause := [(relation157.index facts true).getD []]

def relation158 : Relation := .plucker ⟨6,0,2,5,8⟩

def clause158 : Clause := [(relation158.index facts false).getD []]

def relation159 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause159 : Clause := [(relation159.index facts false).getD []]

def relation160 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause160 : Clause := [(relation160.index facts false).getD []]

def relation161 : Relation := .six 0 3 2 4 7 8

def clause161 : Clause := [(relation161.index facts true).getD []]

def relation162 : Relation := .six 0 3 4 5 7 8

def clause162 : Clause := [(relation162.index facts false).getD []]

def relation163 : Relation := .six 0 4 2 5 6 8

def clause163 : Clause := [(relation163.index facts true).getD []]

def relation164 : Relation := .six 0 6 1 5 7 8

def clause164 : Clause := [(relation164.index facts false).getD []]

def relation165 : Relation := .six 0 8 1 2 5 6

def clause165 : Clause := [(relation165.index facts false).getD []]

def relation166 : Relation := .six 1 3 0 4 5 9

def clause166 : Clause := [(relation166.index facts true).getD []]

def relation167 : Relation := .six 2 3 0 1 7 9

def clause167 : Clause := [(relation167.index facts true).getD []]

def relation168 : Relation := .six 2 6 0 3 4 5

def clause168 : Clause := [(relation168.index facts true).getD []]

def relation169 : Relation := .six 2 7 0 1 3 5

def clause169 : Clause := [(relation169.index facts false).getD []]

def relation170 : Relation := .six 2 8 4 5 7 9

def clause170 : Clause := [(relation170.index facts true).getD []]

def relation171 : Relation := .six 3 6 0 1 4 9

def clause171 : Clause := [(relation171.index facts false).getD []]

def relation172 : Relation := .six 3 7 0 4 5 9

def clause172 : Clause := [(relation172.index facts false).getD []]

def relation173 : Relation := .six 3 7 0 5 6 8

def clause173 : Clause := [(relation173.index facts false).getD []]

def relation174 : Relation := .six 6 7 0 3 4 5

def clause174 : Clause := [(relation174.index facts false).getD []]

def relation175 : Relation := .six 7 8 0 2 3 9

def clause175 : Clause := [(relation175.index facts false).getD []]

def relation176 : Relation := .six 7 8 0 4 5 9

def clause176 : Clause := [(relation176.index facts true).getD []]

def relation177 : Relation := .affine (1,3,4,6)

def clause177 : Clause := [(relation177.index facts true).getD []]

def relation178 : Relation := .affine (2,3,6,7)

def clause178 : Clause := [(relation178.index facts true).getD []]

def relation179 : Relation := .affine (2,5,7,9)

def clause179 : Clause := [(relation179.index facts true).getD []]

def relation180 : Relation := .plucker ⟨5,0,3,4,6⟩

def clause180 : Clause := [(relation180.index facts false).getD []]

def relation181 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause181 : Clause := [(relation181.index facts true).getD []]

def relation182 : Relation := .six 0 9 2 4 5 8

def clause182 : Clause := [(relation182.index facts false).getD []]

def relation183 : Relation := .six 2 8 0 1 3 5

def clause183 : Clause := [(relation183.index facts false).getD []]

def relation184 : Relation := .six 2 8 0 4 5 9

def clause184 : Clause := [(relation184.index facts true).getD []]

def relation185 : Relation := .affine (0,2,5,8)

def clause185 : Clause := [(relation185.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148, clause149, clause150, clause151, clause152, clause153, clause154, clause155, clause156, clause157, clause158, clause159, clause160, clause161, clause162, clause163, clause164, clause165, clause166, clause167, clause168, clause169, clause170, clause171, clause172, clause173, clause174, clause175, clause176, clause177, clause178, clause179, clause180, clause181, clause182, clause183, clause184, clause185]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   clause80_holds S hs,
   clause81_holds S hs,
   clause82_holds S hs,
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 true (by decide) (by decide +kernel),
   clause137_holds S hs,
   UpperPairSidePair.equation_clause hs relation138 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation139 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation140 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation141 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation142 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation143 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation144 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation145 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation146 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation147 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation148 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation149 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation150 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation151 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation152 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation153 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation154 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation155 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation156 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation157 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation158 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation159 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation160 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation161 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation162 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation163 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation164 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation165 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation166 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation167 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation168 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation169 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation170 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation171 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation172 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation173 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation174 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation175 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation176 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation177 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation178 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation179 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation180 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation181 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation182 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation183 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation184 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation185 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[22, 73, 69],⟨areaIndex (3,4,6),false,(525417/1000000)⟩⟩, .regular ⟨.polynomial 1,[62, 59, 53],⟨areaIndex (1,2,3),true,(68441/200000)⟩⟩,
   .regular ⟨.polynomial 2,[63, 56, 45],⟨areaIndex (1,2,8),true,(12891/40000)⟩⟩, .regular ⟨.polynomial 3,[55, 48, 40],⟨areaIndex (2,3,6),true,(29893/100000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 52, 47],⟨areaIndex (4,7,8),false,(15551/50000)⟩⟩, .regular ⟨.polynomial 5,[90, 75, 89, 80, 26],⟨areaIndex (0,1,4),true,(61373/500000)⟩⟩,
   .regular ⟨.polynomial 6,[84, 70, 82, 74, 23],⟨areaIndex (0,2,7),true,(22521/125000)⟩⟩, .regular ⟨.polynomial 7,[82, 72, 79, 76, 25],⟨areaIndex (0,3,6),true,(151209/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 75, 79, 77, 30],⟨areaIndex (0,6,9),true,(183979/1000000)⟩⟩, .regular ⟨.polynomial 9,[79, 0, 78, 75, 26],⟨areaIndex (0,5,6),true,(108787/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[79, 73, 77, 75, 28],⟨areaIndex (0,6,9),true,(93473/500000)⟩⟩, .regular ⟨.polynomial 11,[64, 57, 7, 60, 14],⟨areaIndex (2,4,6),true,(10729/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(10729/100000)⟩, ⟨areaIndex (0,6,9),true,(93473/500000)⟩, ⟨areaIndex (0,5,6),true,(108787/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(183979/1000000)⟩, ⟨areaIndex (0,3,6),true,(151209/1000000)⟩, ⟨areaIndex (0,2,7),true,(22521/125000)⟩,
   ⟨areaIndex (0,1,4),true,(61373/500000)⟩, ⟨areaIndex (4,7,8),false,(15551/50000)⟩, ⟨areaIndex (2,3,6),true,(29893/100000)⟩,
   ⟨areaIndex (1,2,8),true,(12891/40000)⟩, ⟨areaIndex (1,2,3),true,(68441/200000)⟩, ⟨areaIndex (3,4,6),false,(525417/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65, 55, 63, 60, 13],⟨areaIndex (2,3,7),true,(165367/1000000)⟩⟩, .regular ⟨.polynomial 13,[98, 53, 88, 71, 24],⟨areaIndex (0,3,7),true,(4069/25000)⟩⟩,
   .regular ⟨.polynomial 14,[99, 53, 89, 71, 25],⟨areaIndex (0,3,9),true,(307599/1000000)⟩⟩, .regular ⟨.polynomial 15,[100, 53, 87, 74, 36],⟨areaIndex (1,3,8),true,(68079/500000)⟩⟩,
   .regular ⟨.polynomial 16,[95, 57, 90, 69, 38],⟨areaIndex (2,3,5),true,(149773/200000)⟩⟩, .regular ⟨.polynomial 17,[92, 55, 89, 58, 38],⟨areaIndex (3,4,8),true,(49157/500000)⟩⟩,
   .regular ⟨.polynomial 18,[78, 5, 76, 71, 32],⟨areaIndex (3,4,7),true,(35169/125000)⟩⟩, .regular ⟨.polynomial 19,[78, 6, 77, 2, 33],⟨areaIndex (3,5,7),true,(6131/20000)⟩⟩,
   .regular ⟨.polynomial 20,[98, 61, 90, 73, 42],⟨areaIndex (2,4,5),true,(4783/31250)⟩⟩, .regular ⟨.polynomial 21,[91, 52, 88, 53, 39],⟨areaIndex (4,5,9),true,(151209/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[75, 56, 10, 63, 24],⟨areaIndex (3,4,6),true,(103503/500000)⟩⟩, .regular ⟨.polynomial 23,[107, 64, 93, 82, 44],⟨areaIndex (1,4,5),true,(4469/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(4469/40000)⟩, ⟨areaIndex (3,4,6),true,(103503/500000)⟩, ⟨areaIndex (4,5,9),true,(151209/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(4783/31250)⟩, ⟨areaIndex (3,5,7),true,(6131/20000)⟩, ⟨areaIndex (3,4,7),true,(35169/125000)⟩,
   ⟨areaIndex (3,4,8),true,(49157/500000)⟩, ⟨areaIndex (2,3,5),true,(149773/200000)⟩, ⟨areaIndex (1,3,8),true,(68079/500000)⟩,
   ⟨areaIndex (0,3,9),true,(307599/1000000)⟩, ⟨areaIndex (0,3,7),true,(4069/25000)⟩, ⟨areaIndex (2,3,7),true,(165367/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[98, 70, 14, 7, 48],⟨areaIndex (3,5,6),true,(234637/1000000)⟩⟩, .regular ⟨.polynomial 25,[1, 17, 59, 110, 81, 99, 47],⟨areaIndex (1,5,6),true,(30439/200000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 18, 60, 105, 72, 101, 47],⟨areaIndex (2,4,6),true,(186449/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 99, 59, 106, 74, 101, 49],⟨areaIndex (2,5,8),true,(364033/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[62, 14, 58, 103, 61, 20, 49],⟨areaIndex (4,6,7),true,(62959/500000)⟩⟩, .regular ⟨.polynomial 29,[61, 14, 60, 103, 7, 101, 51],⟨areaIndex (5,8,9),true,(1507/10000)⟩⟩,
   .regular ⟨.polynomial 30,[92, 95, 3, 111, 86, 107, 48],⟨areaIndex (1,2,6),true,(109069/500000)⟩⟩, .regular ⟨.polynomial 31,[90, 96, 6, 112, 5, 103, 46],⟨areaIndex (1,3,6),true,(125667/500000)⟩⟩,
   .regular ⟨.polynomial 32,[30, 96, 19, 112, 90, 108, 52],⟨areaIndex (1,2,7),true,(168371/1000000)⟩⟩, .regular ⟨.polynomial 33,[93, 97, 14, 113, 91, 100, 53],⟨areaIndex (1,4,7),true,(345883/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[94, 98, 15, 114, 92, 101, 42],⟨areaIndex (0,3,9),true,(349781/1000000)⟩⟩, .regular ⟨.polynomial 34,[94, 99, 15, 115, 93, 101, 55],⟨areaIndex (1,5,7),true,(91833/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(91833/250000)⟩, ⟨areaIndex (0,3,9),true,(349781/1000000)⟩, ⟨areaIndex (1,4,7),true,(345883/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(168371/1000000)⟩, ⟨areaIndex (1,3,6),true,(125667/500000)⟩, ⟨areaIndex (1,2,6),true,(109069/500000)⟩,
   ⟨areaIndex (5,8,9),true,(1507/10000)⟩, ⟨areaIndex (4,6,7),true,(62959/500000)⟩, ⟨areaIndex (2,5,8),true,(364033/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(186449/1000000)⟩, ⟨areaIndex (1,5,6),true,(30439/200000)⟩, ⟨areaIndex (3,5,6),true,(234637/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[94, 99, 72, 116, 20, 100, 56],⟨areaIndex (1,7,8),true,(105121/1000000)⟩⟩, .regular ⟨.polynomial 36,[90, 26, 14, 113, 10, 2, 54],⟨areaIndex (2,3,6),true,(168897/500000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 102, 71, 114, 86, 104, 55],⟨areaIndex (2,5,7),true,(7001/50000)⟩⟩, .regular ⟨.polynomial 38,[12, 103, 10, 115, 87, 28, 56],⟨areaIndex (2,6,7),true,(93741/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[33, 24, 83, 125, 117, 98, 54],⟨areaIndex (0,7,8),true,(65863/500000)⟩⟩, .regular ⟨.polynomial 40,[70, 126, 105, 100, 107, 99, 57],⟨areaIndex (1,3,9),true,(20817/62500)⟩⟩,
   .regular ⟨.polynomial 41,[90, 26, 85, 102, 89, 100, 56],⟨areaIndex (4,7,8),true,(80867/500000)⟩⟩, .regular ⟨.polynomial 41,[91, 27, 86, 103, 90, 101, 38],⟨areaIndex (1,2,3),true,(342937/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 28, 87, 103, 16, 102, 58],⟨areaIndex (5,7,8),true,(193253/1000000)⟩⟩, .regular ⟨.polynomial 43,[5, 29, 88, 13, 89, 103, 59],⟨areaIndex (6,7,8),true,(47071/500000)⟩⟩,
   .regular ⟨.polynomial 44,[90, 40, 111, 108, 123, 102, 53],⟨areaIndex (0,2,6),true,(36881/200000)⟩⟩, .regular ⟨.polynomial 45,[121, 103, 22, 41, 39, 23, 58],⟨areaIndex (0,5,6),true,(12369/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(12369/100000)⟩, ⟨areaIndex (0,2,6),true,(36881/200000)⟩, ⟨areaIndex (6,7,8),true,(47071/500000)⟩,
   ⟨areaIndex (5,7,8),true,(193253/1000000)⟩, ⟨areaIndex (1,2,3),true,(342937/1000000)⟩, ⟨areaIndex (4,7,8),true,(80867/500000)⟩,
   ⟨areaIndex (1,3,9),true,(20817/62500)⟩, ⟨areaIndex (0,7,8),true,(65863/500000)⟩, ⟨areaIndex (2,6,7),true,(93741/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(7001/50000)⟩, ⟨areaIndex (2,3,6),true,(168897/500000)⟩, ⟨areaIndex (1,7,8),true,(105121/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[2, 42, 7, 104, 113, 14, 55],⟨areaIndex (0,6,7),true,(96039/1000000)⟩⟩, .regular ⟨.polynomial 47,[32, 105, 95, 109, 11, 25, 62],⟨areaIndex (3,5,6),true,(241281/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 132, 2, 108, 42, 14, 71],⟨areaIndex (1,6,7),true,(135321/1000000)⟩⟩, .regular ⟨.polynomial 49,[136, 99, 126, 18, 45, 38, 62],⟨areaIndex (0,2,7),true,(23/125)⟩⟩,
   .regular ⟨.polynomial 50,[127, 95, 34, 0, 124, 100, 70],⟨areaIndex (2,3,7),true,(94291/500000)⟩⟩, .regular ⟨.polynomial 51,[99, 113, 27, 106, 22, 94, 52],⟨areaIndex (1,2,5),true,(73831/200000)⟩⟩,
   .regular ⟨.polynomial 51,[100, 114, 28, 107, 23, 95, 66],⟨areaIndex (3,4,6),true,(271429/1000000)⟩⟩, .regular ⟨.polynomial 52,[86, 129, 118, 96, 122, 93, 73],⟨areaIndex (3,5,9),true,(320287/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 91, 11, 106, 99, 0, 56],⟨areaIndex (3,7,9),true,(103197/1000000)⟩⟩, .regular ⟨.polynomial 54,[142, 91, 131, 113, 141, 2, 67],⟨areaIndex (0,4,6),true,(29917/250000)⟩⟩,
   .regular ⟨.polynomial 55,[132, 89, 124, 40, 23, 90, 76],⟨areaIndex (3,5,9),true,(170753/500000)⟩⟩, .regular ⟨.polynomial 56,[15, 91, 118, 106, 5, 41, 62],⟨areaIndex (1,4,8),true,(6263/20000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(6263/20000)⟩, ⟨areaIndex (3,5,9),true,(170753/500000)⟩, ⟨areaIndex (0,4,6),true,(29917/250000)⟩,
   ⟨areaIndex (3,7,9),true,(103197/1000000)⟩, ⟨areaIndex (3,5,9),true,(320287/1000000)⟩, ⟨areaIndex (3,4,6),true,(271429/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(73831/200000)⟩, ⟨areaIndex (2,3,7),true,(94291/500000)⟩, ⟨areaIndex (0,2,7),true,(23/125)⟩,
   ⟨areaIndex (1,6,7),true,(135321/1000000)⟩, ⟨areaIndex (3,5,6),true,(241281/1000000)⟩, ⟨areaIndex (0,6,7),true,(96039/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 57,[106, 0, 34, 107, 29, 92, 72],⟨areaIndex (4,6,8),true,(64283/500000)⟩⟩, .regular ⟨.polynomial 58,[140, 95, 114, 13, 136, 107, 86],⟨areaIndex (3,5,6),true,(4494/15625)⟩⟩,
   .regular ⟨.polynomial 59,[109, 36, 2, 108, 59, 96, 75],⟨areaIndex (5,6,8),true,(69837/500000)⟩⟩, .regular ⟨.polynomial 60,[148, 20, 138, 26, 57, 99, 74],⟨areaIndex (0,7,8),true,(36759/250000)⟩⟩,
   .regular ⟨.polynomial 61,[139, 93, 105, 128, 134, 7, 85],⟨areaIndex (4,7,9),true,(22241/200000)⟩⟩, .regular ⟨.polynomial 62,[92, 145, 131],⟨areaIndex (1,5,9),true,(179901/250000)⟩⟩,
   .regular ⟨.polynomial 63,[19, 8, 39],⟨areaIndex (0,2,4),true,(245261/500000)⟩⟩, .regular ⟨.polynomial 64,[91, 143, 133],⟨areaIndex (2,5,9),true,(88679/250000)⟩⟩,
   .regular ⟨.polynomial 65,[16, 4, 111],⟨areaIndex (0,2,8),true,(106009/250000)⟩⟩, .regular ⟨.polynomial 66,[144, 55, 88],⟨areaIndex (3,4,7),true,(357753/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[145, 35, 87],⟨areaIndex (3,4,9),true,(146607/500000)⟩⟩, .regular ⟨.polynomial 68,[57, 135, 14],⟨areaIndex (0,3,9),true,(358957/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(358957/1000000)⟩, ⟨areaIndex (3,4,9),true,(146607/500000)⟩, ⟨areaIndex (3,4,7),true,(357753/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(106009/250000)⟩, ⟨areaIndex (2,5,9),true,(88679/250000)⟩, ⟨areaIndex (0,2,4),true,(245261/500000)⟩,
   ⟨areaIndex (1,5,9),true,(179901/250000)⟩, ⟨areaIndex (4,7,9),true,(22241/200000)⟩, ⟨areaIndex (0,7,8),true,(36759/250000)⟩,
   ⟨areaIndex (5,6,8),true,(69837/500000)⟩, ⟨areaIndex (3,5,6),true,(4494/15625)⟩, ⟨areaIndex (4,6,8),true,(64283/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 69,[14, 23, 43],⟨areaIndex (0,4,7),true,(2733/8000)⟩⟩, .regular ⟨.polynomial 70,[15, 138, 12],⟨areaIndex (0,4,8),true,(170617/500000)⟩⟩,
   .regular ⟨.polynomial 71,[26, 139, 11],⟨areaIndex (0,5,8),true,(89091/250000)⟩⟩, .regular ⟨.polynomial 72,[11, 139, 103],⟨areaIndex (0,8,9),true,(83259/250000)⟩⟩,
   .regular ⟨.polynomial 73,[43, 134, 23],⟨areaIndex (1,2,3),true,(449953/1000000)⟩⟩, .regular ⟨.polynomial 74,[46, 51, 123],⟨areaIndex (1,2,5),true,(463333/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[45, 41, 121],⟨areaIndex (1,2,8),true,(91623/250000)⟩⟩, .regular ⟨.polynomial 76,[53, 28, 109],⟨areaIndex (1,5,7),true,(95129/250000)⟩⟩,
   .regular ⟨.polynomial 77,[128, 123, 37],⟨areaIndex (2,4,8),true,(173867/500000)⟩⟩, .regular ⟨.polynomial 78,[129, 123, 16],⟨areaIndex (2,4,9),true,(59441/200000)⟩⟩,
   .regular ⟨.polynomial 79,[120, 118, 37],⟨areaIndex (3,5,7),true,(379253/1000000)⟩⟩, .support 80 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [157, 105] ⟨areaIndex (0,4,5),true,(4487/31250)⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(4487/31250)⟩, ⟨areaIndex (3,5,7),true,(379253/1000000)⟩, ⟨areaIndex (2,4,9),true,(59441/200000)⟩,
   ⟨areaIndex (2,4,8),true,(173867/500000)⟩, ⟨areaIndex (1,5,7),true,(95129/250000)⟩, ⟨areaIndex (1,2,8),true,(91623/250000)⟩,
   ⟨areaIndex (1,2,5),true,(463333/1000000)⟩, ⟨areaIndex (1,2,3),true,(449953/1000000)⟩, ⟨areaIndex (0,8,9),true,(83259/250000)⟩,
   ⟨areaIndex (0,5,8),true,(89091/250000)⟩, ⟨areaIndex (0,4,8),true,(170617/500000)⟩, ⟨areaIndex (0,4,7),true,(2733/8000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.support 81 ⟨areaIndex (0,3,4), areaIndex (0,3,5), areaIndex (3,4,5), (897/1000)⟩ [159, 105] ⟨areaIndex (3,4,5),true,(118017/1000000)⟩, .regular ⟨.polynomial 82,[0],⟨areaIndex (2,3,5),false,(881983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[110, 132, 38, 39, 12, 5, 118],⟨areaIndex (4,6,8),true,(45183/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[111, 133, 39, 40, 154, 5, 65],⟨areaIndex (4,6,9),true,(261349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[111, 131, 24, 36, 16, 138, 123],⟨areaIndex (3,7,9),true,(25933/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[110, 127, 14, 161, 171, 147, 9],⟨areaIndex (1,7,8),true,(16843/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[111, 128, 15, 162, 170, 48, 24],⟨areaIndex (1,8,9),true,(338647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[112, 129, 16, 163, 167, 141, 23],⟨areaIndex (2,8,9),true,(37357/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[113, 130, 17, 164, 167, 7],⟨areaIndex (3,4,8),true,(101439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,0,2, false⟩,[111, 6, 158, 35, 26, 24],⟨areaIndex (0,2,6),true,(4977/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[112, 7, 159, 36, 169, 166],⟨areaIndex (0,3,6),true,(156333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,0,9, false⟩,[113, 8, 160, 37, 162, 19],⟨areaIndex (0,6,9),true,(215677/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(215677/1000000)⟩, ⟨areaIndex (0,3,6),true,(156333/1000000)⟩, ⟨areaIndex (0,2,6),true,(4977/25000)⟩,
   ⟨areaIndex (3,4,8),true,(101439/1000000)⟩, ⟨areaIndex (2,8,9),true,(37357/250000)⟩, ⟨areaIndex (1,8,9),true,(338647/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(16843/125000)⟩, ⟨areaIndex (3,7,9),true,(25933/200000)⟩, ⟨areaIndex (4,6,9),true,(261349/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(45183/250000)⟩, ⟨areaIndex (2,3,5),false,(881983/1000000)⟩, ⟨areaIndex (3,4,5),true,(118017/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,4), 6,1,3, false⟩,[114, 9, 161, 38, 181, 156, 80],⟨areaIndex (1,3,6),true,(123/400)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,3,7, true⟩,[115, 10, 162, 39, 83, 27, 133],⟨areaIndex (3,6,7),true,(33983/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,0,5, true⟩,[115, 10, 2, 40, 14, 164],⟨areaIndex (0,5,6),true,(37977/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[116, 34, 163, 26, 179, 154],⟨areaIndex (1,7,9),true,(191/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,0,9, false⟩,[115, 37, 165, 1, 166, 24],⟨areaIndex (0,6,9),true,(111809/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[116, 38, 166, 2, 187, 23, 22],⟨areaIndex (1,2,6),true,(121259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[117, 39, 167, 3, 184, 22, 12],⟨areaIndex (1,6,7),true,(45117/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,9, false⟩,[118, 40, 168, 4, 183, 37, 12],⟨areaIndex (1,6,9),true,(348041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[118, 51, 162, 71, 185, 35, 176],⟨areaIndex (0,7,8),true,(162717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[117, 151, 79, 3, 165, 158, 20],⟨areaIndex (3,4,6),true,(160281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,8,9, true⟩,[118, 152, 80, 4, 15, 14, 76],⟨areaIndex (6,8,9),true,(34897/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[116, 18, 7, 165, 190, 12, 6],⟨areaIndex (0,6,7),true,(5281/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(5281/40000)⟩, ⟨areaIndex (6,8,9),true,(34897/200000)⟩, ⟨areaIndex (3,4,6),true,(160281/500000)⟩,
   ⟨areaIndex (0,7,8),true,(162717/1000000)⟩, ⟨areaIndex (1,6,9),true,(348041/1000000)⟩, ⟨areaIndex (1,6,7),true,(45117/250000)⟩,
   ⟨areaIndex (1,2,6),true,(121259/500000)⟩, ⟨areaIndex (0,6,9),true,(111809/500000)⟩, ⟨areaIndex (1,7,9),true,(191/1600)⟩,
   ⟨areaIndex (0,5,6),true,(37977/250000)⟩, ⟨areaIndex (3,6,7),true,(33983/200000)⟩, ⟨areaIndex (1,3,6),true,(123/400)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[114, 20, 4, 164, 192, 24, 174],⟨areaIndex (0,5,6),true,(43867/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[113, 39, 157, 56, 155, 47, 143],⟨areaIndex (5,6,7),true,(114581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[24, 27, 71, 57, 33, 32],⟨areaIndex (1,2,7),true,(341/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[111, 66, 154, 72, 161, 52, 146],⟨areaIndex (3,7,9),true,(132239/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[18, 3, 158],⟨areaIndex (0,2,5),true,(116887/250000)⟩⟩, .regular ⟨.polynomial 84,[134, 18, 4],⟨areaIndex (3,5,6),false,(412661/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[100, 178, 2],⟨areaIndex (0,3,9),true,(387999/1000000)⟩⟩, .regular ⟨.polynomial 86,[6, 7, 5],⟨areaIndex (0,5,7),true,(211037/500000)⟩⟩,
   .regular ⟨.polynomial 87,[11, 180, 144],⟨areaIndex (0,8,9),true,(348717/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 175, 64],⟨areaIndex (1,2,3),true,(226041/500000)⟩⟩,
   .regular ⟨.polynomial 88,[16, 174, 91],⟨areaIndex (1,2,4),true,(521967/1000000)⟩⟩, .regular ⟨.polynomial 89,[17, 93, 165],⟨areaIndex (1,2,5),true,(487713/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(487713/1000000)⟩, ⟨areaIndex (1,2,4),true,(521967/1000000)⟩, ⟨areaIndex (1,2,3),true,(226041/500000)⟩,
   ⟨areaIndex (0,8,9),true,(348717/1000000)⟩, ⟨areaIndex (0,5,7),true,(211037/500000)⟩, ⟨areaIndex (0,3,9),true,(387999/1000000)⟩,
   ⟨areaIndex (3,5,6),false,(412661/1000000)⟩, ⟨areaIndex (0,2,5),true,(116887/250000)⟩, ⟨areaIndex (3,7,9),true,(132239/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(341/2000)⟩, ⟨areaIndex (5,6,7),true,(114581/1000000)⟩, ⟨areaIndex (0,5,6),true,(43867/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 2,[9, 30, 163],⟨areaIndex (1,2,8),true,(99561/250000)⟩⟩, .regular ⟨.polynomial 90,[177, 17, 33],⟨areaIndex (1,4,9),true,(70239/100000)⟩⟩,
   .regular ⟨.polynomial 91,[96, 19, 12],⟨areaIndex (1,5,7),true,(111811/250000)⟩⟩, .regular ⟨.polynomial 3,[70, 83, 25],⟨areaIndex (2,3,6),true,(226119/500000)⟩⟩,
   .regular ⟨.polynomial 5,[209, 40, 208, 199, 145],⟨areaIndex (0,1,4),true,(28471/200000)⟩⟩, .regular ⟨.polynomial 92,[204, 41, 12, 200, 146],⟨areaIndex (0,2,4),true,(541871/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[201, 10, 112, 42, 147],⟨areaIndex (0,4,7),true,(53107/125000)⟩⟩, .regular ⟨.polynomial 94,[202, 193, 12, 43, 144],⟨areaIndex (0,3,5),true,(715921/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[203, 194, 13, 44, 149],⟨areaIndex (0,4,9),true,(11278/15625)⟩⟩, .regular ⟨.polynomial 94,[150, 146, 14, 45, 204],⟨areaIndex (0,5,9),false,(724867/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[151, 147, 205, 196, 46],⟨areaIndex (0,3,9),false,(537189/1000000)⟩⟩, .regular ⟨.polynomial 95,[3, 196, 203, 22, 146],⟨areaIndex (0,3,6),true,(40253/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(40253/250000)⟩, ⟨areaIndex (0,3,9),false,(537189/1000000)⟩, ⟨areaIndex (0,5,9),false,(724867/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(11278/15625)⟩, ⟨areaIndex (0,3,5),true,(715921/1000000)⟩, ⟨areaIndex (0,4,7),true,(53107/125000)⟩,
   ⟨areaIndex (0,2,4),true,(541871/1000000)⟩, ⟨areaIndex (0,1,4),true,(28471/200000)⟩, ⟨areaIndex (2,3,6),true,(226119/500000)⟩,
   ⟨areaIndex (1,5,7),true,(111811/250000)⟩, ⟨areaIndex (1,4,9),true,(70239/100000)⟩, ⟨areaIndex (1,2,8),true,(99561/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 96,[23, 15, 198, 197, 147],⟨areaIndex (0,6,9),true,(122101/500000)⟩⟩, .regular ⟨.polynomial 97,[7, 183, 209, 186, 159],⟨areaIndex (2,4,9),true,(75667/250000)⟩⟩,
   .regular ⟨.polynomial 98,[219, 187, 209, 16, 145],⟨areaIndex (0,2,3),true,(576757/1000000)⟩⟩, .regular ⟨.polynomial 13,[220, 65, 210, 193, 146],⟨areaIndex (0,3,7),true,(188261/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[221, 43, 208, 196, 158],⟨areaIndex (1,3,8),true,(136803/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 52, 9, 190, 159],⟨areaIndex (2,3,5),true,(99259/125000)⟩⟩,
   .regular ⟨.polynomial 100,[10, 67, 23, 53, 160],⟨areaIndex (3,5,9),true,(71887/200000)⟩⟩, .regular ⟨.polynomial 101,[211, 68, 24, 46, 161],⟨areaIndex (3,8,9),true,(46827/500000)⟩⟩,
   .regular ⟨.polynomial 102,[15, 55, 56, 200, 162],⟨areaIndex (1,4,5),true,(85649/500000)⟩⟩, .regular ⟨.polynomial 103,[16, 35, 216, 197, 152],⟨areaIndex (0,4,6),true,(61811/500000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 57, 58, 195, 164],⟨areaIndex (2,4,5),true,(229959/1000000)⟩⟩, .regular ⟨.polynomial 104,[59, 73, 16, 58, 165],⟨areaIndex (4,5,7),true,(35671/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(35671/250000)⟩, ⟨areaIndex (2,4,5),true,(229959/1000000)⟩, ⟨areaIndex (0,4,6),true,(61811/500000)⟩,
   ⟨areaIndex (1,4,5),true,(85649/500000)⟩, ⟨areaIndex (3,8,9),true,(46827/500000)⟩, ⟨areaIndex (3,5,9),true,(71887/200000)⟩,
   ⟨areaIndex (2,3,5),true,(99259/125000)⟩, ⟨areaIndex (1,3,8),true,(136803/1000000)⟩, ⟨areaIndex (0,3,7),true,(188261/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(576757/1000000)⟩, ⟨areaIndex (2,4,9),true,(75667/250000)⟩, ⟨areaIndex (0,6,9),true,(122101/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 24,[16, 190, 35, 6, 30],⟨areaIndex (0,2,5),true,(31187/62500)⟩⟩, .regular ⟨.polynomial 105,[160, 59, 0, 183, 17],⟨areaIndex (2,5,8),false,(569467/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[62, 7, 212, 61, 167],⟨areaIndex (4,5,9),true,(179341/1000000)⟩⟩, .regular ⟨.polynomial 107,[227, 176, 211, 81, 17],⟨areaIndex (1,7,9),true,(121233/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[33, 1, 214, 77, 165],⟨areaIndex (3,5,9),true,(22739/62500)⟩⟩, .regular ⟨.polynomial 109,[215, 180, 32, 2, 166],⟨areaIndex (5,8,9),true,(169313/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[31, 18, 123, 235, 206, 15, 172],⟨areaIndex (1,2,6),true,(269163/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 19, 185, 236, 207, 23, 173],⟨areaIndex (1,5,6),true,(170083/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[0, 16, 42, 237, 29, 20, 173],⟨areaIndex (1,6,7),true,(184157/1000000)⟩⟩, .regular ⟨.polynomial 26,[10, 21, 187, 18, 199, 228, 174],⟨areaIndex (2,4,6),true,(208481/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[188, 18, 44, 229, 10, 22, 175],⟨areaIndex (4,6,7),true,(20149/125000)⟩⟩, .regular ⟨.polynomial 112,[17, 13, 201, 230, 31, 71, 41],⟨areaIndex (0,2,4),true,(551641/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(551641/1000000)⟩, ⟨areaIndex (4,6,7),true,(20149/125000)⟩, ⟨areaIndex (2,4,6),true,(208481/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(184157/1000000)⟩, ⟨areaIndex (1,5,6),true,(170083/1000000)⟩, ⟨areaIndex (1,2,6),true,(269163/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(169313/1000000)⟩, ⟨areaIndex (3,5,9),true,(22739/62500)⟩, ⟨areaIndex (1,7,9),true,(121233/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(179341/1000000)⟩, ⟨areaIndex (2,5,8),false,(569467/1000000)⟩, ⟨areaIndex (0,2,5),true,(31187/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 113,[38, 47, 18, 239, 36, 24, 166],⟨areaIndex (0,2,6),true,(29719/125000)⟩⟩, .regular ⟨.polynomial 32,[39, 221, 104, 237, 215, 233, 26],⟨areaIndex (1,2,7),true,(103179/500000)⟩⟩,
   .regular ⟨.polynomial 114,[72, 175, 73, 234, 15, 43, 224],⟨areaIndex (2,3,4),false,(24287/31250)⟩⟩, .regular ⟨.polynomial 38,[5, 223, 4, 235, 207, 26, 176],⟨areaIndex (2,6,7),true,(23373/200000)⟩⟩,
   .regular ⟨.polynomial 41,[208, 23, 203, 220, 79, 218, 174],⟨areaIndex (4,7,8),true,(85759/500000)⟩⟩, .regular ⟨.polynomial 115,[77, 57, 14, 244, 227, 217, 178],⟨areaIndex (1,5,6),true,(174793/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[247, 210, 237, 4, 37, 109, 173],⟨areaIndex (0,2,7),true,(220927/1000000)⟩⟩, .regular ⟨.polynomial 116,[78, 0, 79, 110, 35, 211, 185],⟨areaIndex (2,5,7),true,(168299/1000000)⟩⟩,
   .regular ⟨.polynomial 117,[36, 207, 202, 1, 236, 0, 179],⟨areaIndex (2,3,7),true,(199623/1000000)⟩⟩, .regular ⟨.polynomial 118,[250, 84, 240, 44, 40, 216, 176],⟨areaIndex (0,2,8),true,(453023/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[212, 241, 57, 219, 9, 81, 190],⟨areaIndex (3,4,6),true,(344503/1000000)⟩⟩, .regular ⟨.polynomial 120,[185, 81, 11, 205, 1, 82, 39],⟨areaIndex (2,4,8),false,(449973/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(449973/1000000)⟩, ⟨areaIndex (3,4,6),true,(344503/1000000)⟩, ⟨areaIndex (0,2,8),true,(453023/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(199623/1000000)⟩, ⟨areaIndex (2,5,7),true,(168299/1000000)⟩, ⟨areaIndex (0,2,7),true,(220927/1000000)⟩,
   ⟨areaIndex (1,5,6),true,(174793/1000000)⟩, ⟨areaIndex (4,7,8),true,(85759/500000)⟩, ⟨areaIndex (2,6,7),true,(23373/200000)⟩,
   ⟨areaIndex (2,3,4),false,(24287/31250)⟩, ⟨areaIndex (1,2,7),true,(103179/500000)⟩, ⟨areaIndex (0,2,6),true,(29719/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 120,[12, 206, 87, 40, 2, 83, 82],⟨areaIndex (0,4,8),true,(401047/1000000)⟩⟩, .regular ⟨.polynomial 54,[254, 203, 41, 225, 253, 2, 179],⟨areaIndex (0,4,6),true,(128733/1000000)⟩⟩,
   .regular ⟨.polynomial 121,[216, 1, 61, 89, 13, 202, 194],⟨areaIndex (4,6,8),true,(193523/1000000)⟩⟩, .regular ⟨.polynomial 58,[36, 205, 224, 62, 246, 217, 57],⟨areaIndex (0,2,4),true,(290741/500000)⟩⟩,
   .regular ⟨.polynomial 58,[37, 206, 225, 63, 247, 218, 197],⟨areaIndex (3,5,6),true,(171251/500000)⟩⟩, .regular ⟨.polynomial 122,[92, 64, 4, 219, 7, 207, 198],⟨areaIndex (5,6,8),true,(40093/200000)⟩⟩,
   .regular ⟨.polynomial 123,[40, 65, 45, 220, 250, 208, 199],⟨areaIndex (5,6,9),true,(6537/31250)⟩⟩, .regular ⟨.polynomial 124,[43, 25, 42, 213, 60, 1, 190],⟨areaIndex (3,6,9),true,(248129/1000000)⟩⟩,
   .regular ⟨.polynomial 125,[51, 69, 54, 241, 256, 5, 193],⟨areaIndex (1,6,8),true,(8911/50000)⟩⟩, .regular ⟨.polynomial 126,[252, 2, 92, 44, 93, 1, 198],⟨areaIndex (4,6,9),true,(140787/500000)⟩⟩,
   .regular ⟨.polynomial 60,[263, 17, 253, 88, 53, 214, 189],⟨areaIndex (0,7,8),true,(87659/500000)⟩⟩, .regular ⟨.polynomial 127,[94, 0, 95, 215, 51, 18, 201],⟨areaIndex (5,7,8),true,(220457/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(220457/1000000)⟩, ⟨areaIndex (0,7,8),true,(87659/500000)⟩, ⟨areaIndex (4,6,9),true,(140787/500000)⟩,
   ⟨areaIndex (1,6,8),true,(8911/50000)⟩, ⟨areaIndex (3,6,9),true,(248129/1000000)⟩, ⟨areaIndex (5,6,9),true,(6537/31250)⟩,
   ⟨areaIndex (5,6,8),true,(40093/200000)⟩, ⟨areaIndex (3,5,6),true,(171251/500000)⟩, ⟨areaIndex (0,2,4),true,(290741/500000)⟩,
   ⟨areaIndex (4,6,8),true,(193523/1000000)⟩, ⟨areaIndex (0,4,6),true,(128733/1000000)⟩, ⟨areaIndex (0,4,8),true,(401047/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 128,[31, 223, 112, 216, 230, 0, 94],⟨areaIndex (7,8,9),true,(99011/1000000)⟩⟩, .regular ⟨.polynomial 61,[256, 210, 96, 245, 97, 69, 202],⟨areaIndex (4,7,9),true,(3967/31250)⟩⟩,
   .regular ⟨.polynomial 129,[207, 257, 23],⟨areaIndex (0,2,3),false,(391889/500000)⟩⟩, .regular ⟨.polynomial 130,[26, 74, 229],⟨areaIndex (0,2,5),true,(25311/50000)⟩⟩,
   .regular ⟨.polynomial 65,[21, 5, 227],⟨areaIndex (0,2,8),true,(97849/200000)⟩⟩, .regular ⟨.polynomial 66,[260, 49, 204],⟨areaIndex (3,4,7),true,(191627/500000)⟩⟩,
   .regular ⟨.polynomial 67,[261, 71, 203],⟨areaIndex (3,4,9),true,(41429/125000)⟩⟩, .regular ⟨.polynomial 68,[51, 251, 75],⟨areaIndex (0,3,9),true,(827/2000)⟩⟩,
   .regular ⟨.polynomial 70,[18, 253, 17],⟨areaIndex (0,4,8),true,(51907/125000)⟩⟩, .regular ⟨.polynomial 71,[80, 254, 15],⟨areaIndex (0,5,8),true,(468933/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[11, 254, 9],⟨areaIndex (0,8,9),true,(367329/1000000)⟩⟩, .regular ⟨.polynomial 73,[33, 249, 26],⟨areaIndex (1,2,3),true,(498981/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(498981/1000000)⟩, ⟨areaIndex (0,8,9),true,(367329/1000000)⟩, ⟨areaIndex (0,5,8),true,(468933/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(51907/125000)⟩, ⟨areaIndex (0,3,9),true,(827/2000)⟩, ⟨areaIndex (3,4,9),true,(41429/125000)⟩,
   ⟨areaIndex (3,4,7),true,(191627/500000)⟩, ⟨areaIndex (0,2,8),true,(97849/200000)⟩, ⟨areaIndex (0,2,5),true,(25311/50000)⟩,
   ⟨areaIndex (0,2,3),false,(391889/500000)⟩, ⟨areaIndex (4,7,9),true,(3967/31250)⟩, ⟨areaIndex (7,8,9),true,(99011/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 74,[41, 30, 238],⟨areaIndex (1,2,5),true,(134239/250000)⟩⟩, .regular ⟨.polynomial 131,[96, 31, 20],⟨areaIndex (1,3,5),true,(164959/200000)⟩⟩,
   .regular ⟨.polynomial 132,[252, 46, 82],⟨areaIndex (1,3,9),true,(43309/125000)⟩⟩, .regular ⟨.polynomial 133,[251, 91, 17],⟨areaIndex (1,4,9),true,(144523/200000)⟩⟩,
   .regular ⟨.polynomial 76,[34, 43, 86],⟨areaIndex (1,5,7),true,(473531/1000000)⟩⟩, .regular ⟨.polynomial 134,[35, 93, 22],⟨areaIndex (1,5,9),true,(366009/500000)⟩⟩,
   .regular ⟨.polynomial 135,[112, 33, 34],⟨areaIndex (3,5,7),false,(514061/1000000)⟩⟩, .regular ⟨.polynomial 77,[247, 242, 38],⟨areaIndex (2,4,8),true,(178759/500000)⟩⟩,
   .regular ⟨.polynomial 78,[248, 242, 18],⟨areaIndex (2,4,9),true,(19559/62500)⟩⟩, .regular ⟨.polynomial 136,[37, 244, 21],⟨areaIndex (2,5,8),true,(120439/250000)⟩⟩,
   .regular ⟨.polynomial 79,[240, 238, 22],⟨areaIndex (3,5,7),true,(406457/1000000)⟩⟩, .support 80 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [75, 225] ⟨areaIndex (0,4,5),true,(148119/1000000)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(148119/1000000)⟩, ⟨areaIndex (3,5,7),true,(406457/1000000)⟩, ⟨areaIndex (2,5,8),true,(120439/250000)⟩,
   ⟨areaIndex (2,4,9),true,(19559/62500)⟩, ⟨areaIndex (2,4,8),true,(178759/500000)⟩, ⟨areaIndex (3,5,7),false,(514061/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(366009/500000)⟩, ⟨areaIndex (1,5,7),true,(473531/1000000)⟩, ⟨areaIndex (1,4,9),true,(144523/200000)⟩,
   ⟨areaIndex (1,3,9),true,(43309/125000)⟩, ⟨areaIndex (1,3,5),true,(164959/200000)⟩, ⟨areaIndex (1,2,5),true,(134239/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 137,[61],⟨areaIndex (2,3,4),false,(770041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[229, 251, 96, 48, 280, 258, 120],⟨areaIndex (3,4,6),true,(366513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[230, 252, 97, 49, 17, 6, 238],⟨areaIndex (4,6,8),true,(863/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[231, 253, 98, 50, 78, 6, 60],⟨areaIndex (4,6,9),true,(74521/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,5,8, true⟩,[232, 254, 99, 51, 18, 6],⟨areaIndex (5,6,8),true,(205927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[232, 252, 30, 46, 21, 259, 69],⟨areaIndex (3,7,9),true,(68699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,4,5, false⟩,[232, 4, 40, 78, 6, 125],⟨areaIndex (4,5,6),true,(1526/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[233, 118, 22, 283, 23, 24],⟨areaIndex (3,8,9),true,(51143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, false⟩,[233, 250, 22, 284, 297, 296],⟨areaIndex (0,1,8),true,(38679/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[234, 251, 23, 285, 298, 19],⟨areaIndex (1,3,8),true,(69543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[235, 252, 24, 286, 296, 272, 17],⟨areaIndex (1,7,8),true,(36591/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[236, 253, 25, 287, 295, 20, 17],⟨areaIndex (1,8,9),true,(364931/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(364931/1000000)⟩, ⟨areaIndex (1,7,8),true,(36591/250000)⟩, ⟨areaIndex (1,3,8),true,(69543/500000)⟩,
   ⟨areaIndex (0,1,8),true,(38679/200000)⟩, ⟨areaIndex (3,8,9),true,(51143/500000)⟩, ⟨areaIndex (4,5,6),true,(1526/15625)⟩,
   ⟨areaIndex (3,7,9),true,(68699/500000)⟩, ⟨areaIndex (5,6,8),true,(205927/1000000)⟩, ⟨areaIndex (4,6,9),true,(74521/250000)⟩,
   ⟨areaIndex (4,6,8),true,(863/4000)⟩, ⟨areaIndex (3,4,6),true,(366513/1000000)⟩, ⟨areaIndex (2,3,4),false,(770041/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,4), 6,3,7, true⟩,[234, 9, 281, 46, 80, 30, 252],⟨areaIndex (3,6,7),true,(47807/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,7,8, false⟩,[235, 10, 282, 47, 38, 56],⟨areaIndex (6,7,8),true,(111099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,1, false⟩,[235, 36, 282, 91, 93, 298],⟨areaIndex (0,1,7),true,(72591/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[236, 37, 283, 92, 47, 295],⟨areaIndex (0,2,7),true,(46447/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[237, 38, 284, 93, 300, 24],⟨areaIndex (1,7,9),true,(25529/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,0,2, false⟩,[236, 12, 286, 112, 37, 36],⟨areaIndex (0,2,6),true,(4034/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,0,9, false⟩,[237, 13, 287, 113, 288, 31],⟨areaIndex (0,6,9),true,(50109/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,3, false⟩,[238, 14, 288, 114, 308, 29, 9],⟨areaIndex (1,3,6),true,(16137/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[239, 15, 289, 115, 5, 27, 9],⟨areaIndex (1,6,7),true,(102447/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,9, false⟩,[240, 16, 290, 116, 305, 27, 9],⟨areaIndex (1,6,9),true,(364427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[240, 61, 284, 68, 13, 41, 298],⟨areaIndex (0,7,8),true,(44817/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,4, true⟩,[238, 21, 283, 3, 102, 302],⟨areaIndex (0,4,6),true,(65481/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(65481/500000)⟩, ⟨areaIndex (0,7,8),true,(44817/250000)⟩, ⟨areaIndex (1,6,9),true,(364427/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(102447/500000)⟩, ⟨areaIndex (1,3,6),true,(16137/50000)⟩, ⟨areaIndex (0,6,9),true,(50109/200000)⟩,
   ⟨areaIndex (0,2,6),true,(4034/15625)⟩, ⟨areaIndex (1,7,9),true,(25529/200000)⟩, ⟨areaIndex (0,2,7),true,(46447/200000)⟩,
   ⟨areaIndex (0,1,7),true,(72591/500000)⟩, ⟨areaIndex (6,7,8),true,(111099/1000000)⟩, ⟨areaIndex (3,6,7),true,(47807/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[237, 18, 7, 286, 311, 96, 5],⟨areaIndex (0,6,7),true,(34801/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[235, 21, 3, 285, 313, 25, 295],⟨areaIndex (0,5,6),true,(178253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[25, 44, 278, 65, 276, 57, 19],⟨areaIndex (5,6,7),true,(62171/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[26, 138, 31, 282, 277, 58, 20],⟨areaIndex (5,6,8),true,(209989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[146, 29, 68, 67, 40, 39],⟨areaIndex (1,2,7),true,(108373/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[65, 72, 276, 281, 283, 46, 21],⟨areaIndex (3,7,9),true,(72099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[88, 54, 277, 70, 259, 30, 252],⟨areaIndex (0,4,7),false,(497989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[89, 55, 278, 71, 167, 143],⟨areaIndex (2,7,9),true,(10209/100000)⟩⟩,
   .regular ⟨.polynomial 138,[16, 100, 71],⟨areaIndex (0,2,3),true,(620119/1000000)⟩⟩, .regular ⟨.polynomial 83,[15, 7, 283],⟨areaIndex (0,2,5),true,(529429/1000000)⟩⟩,
   .regular ⟨.polynomial 139,[18, 11, 281],⟨areaIndex (0,2,8),true,(504503/1000000)⟩⟩, .regular ⟨.polynomial 85,[103, 303, 5],⟨areaIndex (0,3,9),true,(425459/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(425459/1000000)⟩, ⟨areaIndex (0,2,8),true,(504503/1000000)⟩, ⟨areaIndex (0,2,5),true,(529429/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(620119/1000000)⟩, ⟨areaIndex (2,7,9),true,(10209/100000)⟩, ⟨areaIndex (0,4,7),false,(497989/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(72099/500000)⟩, ⟨areaIndex (1,2,7),true,(108373/500000)⟩, ⟨areaIndex (5,6,8),true,(209989/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(62171/500000)⟩, ⟨areaIndex (0,5,6),true,(178253/1000000)⟩, ⟨areaIndex (0,6,7),true,(34801/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 140,[12, 305, 33],⟨areaIndex (0,4,8),true,(13741/31250)⟩⟩, .regular ⟨.polynomial 86,[11, 12, 10],⟨areaIndex (0,5,7),true,(441799/1000000)⟩⟩,
   .regular ⟨.polynomial 141,[12, 307, 10],⟨areaIndex (0,5,8),true,(240621/500000)⟩⟩, .regular ⟨.polynomial 141,[258, 13, 308],⟨areaIndex (5,6,8),false,(243609/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[17, 308, 63],⟨areaIndex (0,8,9),true,(371279/1000000)⟩⟩, .regular ⟨.polynomial 1,[12, 303, 80],⟨areaIndex (1,2,3),true,(509369/1000000)⟩⟩,
   .regular ⟨.polynomial 142,[22, 302, 40],⟨areaIndex (1,3,4),true,(782253/1000000)⟩⟩, .regular ⟨.polynomial 143,[305, 26, 13],⟨areaIndex (1,3,9),true,(364843/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[304, 22, 40],⟨areaIndex (1,4,9),true,(755511/1000000)⟩⟩, .regular ⟨.polynomial 91,[87, 24, 18],⟨areaIndex (1,5,7),true,(504029/1000000)⟩⟩,
   .regular ⟨.polynomial 144,[88, 73, 18],⟨areaIndex (1,5,8),true,(281501/500000)⟩⟩, .regular ⟨.polynomial 3,[86, 91, 34],⟨areaIndex (2,3,6),true,(126929/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(126929/250000)⟩, ⟨areaIndex (1,5,8),true,(281501/500000)⟩, ⟨areaIndex (1,5,7),true,(504029/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(755511/1000000)⟩, ⟨areaIndex (1,3,9),true,(364843/1000000)⟩, ⟨areaIndex (1,3,4),true,(782253/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(509369/1000000)⟩, ⟨areaIndex (0,8,9),true,(371279/1000000)⟩, ⟨areaIndex (5,6,8),false,(243609/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(240621/500000)⟩, ⟨areaIndex (0,5,7),true,(441799/1000000)⟩, ⟨areaIndex (0,4,8),true,(13741/31250)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 145,[88, 16, 281],⟨areaIndex (2,5,9),true,(363389/1000000)⟩⟩, .regular ⟨.polynomial 146,[93, 296, 35],⟨areaIndex (2,6,8),true,(80241/250000)⟩⟩,
   .regular ⟨.polynomial 5,[339, 50, 338, 329, 275],⟨areaIndex (0,1,4),true,(144113/1000000)⟩⟩, .regular ⟨.polynomial 147,[0, 15, 335, 330, 272],⟨areaIndex (0,1,3),true,(18127/62500)⟩⟩,
   .regular ⟨.polynomial 148,[1, 11, 336, 15, 273],⟨areaIndex (0,1,8),true,(203291/1000000)⟩⟩, .regular ⟨.polynomial 149,[341, 321, 337, 15, 127],⟨areaIndex (0,1,7),true,(9329/62500)⟩⟩,
   .regular ⟨.polynomial 92,[21, 54, 20, 333, 279],⟨areaIndex (0,2,4),true,(308461/500000)⟩⟩, .regular ⟨.polynomial 92,[284, 280, 22, 55, 334],⟨areaIndex (0,2,5),false,(38699/62500)⟩⟩,
   .regular ⟨.polynomial 93,[335, 18, 124, 56, 281],⟨areaIndex (0,4,7),true,(449309/1000000)⟩⟩, .regular ⟨.polynomial 94,[336, 327, 21, 57, 278],⟨areaIndex (0,3,5),true,(725657/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[0, 327, 334, 32, 277],⟨areaIndex (0,3,6),true,(81637/500000)⟩⟩, .regular ⟨.polynomial 150,[0, 329, 23, 33, 284],⟨areaIndex (0,6,9),true,(127039/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(127039/500000)⟩, ⟨areaIndex (0,3,6),true,(81637/500000)⟩, ⟨areaIndex (0,3,5),true,(725657/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(449309/1000000)⟩, ⟨areaIndex (0,2,5),false,(38699/62500)⟩, ⟨areaIndex (0,2,4),true,(308461/500000)⟩,
   ⟨areaIndex (0,1,7),true,(9329/62500)⟩, ⟨areaIndex (0,1,8),true,(203291/1000000)⟩, ⟨areaIndex (0,1,3),true,(18127/62500)⟩,
   ⟨areaIndex (0,1,4),true,(144113/1000000)⟩, ⟨areaIndex (2,6,8),true,(80241/250000)⟩, ⟨areaIndex (2,5,9),true,(363389/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 151,[281, 279, 60, 19, 330],⟨areaIndex (0,4,8),false,(238793/500000)⟩⟩, .regular ⟨.polynomial 97,[6, 315, 341, 318, 82],⟨areaIndex (2,4,9),true,(5059/15625)⟩⟩,
   .regular ⟨.polynomial 152,[102, 174, 13, 309, 120],⟨areaIndex (2,7,9),true,(51753/500000)⟩⟩, .regular ⟨.polynomial 98,[11, 320, 342, 21, 278],⟨areaIndex (0,2,3),true,(124499/200000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 82, 343, 326, 279],⟨areaIndex (0,3,7),true,(197141/1000000)⟩⟩, .regular ⟨.polynomial 100,[7, 82, 29, 184, 291],⟨areaIndex (3,5,9),true,(81729/200000)⟩⟩,
   .regular ⟨.polynomial 153,[7, 83, 30, 64, 292],⟨areaIndex (3,6,9),true,(36907/125000)⟩⟩, .regular ⟨.polynomial 102,[16, 186, 67, 24, 293],⟨areaIndex (1,4,5),true,(93387/500000)⟩⟩,
   .regular ⟨.polynomial 103,[17, 66, 347, 328, 283],⟨areaIndex (0,4,6),true,(26337/200000)⟩⟩, .regular ⟨.polynomial 20,[14, 188, 69, 326, 295],⟨areaIndex (2,4,5),true,(123417/500000)⟩⟩,
   .regular ⟨.polynomial 154,[70, 68, 1, 189, 296],⟨areaIndex (4,5,6),true,(49077/500000)⟩⟩, .regular ⟨.polynomial 104,[71, 89, 14, 190, 297],⟨areaIndex (4,5,7),true,(15433/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(15433/100000)⟩, ⟨areaIndex (4,5,6),true,(49077/500000)⟩, ⟨areaIndex (2,4,5),true,(123417/500000)⟩,
   ⟨areaIndex (0,4,6),true,(26337/200000)⟩, ⟨areaIndex (1,4,5),true,(93387/500000)⟩, ⟨areaIndex (3,6,9),true,(36907/125000)⟩,
   ⟨areaIndex (3,5,9),true,(81729/200000)⟩, ⟨areaIndex (0,3,7),true,(197141/1000000)⟩, ⟨areaIndex (0,2,3),true,(124499/200000)⟩,
   ⟨areaIndex (2,7,9),true,(51753/500000)⟩, ⟨areaIndex (2,4,9),true,(5059/15625)⟩, ⟨areaIndex (0,4,8),false,(238793/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 105,[291, 190, 38, 314, 14],⟨areaIndex (2,5,8),false,(278963/500000)⟩⟩, .regular ⟨.polynomial 155,[73, 315, 34, 192, 298],⟨areaIndex (4,5,8),true,(94793/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[74, 8, 344, 193, 299],⟨areaIndex (4,5,9),true,(95661/500000)⟩⟩, .regular ⟨.polynomial 156,[294, 80, 37, 317, 17],⟨areaIndex (5,7,8),false,(19257/62500)⟩⟩,
   .regular ⟨.polynomial 157,[118, 78, 29, 326, 36],⟨areaIndex (1,2,5),true,(280299/500000)⟩⟩, .regular ⟨.polynomial 158,[51, 27, 346, 327, 37],⟨areaIndex (0,2,6),true,(135179/500000)⟩⟩,
   .regular ⟨.polynomial 159,[32, 325, 67, 118, 2],⟨areaIndex (1,2,7),true,(232083/1000000)⟩⟩, .regular ⟨.polynomial 160,[359, 4, 349, 17, 300],⟨areaIndex (2,5,9),true,(371509/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[44, 5, 350, 97, 301],⟨areaIndex (3,5,9),true,(51863/125000)⟩⟩, .regular ⟨.polynomial 25,[13, 22, 10, 29, 341, 23, 307],⟨areaIndex (1,5,6),true,(88871/500000)⟩⟩,
   .regular ⟨.polynomial 111,[0, 17, 55, 30, 36, 23, 307],⟨areaIndex (1,6,7),true,(51513/250000)⟩⟩, .regular ⟨.polynomial 26,[13, 24, 12, 19, 333, 362, 308],⟨areaIndex (2,4,6),true,(27863/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(27863/125000)⟩, ⟨areaIndex (1,6,7),true,(51513/250000)⟩, ⟨areaIndex (1,5,6),true,(88871/500000)⟩,
   ⟨areaIndex (3,5,9),true,(51863/125000)⟩, ⟨areaIndex (2,5,9),true,(371509/1000000)⟩, ⟨areaIndex (1,2,7),true,(232083/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(135179/500000)⟩, ⟨areaIndex (1,2,5),true,(280299/500000)⟩, ⟨areaIndex (5,7,8),false,(19257/62500)⟩,
   ⟨areaIndex (4,5,9),true,(95661/500000)⟩, ⟨areaIndex (4,5,8),true,(94793/1000000)⟩, ⟨areaIndex (2,5,8),false,(278963/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 161,[336, 360, 331, 363, 88, 19, 105],⟨areaIndex (4,7,8),true,(183307/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 20, 58, 364, 13, 26, 310],⟨areaIndex (4,6,7),true,(175753/1000000)⟩⟩,
   .regular ⟨.polynomial 162,[14, 362, 1, 28, 12, 21, 312],⟨areaIndex (5,7,8),true,(233419/1000000)⟩⟩, .regular ⟨.polynomial 163,[337, 50, 37, 87, 89, 18, 316],⟨areaIndex (5,6,8),true,(216779/1000000)⟩⟩,
   .regular ⟨.polynomial 163,[338, 51, 38, 88, 90, 19, 48],⟨areaIndex (0,2,4),true,(623433/1000000)⟩⟩, .regular ⟨.polynomial 164,[43, 358, 2, 376, 78, 63, 298],⟨areaIndex (0,6,7),true,(142353/1000000)⟩⟩,
   .regular ⟨.polynomial 165,[13, 359, 340, 37, 8, 55, 309],⟨areaIndex (1,2,6),true,(312147/1000000)⟩⟩, .regular ⟨.polynomial 114,[209, 312, 210, 371, 21, 55, 361],⟨areaIndex (2,3,4),false,(377213/500000)⟩⟩,
   .regular ⟨.polynomial 37,[22, 360, 20, 372, 344, 362, 313],⟨areaIndex (2,5,7),true,(174763/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 361, 7, 373, 345, 33, 314],⟨areaIndex (2,6,7),true,(62683/500000)⟩⟩,
   .regular ⟨.polynomial 166,[94, 50, 19, 42, 364, 51, 315],⟨areaIndex (1,3,5),true,(869227/1000000)⟩⟩, .regular ⟨.polynomial 115,[95, 73, 20, 382, 365, 355, 316],⟨areaIndex (1,5,6),true,(90807/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,6),true,(90807/500000)⟩, ⟨areaIndex (1,3,5),true,(869227/1000000)⟩, ⟨areaIndex (2,6,7),true,(62683/500000)⟩,
   ⟨areaIndex (2,5,7),true,(174763/1000000)⟩, ⟨areaIndex (2,3,4),false,(377213/500000)⟩, ⟨areaIndex (1,2,6),true,(312147/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(142353/1000000)⟩, ⟨areaIndex (0,2,4),true,(623433/1000000)⟩, ⟨areaIndex (5,6,8),true,(216779/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(233419/1000000)⟩, ⟨areaIndex (4,6,7),true,(175753/1000000)⟩, ⟨areaIndex (4,7,8),true,(183307/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 167,[42, 350, 364, 54, 380, 135, 117],⟨areaIndex (1,7,9),true,(135539/1000000)⟩⟩, .regular ⟨.polynomial 168,[376, 347, 216, 19, 97, 49, 322],⟨areaIndex (2,4,6),true,(230571/1000000)⟩⟩,
   .regular ⟨.polynomial 169,[46, 5, 40, 19, 386, 137, 312],⟨areaIndex (0,2,7),true,(24387/100000)⟩⟩, .regular ⟨.polynomial 116,[218, 0, 99, 138, 41, 351, 325],⟨areaIndex (2,5,7),true,(176879/1000000)⟩⟩,
   .regular ⟨.polynomial 117,[42, 347, 342, 1, 376, 0, 319],⟨areaIndex (2,3,7),true,(51769/250000)⟩⟩, .regular ⟨.polynomial 170,[29, 213, 334, 105, 26, 348, 28],⟨areaIndex (4,7,9),true,(132819/1000000)⟩⟩,
   .regular ⟨.polynomial 120,[41, 220, 13, 344, 67, 221, 44],⟨areaIndex (2,4,8),false,(418523/1000000)⟩⟩, .regular ⟨.polynomial 171,[52, 36, 58, 44, 387, 101, 324],⟨areaIndex (1,3,6),true,(331069/1000000)⟩⟩,
   .regular ⟨.polynomial 172,[104, 74, 29, 39, 374, 122, 325],⟨areaIndex (3,5,7),true,(216539/500000)⟩⟩, .regular ⟨.polynomial 173,[79, 345, 17, 40, 374, 0, 324],⟨areaIndex (3,6,7),true,(19343/100000)⟩⟩,
   .regular ⟨.polynomial 54,[54, 35, 48, 366, 394, 104, 320],⟨areaIndex (0,4,6),true,(26687/200000)⟩⟩, .regular ⟨.polynomial 58,[43, 36, 364, 81, 386, 357, 336],⟨areaIndex (3,5,6),true,(44489/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(44489/125000)⟩, ⟨areaIndex (0,4,6),true,(26687/200000)⟩, ⟨areaIndex (3,6,7),true,(19343/100000)⟩,
   ⟨areaIndex (3,5,7),true,(216539/500000)⟩, ⟨areaIndex (1,3,6),true,(331069/1000000)⟩, ⟨areaIndex (2,4,8),false,(418523/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(132819/1000000)⟩, ⟨areaIndex (2,3,7),true,(51769/250000)⟩, ⟨areaIndex (2,5,7),true,(176879/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(24387/100000)⟩, ⟨areaIndex (2,4,6),true,(230571/1000000)⟩, ⟨areaIndex (1,7,9),true,(135539/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 122,[112, 82, 71, 358, 73, 37, 337],⟨areaIndex (5,6,8),true,(110007/500000)⟩⟩, .regular ⟨.polynomial 174,[388, 82, 228, 19, 109, 3, 334],⟨areaIndex (4,6,7),true,(35393/200000)⟩⟩,
   .regular ⟨.polynomial 60,[58, 25, 389, 99, 59, 350, 325],⟨areaIndex (0,7,8),true,(37733/200000)⟩⟩, .regular ⟨.polynomial 175,[365, 0, 75, 358, 391, 351, 132],⟨areaIndex (7,8,9),true,(6653/62500)⟩⟩,
   .regular ⟨.polynomial 176,[112, 0, 37, 1, 382, 27, 333],⟨areaIndex (5,7,8),true,(23859/100000)⟩⟩, .regular ⟨.polynomial 128,[32, 360, 33, 353, 367, 0, 231],⟨areaIndex (7,8,9),true,(1351/12500)⟩⟩,
   .regular ⟨.polynomial 129,[343, 393, 22],⟨areaIndex (0,2,3),false,(38051/50000)⟩⟩, .regular ⟨.polynomial 63,[37, 8, 17],⟨areaIndex (0,2,4),true,(158591/250000)⟩⟩,
   .regular ⟨.polynomial 130,[38, 90, 366],⟨areaIndex (0,2,5),true,(541611/1000000)⟩⟩, .regular ⟨.polynomial 65,[18, 6, 364],⟨areaIndex (0,2,8),true,(105107/200000)⟩⟩,
   .regular ⟨.polynomial 66,[397, 53, 87],⟨areaIndex (3,4,7),true,(6143/15625)⟩⟩, .regular ⟨.polynomial 67,[398, 83, 340],⟨areaIndex (3,4,9),true,(92223/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(92223/250000)⟩, ⟨areaIndex (3,4,7),true,(6143/15625)⟩, ⟨areaIndex (0,2,8),true,(105107/200000)⟩,
   ⟨areaIndex (0,2,5),true,(541611/1000000)⟩, ⟨areaIndex (0,2,4),true,(158591/250000)⟩, ⟨areaIndex (0,2,3),false,(38051/50000)⟩,
   ⟨areaIndex (7,8,9),true,(1351/12500)⟩, ⟨areaIndex (5,7,8),true,(23859/100000)⟩, ⟨areaIndex (7,8,9),true,(6653/62500)⟩,
   ⟨areaIndex (0,7,8),true,(37733/200000)⟩, ⟨areaIndex (4,6,7),true,(35393/200000)⟩, ⟨areaIndex (5,6,8),true,(110007/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 68,[55, 388, 90],⟨areaIndex (0,3,9),true,(434339/1000000)⟩⟩, .regular ⟨.polynomial 69,[14, 31, 11],⟨areaIndex (0,4,7),true,(452753/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[15, 391, 119],⟨areaIndex (0,4,8),true,(88437/200000)⟩⟩, .regular ⟨.polynomial 71,[97, 392, 14],⟨areaIndex (0,5,8),true,(491267/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[13, 392, 10],⟨areaIndex (0,8,9),true,(77949/200000)⟩⟩, .regular ⟨.polynomial 74,[34, 29, 375],⟨areaIndex (1,2,5),true,(586761/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[47, 115, 373],⟨areaIndex (1,2,8),true,(471447/1000000)⟩⟩, .regular ⟨.polynomial 177,[23, 387, 125],⟨areaIndex (1,3,4),true,(395291/500000)⟩⟩,
   .regular ⟨.polynomial 76,[32, 45, 101],⟨areaIndex (1,5,7),true,(64001/125000)⟩⟩, .regular ⟨.polynomial 178,[28, 35, 23],⟨areaIndex (2,3,6),true,(32867/62500)⟩⟩,
   .regular ⟨.polynomial 77,[382, 377, 45],⟨areaIndex (2,4,8),true,(369307/1000000)⟩⟩, .regular ⟨.polynomial 136,[31, 378, 18],⟨areaIndex (2,5,8),true,(508469/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(508469/1000000)⟩, ⟨areaIndex (2,4,8),true,(369307/1000000)⟩, ⟨areaIndex (2,3,6),true,(32867/62500)⟩,
   ⟨areaIndex (1,5,7),true,(64001/125000)⟩, ⟨areaIndex (1,3,4),true,(395291/500000)⟩, ⟨areaIndex (1,2,8),true,(471447/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(586761/1000000)⟩, ⟨areaIndex (0,8,9),true,(77949/200000)⟩, ⟨areaIndex (0,5,8),true,(491267/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(88437/200000)⟩, ⟨areaIndex (0,4,7),true,(452753/1000000)⟩, ⟨areaIndex (0,3,9),true,(434339/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 136,[32, 59, 379],⟨areaIndex (5,7,8),false,(288047/1000000)⟩⟩, .regular ⟨.polynomial 179,[33, 70, 366],⟨areaIndex (2,5,9),true,(74677/200000)⟩⟩,
   .support 80 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [76, 360] ⟨areaIndex (0,4,5),true,(150133/1000000)⟩, .regular ⟨.polynomial 137,[65],⟨areaIndex (2,3,4),false,(376583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[80, 386, 110, 58, 415, 393, 255],⟨areaIndex (3,4,6),true,(46293/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[81, 387, 111, 59, 14, 6, 63],⟨areaIndex (4,6,8),true,(112999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,5,8, true⟩,[82, 388, 112, 60, 14, 6],⟨areaIndex (5,6,8),true,(220167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,4,5, false⟩,[365, 2, 32, 80, 4, 258],⟨areaIndex (4,5,6),true,(10029/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[366, 251, 17, 416, 19, 20],⟨areaIndex (3,8,9),true,(55077/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[366, 383, 17, 417, 89, 46],⟨areaIndex (1,3,8),true,(144817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[367, 384, 18, 418, 88, 404, 13],⟨areaIndex (1,7,8),true,(38093/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[368, 385, 19, 419, 423, 397, 9],⟨areaIndex (2,8,9),true,(1897/12500)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(1897/12500)⟩, ⟨areaIndex (1,7,8),true,(38093/250000)⟩, ⟨areaIndex (1,3,8),true,(144817/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(55077/500000)⟩, ⟨areaIndex (4,5,6),true,(10029/100000)⟩, ⟨areaIndex (5,6,8),true,(220167/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(112999/500000)⟩, ⟨areaIndex (3,4,6),true,(46293/125000)⟩, ⟨areaIndex (2,3,4),false,(376583/500000)⟩,
   ⟨areaIndex (0,4,5),true,(150133/1000000)⟩, ⟨areaIndex (2,5,9),true,(74677/200000)⟩, ⟨areaIndex (5,7,8),false,(288047/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,4), 6,1,3, false⟩,[83, 6, 413, 37, 92, 16, 2],⟨areaIndex (1,3,6),true,(339283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,7,8, false⟩,[84, 7, 414, 38, 34, 60],⟨areaIndex (6,7,8),true,(124973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,1, false⟩,[367, 44, 414, 24, 95, 430],⟨areaIndex (0,1,7),true,(76887/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,0,2, false⟩,[366, 8, 416, 121, 30, 29],⟨areaIndex (0,2,6),true,(279779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[367, 9, 417, 122, 1, 19, 5],⟨areaIndex (1,6,7),true,(54483/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[364, 12, 409, 4, 437, 91, 14],⟨areaIndex (0,5,6),true,(5649/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[14, 31, 402, 49, 20, 52],⟨areaIndex (2,6,7),true,(128327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[15, 32, 403, 50, 401, 43, 11],⟨areaIndex (5,6,7),true,(31867/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[16, 263, 21, 407, 402, 44, 12],⟨areaIndex (5,6,8),true,(27969/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[50, 68, 400, 405, 37, 35],⟨areaIndex (0,2,7),true,(257741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[51, 69, 401, 406, 408, 34, 13],⟨areaIndex (3,7,9),true,(158117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[82, 42, 402, 55, 29, 28],⟨areaIndex (1,2,7),true,(247269/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(247269/1000000)⟩, ⟨areaIndex (3,7,9),true,(158117/1000000)⟩, ⟨areaIndex (0,2,7),true,(257741/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(27969/125000)⟩, ⟨areaIndex (5,6,7),true,(31867/250000)⟩, ⟨areaIndex (2,6,7),true,(128327/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(5649/31250)⟩, ⟨areaIndex (1,6,7),true,(54483/250000)⟩, ⟨areaIndex (0,2,6),true,(279779/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(76887/500000)⟩, ⟨areaIndex (6,7,8),true,(124973/1000000)⟩, ⟨areaIndex (1,3,6),true,(339283/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 138,[2, 91, 55],⟨areaIndex (0,2,3),true,(330979/500000)⟩⟩, .regular ⟨.polynomial 83,[9, 7, 407],⟨areaIndex (0,2,5),true,(553547/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[93, 426, 3],⟨areaIndex (0,3,9),true,(224129/500000)⟩⟩, .regular ⟨.polynomial 140,[52, 428, 21],⟨areaIndex (0,4,8),true,(452433/1000000)⟩⟩,
   .regular ⟨.polynomial 141,[10, 429, 7],⟨areaIndex (0,5,8),true,(6219/12500)⟩⟩, .regular ⟨.polynomial 141,[380, 11, 430],⟨areaIndex (5,6,8),false,(120547/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 19, 409],⟨areaIndex (1,2,8),true,(492641/1000000)⟩⟩, .regular ⟨.polynomial 143,[425, 66, 8],⟨areaIndex (1,3,9),true,(12083/31250)⟩⟩,
   .regular ⟨.polynomial 91,[68, 15, 12],⟨areaIndex (1,5,7),true,(263507/500000)⟩⟩, .regular ⟨.polynomial 146,[14, 412, 19],⟨areaIndex (2,6,8),true,(3463/10000)⟩⟩,
   .regular ⟨.polynomial 5,[114, 31, 454, 445, 391],⟨areaIndex (0,1,4),true,(72593/500000)⟩⟩, .regular ⟨.polynomial 147,[0, 8, 451, 446, 388],⟨areaIndex (0,1,3),true,(5901/20000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(5901/20000)⟩, ⟨areaIndex (0,1,4),true,(72593/500000)⟩, ⟨areaIndex (2,6,8),true,(3463/10000)⟩,
   ⟨areaIndex (1,5,7),true,(263507/500000)⟩, ⟨areaIndex (1,3,9),true,(12083/31250)⟩, ⟨areaIndex (1,2,8),true,(492641/1000000)⟩,
   ⟨areaIndex (5,6,8),false,(120547/500000)⟩, ⟨areaIndex (0,5,8),true,(6219/12500)⟩, ⟨areaIndex (0,4,8),true,(452433/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(224129/500000)⟩, ⟨areaIndex (0,2,5),true,(553547/1000000)⟩, ⟨areaIndex (0,2,3),true,(330979/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 92,[11, 33, 10, 447, 393],⟨areaIndex (0,2,4),true,(649521/1000000)⟩⟩, .regular ⟨.polynomial 92,[398, 394, 12, 34, 448],⟨areaIndex (0,2,5),false,(608333/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[449, 440, 11, 35, 391],⟨areaIndex (0,3,5),true,(731359/1000000)⟩⟩, .regular ⟨.polynomial 94,[396, 392, 12, 36, 441],⟨areaIndex (0,3,4),false,(70817/100000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 53, 451, 434, 387],⟨areaIndex (0,3,7),true,(12661/62500)⟩⟩, .regular ⟨.polynomial 16,[16, 292, 2, 430, 1],⟨areaIndex (2,3,5),true,(5169/6250)⟩⟩,
   .regular ⟨.polynomial 100,[3, 54, 15, 293, 2],⟨areaIndex (3,5,9),true,(455673/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 294, 40, 432, 3],⟨areaIndex (2,4,5),true,(63843/250000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 426, 26, 2, 6],⟨areaIndex (3,5,6),true,(71513/200000)⟩⟩, .regular ⟨.polynomial 180,[42, 0, 27, 296, 402],⟨areaIndex (4,5,6),true,(20153/200000)⟩⟩,
   .regular ⟨.polynomial 155,[43, 420, 17, 297, 403],⟨areaIndex (4,5,8),true,(781/8000)⟩⟩, .regular ⟨.polynomial 106,[44, 4, 449, 298, 404],⟨areaIndex (4,5,9),true,(201911/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(201911/1000000)⟩, ⟨areaIndex (4,5,8),true,(781/8000)⟩, ⟨areaIndex (4,5,6),true,(20153/200000)⟩,
   ⟨areaIndex (3,5,6),true,(71513/200000)⟩, ⟨areaIndex (2,4,5),true,(63843/250000)⟩, ⟨areaIndex (3,5,9),true,(455673/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(5169/6250)⟩, ⟨areaIndex (0,3,7),true,(12661/62500)⟩, ⟨areaIndex (0,3,4),false,(70817/100000)⟩,
   ⟨areaIndex (0,3,5),true,(731359/1000000)⟩, ⟨areaIndex (0,2,5),false,(608333/1000000)⟩, ⟨areaIndex (0,2,4),true,(649521/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 158,[30, 14, 449, 430, 18],⟨areaIndex (0,2,6),true,(295523/1000000)⟩⟩, .regular ⟨.polynomial 159,[16, 428, 38, 81, 48],⟨areaIndex (1,2,7),true,(263719/1000000)⟩⟩,
   .regular ⟨.polynomial 181,[50, 422, 429, 424, 49],⟨areaIndex (2,3,8),true,(12137/62500)⟩⟩, .regular ⟨.polynomial 161,[435, 459, 430, 462, 52, 10, 68],⟨areaIndex (4,7,8),true,(2431/12500)⟩⟩,
   .regular ⟨.polynomial 182,[8, 59, 5, 464, 53, 454, 405],⟨areaIndex (2,5,8),true,(63861/125000)⟩⟩, .regular ⟨.polynomial 166,[406, 399, 50, 21, 5, 17, 455],⟨areaIndex (1,3,4),false,(884499/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 438, 465, 4, 19, 85, 0],⟨areaIndex (0,2,7),true,(271933/1000000)⟩⟩, .regular ⟨.polynomial 116,[306, 0, 52, 86, 16, 439, 15],⟨areaIndex (2,5,7),true,(185263/1000000)⟩⟩,
   .regular ⟨.polynomial 183,[20, 3, 17, 25, 476, 5, 402],⟨areaIndex (0,2,8),true,(542911/1000000)⟩⟩, .regular ⟨.polynomial 184,[54, 45, 9, 0, 459, 58, 410],⟨areaIndex (2,5,8),true,(517879/1000000)⟩⟩,
   .regular ⟨.polynomial 122,[59, 40, 30, 440, 1, 12, 419],⟨areaIndex (5,6,8),true,(29179/125000)⟩⟩, .regular ⟨.polynomial 122,[420, 29, 60, 41, 31, 441, 13],⟨areaIndex (0,2,8),false,(596177/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(596177/1000000)⟩, ⟨areaIndex (5,6,8),true,(29179/125000)⟩, ⟨areaIndex (2,5,8),true,(517879/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(542911/1000000)⟩, ⟨areaIndex (2,5,7),true,(185263/1000000)⟩, ⟨areaIndex (0,2,7),true,(271933/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(884499/1000000)⟩, ⟨areaIndex (2,5,8),true,(63861/125000)⟩, ⟨areaIndex (4,7,8),true,(2431/12500)⟩,
   ⟨areaIndex (2,3,8),true,(12137/62500)⟩, ⟨areaIndex (1,2,7),true,(263719/1000000)⟩, ⟨areaIndex (0,2,6),true,(295523/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 60,[24, 8, 471, 49, 25, 432, 6],⟨areaIndex (0,7,8),true,(99847/500000)⟩⟩, .regular ⟨.polynomial 175,[447, 0, 34, 440, 473, 433, 78],⟨areaIndex (7,8,9),true,(22753/200000)⟩⟩,
   .regular ⟨.polynomial 176,[59, 0, 14, 1, 464, 10, 415],⟨areaIndex (5,7,8),true,(128149/500000)⟩⟩, .regular ⟨.polynomial 185,[3, 414, 5],⟨areaIndex (0,2,5),false,(14829/25000)⟩⟩,
   .regular ⟨.polynomial 71,[46, 465, 5],⟨areaIndex (0,5,8),true,(317/625)⟩⟩, .regular ⟨.polynomial 136,[9, 444, 2],⟨areaIndex (2,5,8),true,(534561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,5,8, true⟩,[2, 448, 48, 17, 1, 0],⟨areaIndex (5,6,8),true,(3788/15625)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(3788/15625)⟩, ⟨areaIndex (2,5,8),true,(534561/1000000)⟩, ⟨areaIndex (0,5,8),true,(317/625)⟩,
   ⟨areaIndex (0,2,5),false,(14829/25000)⟩, ⟨areaIndex (5,7,8),true,(128149/500000)⟩, ⟨areaIndex (7,8,9),true,(22753/200000)⟩,
   ⟨areaIndex (0,7,8),true,(99847/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  exact false_of_endpoints (l := 0) (u := 37)
    (index := areaIndex (5,6,8)) (low := (3788/15625))
    (high := (120547/500000)) hb34
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhlhStage0
