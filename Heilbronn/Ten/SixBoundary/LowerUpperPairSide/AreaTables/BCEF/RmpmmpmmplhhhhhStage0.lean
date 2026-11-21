module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHHHHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhhhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((953207/4000000),(697543/2000000)), ((108359/1000000),(268273/1000000)), ((673943/1000000),(26121/31250)), ((34567/50000),(907/1000)), ((108359/1000000),(268273/1000000)), ((52401/62500),(493037/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((67627/125000),(362239/500000)), ((167909/500000),(52243/100000)), ((69159/100000),(26121/31250)), ((39189/62500),(83487/100000)), ((449419/500000),(1)), ((680741/2000000),(556031/1000000))]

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
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (3,5,6) true,
   Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false,
   Bracket.fact (0,4,6) false, Bracket.fact (1,6,8) false, Bracket.fact (1,4,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(3963238213/6250000000)⟩, ⟨areaIndex (2,3,8),false,(3348616467/12500000000)⟩, ⟨areaIndex (2,3,4),false,(104880211/125000000)⟩,
   ⟨areaIndex (1,3,9),false,(1010460188019/2000000000000)⟩, ⟨areaIndex (1,3,4),false,(891641/1000000)⟩, ⟨areaIndex (1,2,8),false,(60737877831/100000000000)⟩,
   ⟨areaIndex (1,2,5),false,(358690826981/500000000000)⟩, ⟨areaIndex (1,2,4),false,(727513/1000000)⟩, ⟨areaIndex (1,2,3),false,(659854291/1000000000)⟩,
   ⟨areaIndex (0,8,9),false,(8415656371/16000000000)⟩, ⟨areaIndex (0,4,9),false,(120102109171/160000000000)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩,
   ⟨areaIndex (0,3,5),false,(2991089/4000000)⟩, ⟨areaIndex (0,3,4),false,(2850429913073/4000000000000)⟩, ⟨areaIndex (0,2,8),false,(2180763927/3125000000)⟩,
   ⟨areaIndex (0,2,5),false,(78130235769/125000000000)⟩, ⟨areaIndex (0,2,3),false,(50961192047/62500000000)⟩, ⟨areaIndex (0,1,7),false,(119706066219/400000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(19091953803/50000000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(423317/1000000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(199739870063/250000000000)⟩,
   ⟨areaIndex (1,3,4),true,(731727/1000000)⟩, ⟨areaIndex (1,2,9),true,(27615620147/200000000000)⟩, ⟨areaIndex (1,2,7),true,(6811564403/50000000000)⟩,
   ⟨areaIndex (1,2,4),true,(40567/100000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(67726647951/200000000000)⟩,
   ⟨areaIndex (0,5,7),true,(66226377203/250000000000)⟩, ⟨areaIndex (0,4,9),true,(1059493589279/2000000000000)⟩, ⟨areaIndex (0,4,8),true,(639952030849/2000000000000)⟩,
   ⟨areaIndex (0,4,7),true,(611474302771/2000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(1131932751791/4000000000000)⟩, ⟨areaIndex (0,2,8),true,(1707134986457/4000000000000)⟩, ⟨areaIndex (0,2,7),true,(44465873473/250000000000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(659984966527/2000000000000)⟩, ⟨areaIndex (0,2,4),true,(59585427493/125000000000)⟩,
   ⟨areaIndex (0,2,3),true,(2174494829279/4000000000000)⟩, ⟨areaIndex (0,1,9),true,(901018944191/4000000000000)⟩, ⟨areaIndex (0,1,8),true,(827714646281/4000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(557967291647/4000000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(108359/1000000)⟩, ⟨areaIndex (0,1,3),true,(1149570086927/4000000000000)⟩, ⟨areaIndex (0,1,2),true,(38668748369/400000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (3963238213/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (3348616467/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (104880211/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (1010460188019/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (891641/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (60737877831/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (358690826981/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (727513/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (659854291/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (8415656371/16000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (120102109171/160000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[0])] (2991089/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (2850429913073/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (2180763927/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (78130235769/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (119706066219/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (19091953803/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (423317/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (199739870063/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2, 9]), ((1),[1, 9])] (6811564403/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (67726647951/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (66226377203/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (1059493589279/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (639952030849/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (611474302771/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (1131932751791/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (1707134986457/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (44465873473/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (659984966527/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (59585427493/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (2174494829279/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (901018944191/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (827714646281/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (557967291647/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (108359/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (1149570086927/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (38668748369/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,2,8) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,3,4) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,2,4,6,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,6,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 9 1 2 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 9 1 3 4 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 9 2 4 5 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 3 0 5 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 2 4 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 2 5 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 4 5 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 6 0 3 4 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 6 0 3 4 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 7 0 3 4 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 7 1 3 4 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 8 0 1 3 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,3,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,5,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,4,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[(0,1,8),(0,1,7)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 8) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,8,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 7 1 3 4 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 9 2 3 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (0,3,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 1 3 0 2 7 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 7 8 0 2 3 9

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,7,8,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,2,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (2,3,6,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,3,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[62, 59, 28],⟨areaIndex (0,3,4),true,(63247/125000)⟩⟩, .regular ⟨.polynomial 0,[14, 63, 29],⟨areaIndex (0,4,8),false,(32913/62500)⟩⟩,
   .regular ⟨.polynomial 1,[64, 58, 28],⟨areaIndex (0,3,5),true,(524633/1000000)⟩⟩, .regular ⟨.polynomial 2,[60, 58, 22],⟨areaIndex (0,5,9),true,(90181/200000)⟩⟩,
   .regular ⟨.polynomial 3,[57, 45, 35],⟨areaIndex (1,2,8),true,(322231/1000000)⟩⟩, .regular ⟨.polynomial 4,[9, 53, 33],⟨areaIndex (1,4,8),false,(705641/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[60, 48, 1, 52, 0],⟨areaIndex (1,2,6),true,(95933/1000000)⟩⟩, .regular ⟨.polynomial 6,[58, 49, 55, 53, 1],⟨areaIndex (1,3,6),true,(54347/500000)⟩⟩,
   .regular ⟨.polynomial 7,[48, 39, 47, 45, 8],⟨areaIndex (2,3,7),true,(115421/1000000)⟩⟩, .regular ⟨.polynomial 8,[85, 35, 71, 59, 21],⟨areaIndex (1,3,8),true,(33777/250000)⟩⟩,
   .regular ⟨.polynomial 9,[79, 38, 72, 50, 23],⟨areaIndex (2,3,8),true,(80759/500000)⟩⟩, .regular ⟨.polynomial 10,[51, 36, 2, 39, 12],⟨areaIndex (3,4,7),true,(280997/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(280997/1000000)⟩, ⟨areaIndex (2,3,8),true,(80759/500000)⟩, ⟨areaIndex (1,3,8),true,(33777/250000)⟩,
   ⟨areaIndex (2,3,7),true,(115421/1000000)⟩, ⟨areaIndex (1,3,6),true,(54347/500000)⟩, ⟨areaIndex (1,2,6),true,(95933/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(705641/1000000)⟩, ⟨areaIndex (1,2,8),true,(322231/1000000)⟩, ⟨areaIndex (0,5,9),true,(90181/200000)⟩,
   ⟨areaIndex (0,3,5),true,(524633/1000000)⟩, ⟨areaIndex (0,4,8),false,(32913/62500)⟩, ⟨areaIndex (0,3,4),true,(63247/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[80, 41, 73, 52, 25],⟨areaIndex (2,4,5),true,(152781/1000000)⟩⟩, .regular ⟨.polynomial 12,[74, 33, 71, 34, 11],⟨areaIndex (4,5,9),true,(54989/500000)⟩⟩,
   .regular ⟨.polynomial 13,[88, 43, 75, 64, 26],⟨areaIndex (1,4,5),true,(27733/250000)⟩⟩, .regular ⟨.polynomial 14,[46, 85, 56, 78, 10, 70, 24],⟨areaIndex (1,2,7),true,(146837/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[67, 71, 4, 86, 65, 74, 27],⟨areaIndex (1,4,7),true,(318749/1000000)⟩⟩, .regular ⟨.polynomial 16,[4, 72, 39, 80, 54, 13, 27],⟨areaIndex (2,5,7),true,(109853/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[37, 94, 73, 68, 14, 67, 21],⟨areaIndex (0,5,7),true,(282969/1000000)⟩⟩, .regular ⟨.polynomial 18,[56, 9, 50, 70, 55, 68, 27],⟨areaIndex (4,7,8),true,(80747/500000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 10, 51, 70, 54, 69, 28],⟨areaIndex (5,7,8),true,(94457/500000)⟩⟩, .regular ⟨.polynomial 20,[42, 68, 41, 71, 7, 11, 25],⟨areaIndex (5,8,9),true,(64549/500000)⟩⟩,
   .regular ⟨.polynomial 21,[51, 95, 83, 14, 19, 68, 35],⟨areaIndex (1,5,6),true,(9479/100000)⟩⟩, .regular ⟨.polynomial 22,[22, 65, 51, 96, 85, 69, 21],⟨areaIndex (1,3,6),true,(30551/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(30551/250000)⟩, ⟨areaIndex (1,5,6),true,(9479/100000)⟩, ⟨areaIndex (5,8,9),true,(64549/500000)⟩,
   ⟨areaIndex (5,7,8),true,(94457/500000)⟩, ⟨areaIndex (4,7,8),true,(80747/500000)⟩, ⟨areaIndex (0,5,7),true,(282969/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(109853/1000000)⟩, ⟨areaIndex (1,4,7),true,(318749/1000000)⟩, ⟨areaIndex (1,2,7),true,(146837/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(27733/250000)⟩, ⟨areaIndex (4,5,9),true,(54989/500000)⟩, ⟨areaIndex (2,4,5),true,(152781/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[23, 55, 52, 89, 86, 61, 22],⟨areaIndex (2,3,7),true,(137191/1000000)⟩⟩, .regular ⟨.polynomial 24,[54, 9, 10, 0, 75, 62, 29],⟨areaIndex (2,5,7),true,(28929/250000)⟩⟩,
   .regular ⟨.polynomial 25,[102, 57, 75, 90, 98, 15, 31],⟨areaIndex (0,3,7),true,(146447/1000000)⟩⟩, .regular ⟨.polynomial 26,[0, 82, 51],⟨areaIndex (0,3,9),true,(332447/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 83, 47],⟨areaIndex (0,5,9),true,(468969/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 78, 4],⟨areaIndex (1,2,3),true,(94257/250000)⟩⟩,
   .regular ⟨.polynomial 29,[67, 61, 10],⟨areaIndex (2,4,8),true,(173747/500000)⟩⟩, .regular ⟨.polynomial 30,[5, 62, 10],⟨areaIndex (2,5,8),true,(39763/100000)⟩⟩,
   .regular ⟨.polynomial 31,[60, 57, 12],⟨areaIndex (3,4,7),true,(173747/500000)⟩⟩, .regular ⟨.polynomial 32,[59, 56, 11],⟨areaIndex (3,5,9),true,(157549/500000)⟩⟩,
   .support 33 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [105, 51] ⟨areaIndex (0,7,8),true,(73197/500000)⟩, .regular ⟨.polynomial 34,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,7,8),true,(73197/500000)⟩, ⟨areaIndex (3,5,9),true,(157549/500000)⟩,
   ⟨areaIndex (3,4,7),true,(173747/500000)⟩, ⟨areaIndex (2,5,8),true,(39763/100000)⟩, ⟨areaIndex (2,4,8),true,(173747/500000)⟩,
   ⟨areaIndex (1,2,3),true,(94257/250000)⟩, ⟨areaIndex (0,5,9),true,(468969/1000000)⟩, ⟨areaIndex (0,3,9),true,(332447/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(146447/1000000)⟩, ⟨areaIndex (2,5,7),true,(28929/250000)⟩, ⟨areaIndex (2,3,7),true,(137191/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[50, 67, 1, 101, 8, 74, 59],⟨areaIndex (3,7,9),true,(12491/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[50, 65, 96, 99, 109, 86, 20],⟨areaIndex (1,7,8),true,(128529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[50, 64, 94, 100, 54, 53],⟨areaIndex (0,2,8),false,(690299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[51, 65, 95, 101, 114, 43, 24],⟨areaIndex (1,4,8),false,(642583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[52, 66, 96, 102, 108, 42, 27],⟨areaIndex (2,4,8),false,(276027/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[53, 67, 97, 103, 108, 5],⟨areaIndex (2,5,8),false,(640353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[53, 5, 97, 15, 119, 12, 94],⟨areaIndex (1,2,7),true,(153387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[51, 18, 92, 0, 114, 107, 105],⟨areaIndex (0,7,8),true,(16373/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[50, 79, 21, 37, 95, 84, 73],⟨areaIndex (3,4,6),true,(51043/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,8, true⟩,[51, 80, 22, 38, 90, 14, 66],⟨areaIndex (4,6,8),true,(21181/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[51, 77, 8, 3, 31, 33, 67],⟨areaIndex (4,5,7),true,(27099/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[51, 2, 93, 23, 121, 44, 108],⟨areaIndex (0,5,6),true,(6901/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(6901/50000)⟩, ⟨areaIndex (4,5,7),true,(27099/250000)⟩, ⟨areaIndex (4,6,8),true,(21181/125000)⟩,
   ⟨areaIndex (3,4,6),true,(51043/200000)⟩, ⟨areaIndex (0,7,8),true,(16373/100000)⟩, ⟨areaIndex (1,2,7),true,(153387/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(640353/1000000)⟩, ⟨areaIndex (2,4,8),false,(276027/500000)⟩, ⟨areaIndex (1,4,8),false,(642583/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(690299/1000000)⟩, ⟨areaIndex (1,7,8),true,(128529/1000000)⟩, ⟨areaIndex (3,7,9),true,(12491/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 6,1,3, false⟩,[8, 2, 90, 94, 99, 38],⟨areaIndex (1,3,6),true,(25091/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[8, 29, 80, 86, 89, 38],⟨areaIndex (2,3,7),true,(72061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 29, 81, 24, 88, 16, 73],⟨areaIndex (3,7,9),true,(25051/200000)⟩⟩, .regular ⟨.polynomial 35,[7, 106, 69],⟨areaIndex (0,8,9),true,(34973/100000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 14, 83],⟨areaIndex (1,2,8),true,(93729/250000)⟩⟩, .regular ⟨.polynomial 36,[103, 99, 4, 38, 57],⟨areaIndex (1,5,6),true,(98941/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[130, 21, 53, 103, 58],⟨areaIndex (0,3,7),true,(82389/500000)⟩⟩, .regular ⟨.polynomial 14,[86, 125, 17, 118, 2, 110, 64],⟨areaIndex (1,2,7),true,(43817/250000)⟩⟩,
   .regular ⟨.polynomial 15,[107, 111, 23, 126, 105, 114, 67],⟨areaIndex (1,4,7),true,(10787/31250)⟩⟩, .regular ⟨.polynomial 16,[44, 112, 10, 120, 94, 28, 67],⟨areaIndex (2,5,7),true,(23579/200000)⟩⟩,
   .regular ⟨.polynomial 18,[95, 48, 89, 109, 27, 107, 66],⟨areaIndex (4,7,8),true,(171147/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 49, 90, 109, 27, 108, 67],⟨areaIndex (5,7,8),true,(192787/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(192787/1000000)⟩, ⟨areaIndex (4,7,8),true,(171147/1000000)⟩, ⟨areaIndex (2,5,7),true,(23579/200000)⟩,
   ⟨areaIndex (1,4,7),true,(10787/31250)⟩, ⟨areaIndex (1,2,7),true,(43817/250000)⟩, ⟨areaIndex (0,3,7),true,(82389/500000)⟩,
   ⟨areaIndex (1,5,6),true,(98941/1000000)⟩, ⟨areaIndex (1,2,8),true,(93729/250000)⟩, ⟨areaIndex (0,8,9),true,(34973/100000)⟩,
   ⟨areaIndex (3,7,9),true,(25051/200000)⟩, ⟨areaIndex (2,3,7),true,(72061/500000)⟩, ⟨areaIndex (1,3,6),true,(25091/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 24,[89, 4, 45, 10, 110, 97, 64],⟨areaIndex (2,5,7),true,(14943/125000)⟩⟩, .regular ⟨.polynomial 38,[112, 92, 89, 5, 51, 98, 21],⟨areaIndex (2,3,7),true,(150821/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[102, 81, 91, 92, 49, 11, 26],⟨areaIndex (4,7,9),true,(50897/500000)⟩⟩, .regular ⟨.polynomial 26,[8, 118, 12],⟨areaIndex (0,3,9),true,(383033/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 113, 2],⟨areaIndex (1,2,3),true,(419089/1000000)⟩⟩, .regular ⟨.polynomial 29,[102, 96, 6],⟨areaIndex (2,4,8),true,(357147/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 97, 6],⟨areaIndex (2,5,8),true,(405331/1000000)⟩⟩, .regular ⟨.polynomial 31,[95, 92, 8],⟨areaIndex (3,4,7),true,(357147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[83, 103, 20, 134, 67, 108, 97],⟨areaIndex (3,4,6),true,(287157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[30, 100, 25, 134, 5, 107, 92],⟨areaIndex (3,7,9),true,(66037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[83, 98, 129, 132, 142, 119, 13],⟨areaIndex (1,7,8),true,(131979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[81, 8, 126, 131, 141, 115],⟨areaIndex (1,7,9),true,(116529/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(116529/1000000)⟩, ⟨areaIndex (1,7,8),true,(131979/1000000)⟩, ⟨areaIndex (3,7,9),true,(66037/500000)⟩,
   ⟨areaIndex (3,4,6),true,(287157/1000000)⟩, ⟨areaIndex (3,4,7),true,(357147/1000000)⟩, ⟨areaIndex (2,5,8),true,(405331/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(357147/1000000)⟩, ⟨areaIndex (1,2,3),true,(419089/1000000)⟩, ⟨areaIndex (0,3,9),true,(383033/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(50897/500000)⟩, ⟨areaIndex (2,3,7),true,(150821/1000000)⟩, ⟨areaIndex (2,5,7),true,(14943/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[75, 2, 0, 121, 143, 134, 20],⟨areaIndex (0,7,8),true,(170039/1000000)⟩⟩, .regular ⟨.polynomial 40,[18, 128, 3],⟨areaIndex (0,3,9),true,(97463/250000)⟩⟩,
   .regular ⟨.polynomial 3,[18, 3, 105],⟨areaIndex (1,2,8),true,(400247/1000000)⟩⟩, .regular ⟨.polynomial 37,[151, 7, 74, 124, 79],⟨areaIndex (0,3,7),true,(167889/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[107, 146, 5, 139, 1, 131, 85],⟨areaIndex (1,2,7),true,(181603/1000000)⟩⟩, .regular ⟨.polynomial 15,[128, 132, 9, 147, 126, 135, 88],⟨areaIndex (1,4,7),true,(349021/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[108, 154, 133, 13, 141, 127, 81],⟨areaIndex (0,2,7),true,(36427/200000)⟩⟩, .regular ⟨.polynomial 18,[116, 69, 110, 130, 13, 128, 87],⟨areaIndex (4,7,8),true,(43127/250000)⟩⟩,
   .regular ⟨.polynomial 19,[19, 70, 111, 130, 13, 129, 88],⟨areaIndex (5,7,8),true,(19421/100000)⟩⟩, .regular ⟨.polynomial 24,[110, 4, 66, 19, 131, 118, 85],⟨areaIndex (2,5,7),true,(60519/500000)⟩⟩,
   .regular ⟨.polynomial 38,[133, 113, 110, 5, 72, 119, 42],⟨areaIndex (2,3,7),true,(75869/500000)⟩⟩, .regular ⟨.polynomial 42,[121, 10, 9, 114, 146, 108, 99],⟨areaIndex (7,8,9),true,(12017/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(12017/125000)⟩, ⟨areaIndex (2,3,7),true,(75869/500000)⟩, ⟨areaIndex (2,5,7),true,(60519/500000)⟩,
   ⟨areaIndex (5,7,8),true,(19421/100000)⟩, ⟨areaIndex (4,7,8),true,(43127/250000)⟩, ⟨areaIndex (0,2,7),true,(36427/200000)⟩,
   ⟨areaIndex (1,4,7),true,(349021/1000000)⟩, ⟨areaIndex (1,2,7),true,(181603/1000000)⟩, ⟨areaIndex (0,3,7),true,(167889/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(400247/1000000)⟩, ⟨areaIndex (0,3,9),true,(97463/250000)⟩, ⟨areaIndex (0,7,8),true,(170039/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 39,[124, 103, 113, 114, 71, 14, 48],⟨areaIndex (4,7,9),true,(102943/1000000)⟩⟩, .regular ⟨.polynomial 26,[9, 140, 15],⟨areaIndex (0,3,9),true,(392963/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 141, 2],⟨areaIndex (0,8,9),true,(14367/40000)⟩⟩, .regular ⟨.polynomial 28,[10, 136, 4],⟨areaIndex (1,2,3),true,(426341/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[125, 119, 8],⟨areaIndex (2,4,8),true,(89627/250000)⟩⟩, .regular ⟨.polynomial 30,[7, 120, 8],⟨areaIndex (2,5,8),true,(51031/125000)⟩⟩,
   .regular ⟨.polynomial 31,[118, 115, 10],⟨areaIndex (3,4,7),true,(89627/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[52, 122, 18, 12, 5, 129, 114],⟨areaIndex (3,7,9),true,(33353/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[105, 120, 151, 154, 164, 141, 14],⟨areaIndex (1,7,8),true,(132479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[103, 8, 148, 153, 163, 137],⟨areaIndex (1,7,9),true,(58437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[97, 2, 0, 143, 165, 156, 7],⟨areaIndex (0,7,8),true,(2151/12500)⟩⟩, .regular ⟨.polynomial 40,[19, 150, 3],⟨areaIndex (0,3,9),true,(394301/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(394301/1000000)⟩, ⟨areaIndex (0,7,8),true,(2151/12500)⟩, ⟨areaIndex (1,7,9),true,(58437/500000)⟩,
   ⟨areaIndex (1,7,8),true,(132479/1000000)⟩, ⟨areaIndex (3,7,9),true,(33353/250000)⟩, ⟨areaIndex (3,4,7),true,(89627/250000)⟩,
   ⟨areaIndex (2,5,8),true,(51031/125000)⟩, ⟨areaIndex (2,4,8),true,(89627/250000)⟩, ⟨areaIndex (1,2,3),true,(426341/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(14367/40000)⟩, ⟨areaIndex (0,3,9),true,(392963/1000000)⟩, ⟨areaIndex (4,7,9),true,(102943/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 3,[19, 3, 127],⟨areaIndex (1,2,8),true,(203541/500000)⟩⟩, .regular ⟨.polynomial 37,[173, 6, 96, 146, 101],⟨areaIndex (0,3,7),true,(21041/125000)⟩⟩,
   .regular ⟨.polynomial 14,[129, 168, 5, 161, 1, 153, 107],⟨areaIndex (1,2,7),true,(4577/25000)⟩⟩, .regular ⟨.polynomial 15,[150, 154, 8, 169, 148, 157, 110],⟨areaIndex (1,4,7),true,(174781/500000)⟩⟩,
   .regular ⟨.polynomial 41,[130, 176, 155, 12, 163, 149, 103],⟨areaIndex (0,2,7),true,(18347/100000)⟩⟩, .regular ⟨.polynomial 18,[138, 91, 132, 152, 12, 150, 109],⟨areaIndex (4,7,8),true,(1727/10000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 92, 133, 152, 12, 151, 110],⟨areaIndex (5,7,8),true,(194927/1000000)⟩⟩, .regular ⟨.polynomial 24,[132, 4, 88, 20, 153, 140, 107],⟨areaIndex (2,5,7),true,(60653/500000)⟩⟩,
   .regular ⟨.polynomial 38,[155, 135, 132, 5, 94, 141, 64],⟨areaIndex (2,3,7),true,(9497/62500)⟩⟩, .regular ⟨.polynomial 42,[143, 10, 9, 136, 168, 130, 121],⟨areaIndex (7,8,9),true,(24219/250000)⟩⟩,
   .regular ⟨.polynomial 39,[146, 125, 135, 136, 93, 14, 70],⟨areaIndex (4,7,9),true,(1612/15625)⟩⟩, .regular ⟨.polynomial 26,[9, 162, 15],⟨areaIndex (0,3,9),true,(19737/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(19737/50000)⟩, ⟨areaIndex (4,7,9),true,(1612/15625)⟩, ⟨areaIndex (7,8,9),true,(24219/250000)⟩,
   ⟨areaIndex (2,3,7),true,(9497/62500)⟩, ⟨areaIndex (2,5,7),true,(60653/500000)⟩, ⟨areaIndex (5,7,8),true,(194927/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(1727/10000)⟩, ⟨areaIndex (0,2,7),true,(18347/100000)⟩, ⟨areaIndex (1,4,7),true,(174781/500000)⟩,
   ⟨areaIndex (1,2,7),true,(4577/25000)⟩, ⟨areaIndex (0,3,7),true,(21041/125000)⟩, ⟨areaIndex (1,2,8),true,(203541/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 43,[13, 163, 2],⟨areaIndex (0,8,9),true,(90489/250000)⟩⟩, .regular ⟨.polynomial 28,[10, 158, 4],⟨areaIndex (1,2,3),true,(6688/15625)⟩⟩,
   .regular ⟨.polynomial 29,[147, 141, 8],⟨areaIndex (2,4,8),true,(3587/10000)⟩⟩, .regular ⟨.polynomial 30,[7, 142, 8],⟨areaIndex (2,5,8),true,(409233/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[140, 137, 10],⟨areaIndex (3,4,7),true,(3587/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[74, 144, 18, 12, 5, 151, 136],⟨areaIndex (3,7,9),true,(133651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[127, 142, 173, 176, 186, 163, 14],⟨areaIndex (1,7,8),true,(2651/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[125, 8, 170, 175, 185, 159],⟨areaIndex (1,7,9),true,(116941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[119, 2, 0, 165, 187, 178, 7],⟨areaIndex (0,7,8),true,(86323/500000)⟩⟩, .regular ⟨.polynomial 40,[19, 172, 3],⟨areaIndex (0,3,9),true,(394979/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[19, 3, 149],⟨areaIndex (1,2,8),true,(40863/100000)⟩⟩, .regular ⟨.polynomial 37,[195, 6, 118, 168, 123],⟨areaIndex (0,3,7),true,(16839/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(16839/100000)⟩, ⟨areaIndex (1,2,8),true,(40863/100000)⟩, ⟨areaIndex (0,3,9),true,(394979/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(86323/500000)⟩, ⟨areaIndex (1,7,9),true,(116941/1000000)⟩, ⟨areaIndex (1,7,8),true,(2651/20000)⟩,
   ⟨areaIndex (3,7,9),true,(133651/1000000)⟩, ⟨areaIndex (3,4,7),true,(3587/10000)⟩, ⟨areaIndex (2,5,8),true,(409233/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(3587/10000)⟩, ⟨areaIndex (1,2,3),true,(6688/15625)⟩, ⟨areaIndex (0,8,9),true,(90489/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 14,[151, 190, 5, 183, 1, 175, 129],⟨areaIndex (1,2,7),true,(5731/31250)⟩⟩, .regular ⟨.polynomial 15,[172, 176, 8, 191, 170, 179, 132],⟨areaIndex (1,4,7),true,(349639/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[152, 198, 177, 12, 185, 171, 125],⟨areaIndex (0,2,7),true,(183781/1000000)⟩⟩, .regular ⟨.polynomial 18,[160, 113, 154, 174, 12, 172, 131],⟨areaIndex (4,7,8),true,(172727/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 114, 155, 174, 12, 173, 132],⟨areaIndex (5,7,8),true,(2439/12500)⟩⟩, .regular ⟨.polynomial 24,[154, 4, 110, 20, 175, 162, 129],⟨areaIndex (2,5,7),true,(60683/500000)⟩⟩,
   .regular ⟨.polynomial 38,[177, 157, 154, 5, 116, 163, 86],⟨areaIndex (2,3,7),true,(151997/1000000)⟩⟩, .regular ⟨.polynomial 42,[165, 10, 9, 158, 190, 152, 143],⟨areaIndex (7,8,9),true,(48509/500000)⟩⟩,
   .regular ⟨.polynomial 39,[168, 147, 157, 158, 115, 14, 92],⟨areaIndex (4,7,9),true,(12901/125000)⟩⟩, .regular ⟨.polynomial 26,[9, 184, 15],⟨areaIndex (0,3,9),true,(395041/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 185, 2],⟨areaIndex (0,8,9),true,(45333/125000)⟩⟩, .regular ⟨.polynomial 28,[10, 180, 4],⟨areaIndex (1,2,3),true,(428389/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(428389/1000000)⟩, ⟨areaIndex (0,8,9),true,(45333/125000)⟩, ⟨areaIndex (0,3,9),true,(395041/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(12901/125000)⟩, ⟨areaIndex (7,8,9),true,(48509/500000)⟩, ⟨areaIndex (2,3,7),true,(151997/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(60683/500000)⟩, ⟨areaIndex (5,7,8),true,(2439/12500)⟩, ⟨areaIndex (4,7,8),true,(172727/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(183781/1000000)⟩, ⟨areaIndex (1,4,7),true,(349639/1000000)⟩, ⟨areaIndex (1,2,7),true,(5731/31250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 29,[169, 163, 8],⟨areaIndex (2,4,8),true,(358727/1000000)⟩⟩, .regular ⟨.polynomial 30,[7, 164, 8],⟨areaIndex (2,5,8),true,(204743/500000)⟩⟩,
   .regular ⟨.polynomial 31,[162, 159, 10],⟨areaIndex (3,4,7),true,(358727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[150, 170, 87, 201, 194, 2, 156],⟨areaIndex (4,6,8),true,(23181/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[97, 167, 19, 13, 6, 174, 159],⟨areaIndex (3,7,9),true,(33423/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[150, 165, 196, 199, 209, 186, 15],⟨areaIndex (1,7,8),true,(1657/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[148, 9, 193, 198, 208, 182],⟨areaIndex (1,7,9),true,(116953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[142, 2, 0, 188, 210, 201, 8],⟨areaIndex (0,7,8),true,(34557/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[100, 4, 182, 186, 189, 5, 165],⟨areaIndex (3,6,7),true,(65729/500000)⟩⟩, .regular ⟨.polynomial 40,[21, 196, 4],⟨areaIndex (0,3,9),true,(197541/500000)⟩⟩,
   .regular ⟨.polynomial 3,[21, 4, 173],⟨areaIndex (1,2,8),true,(51119/125000)⟩⟩, .regular ⟨.polynomial 37,[219, 8, 142, 192, 147],⟨areaIndex (0,3,7),true,(84199/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(84199/500000)⟩, ⟨areaIndex (1,2,8),true,(51119/125000)⟩, ⟨areaIndex (0,3,9),true,(197541/500000)⟩,
   ⟨areaIndex (3,6,7),true,(65729/500000)⟩, ⟨areaIndex (0,7,8),true,(34557/200000)⟩, ⟨areaIndex (1,7,9),true,(116953/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(1657/12500)⟩, ⟨areaIndex (3,7,9),true,(33423/250000)⟩, ⟨areaIndex (4,6,8),true,(23181/125000)⟩,
   ⟨areaIndex (3,4,7),true,(358727/1000000)⟩, ⟨areaIndex (2,5,8),true,(204743/500000)⟩, ⟨areaIndex (2,4,8),true,(358727/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 14,[175, 214, 6, 207, 1, 199, 153],⟨areaIndex (1,2,7),true,(36691/200000)⟩⟩, .regular ⟨.polynomial 15,[196, 200, 10, 215, 194, 203, 156],⟨areaIndex (1,4,7),true,(6993/20000)⟩⟩,
   .regular ⟨.polynomial 41,[176, 222, 201, 14, 209, 195, 149],⟨areaIndex (0,2,7),true,(183847/1000000)⟩⟩, .regular ⟨.polynomial 18,[184, 137, 178, 198, 14, 196, 155],⟨areaIndex (4,7,8),true,(17273/100000)⟩⟩,
   .regular ⟨.polynomial 19,[22, 138, 179, 198, 14, 197, 156],⟨areaIndex (5,7,8),true,(6099/31250)⟩⟩, .regular ⟨.polynomial 24,[178, 4, 134, 22, 199, 186, 153],⟨areaIndex (2,5,7),true,(60689/500000)⟩⟩,
   .regular ⟨.polynomial 38,[201, 181, 178, 5, 140, 187, 110],⟨areaIndex (2,3,7),true,(76003/500000)⟩⟩, .regular ⟨.polynomial 42,[189, 11, 9, 182, 214, 176, 167],⟨areaIndex (7,8,9),true,(19409/200000)⟩⟩,
   .regular ⟨.polynomial 39,[192, 171, 181, 182, 139, 15, 116],⟨areaIndex (4,7,9),true,(20643/200000)⟩⟩, .regular ⟨.polynomial 26,[9, 208, 16],⟨areaIndex (0,3,9),true,(39509/100000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 209, 2],⟨areaIndex (0,8,9),true,(36283/100000)⟩⟩, .regular ⟨.polynomial 28,[10, 204, 4],⟨areaIndex (1,2,3),true,(428461/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(428461/1000000)⟩, ⟨areaIndex (0,8,9),true,(36283/100000)⟩, ⟨areaIndex (0,3,9),true,(39509/100000)⟩,
   ⟨areaIndex (4,7,9),true,(20643/200000)⟩, ⟨areaIndex (7,8,9),true,(19409/200000)⟩, ⟨areaIndex (2,3,7),true,(76003/500000)⟩,
   ⟨areaIndex (2,5,7),true,(60689/500000)⟩, ⟨areaIndex (5,7,8),true,(6099/31250)⟩, ⟨areaIndex (4,7,8),true,(17273/100000)⟩,
   ⟨areaIndex (0,2,7),true,(183847/1000000)⟩, ⟨areaIndex (1,4,7),true,(6993/20000)⟩, ⟨areaIndex (1,2,7),true,(36691/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 44,[11, 18, 187],⟨areaIndex (1,2,8),true,(81803/200000)⟩⟩, .regular ⟨.polynomial 29,[194, 188, 9],⟨areaIndex (2,4,8),true,(35873/100000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 189, 9],⟨areaIndex (2,5,8),true,(204773/500000)⟩⟩, .regular ⟨.polynomial 31,[187, 184, 11],⟨areaIndex (3,4,7),true,(35873/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[175, 195, 112, 226, 219, 2, 181],⟨areaIndex (4,6,8),true,(185449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[122, 192, 21, 14, 7, 199, 184],⟨areaIndex (3,7,9),true,(66849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[175, 190, 221, 224, 234, 211, 16],⟨areaIndex (1,7,8),true,(66281/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[173, 10, 218, 223, 233, 207],⟨areaIndex (1,7,9),true,(29239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[169, 195, 1, 19, 149, 151, 185],⟨areaIndex (4,5,7),true,(108793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[168, 3, 1, 214, 236, 227, 10],⟨areaIndex (0,7,8),true,(172817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,1,2, false⟩,[126, 5, 208, 212, 220, 9],⟨areaIndex (1,2,6),true,(29477/250000)⟩⟩, .regular ⟨.polynomial 40,[23, 222, 5],⟨areaIndex (0,3,9),true,(49387/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(49387/125000)⟩, ⟨areaIndex (1,2,6),true,(29477/250000)⟩, ⟨areaIndex (0,7,8),true,(172817/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(108793/1000000)⟩, ⟨areaIndex (1,7,9),true,(29239/250000)⟩, ⟨areaIndex (1,7,8),true,(66281/500000)⟩,
   ⟨areaIndex (3,7,9),true,(66849/500000)⟩, ⟨areaIndex (4,6,8),true,(185449/1000000)⟩, ⟨areaIndex (3,4,7),true,(35873/100000)⟩,
   ⟨areaIndex (2,5,8),true,(204773/500000)⟩, ⟨areaIndex (2,4,8),true,(35873/100000)⟩, ⟨areaIndex (1,2,8),true,(81803/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 3,[23, 5, 199],⟨areaIndex (1,2,8),true,(409017/1000000)⟩⟩, .regular ⟨.polynomial 37,[245, 9, 168, 218, 173],⟨areaIndex (0,3,7),true,(168399/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[201, 240, 7, 233, 1, 225, 179],⟨areaIndex (1,2,7),true,(183467/1000000)⟩⟩, .regular ⟨.polynomial 15,[222, 226, 11, 241, 220, 229, 182],⟨areaIndex (1,4,7),true,(349651/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[202, 248, 227, 16, 235, 221, 175],⟨areaIndex (0,2,7),true,(9193/50000)⟩⟩, .regular ⟨.polynomial 18,[210, 163, 204, 224, 15, 222, 181],⟨areaIndex (4,7,8),true,(172731/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[24, 164, 205, 224, 15, 223, 182],⟨areaIndex (5,7,8),true,(195179/1000000)⟩⟩, .regular ⟨.polynomial 24,[204, 4, 160, 24, 225, 212, 179],⟨areaIndex (2,5,7),true,(6069/50000)⟩⟩,
   .regular ⟨.polynomial 38,[227, 207, 204, 5, 166, 213, 136],⟨areaIndex (2,3,7),true,(19001/125000)⟩⟩, .regular ⟨.polynomial 42,[215, 11, 9, 208, 240, 202, 193],⟨areaIndex (7,8,9),true,(1941/20000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 233, 16],⟨areaIndex (0,3,9),true,(395097/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 234, 1],⟨areaIndex (0,8,9),true,(362867/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(362867/1000000)⟩, ⟨areaIndex (0,3,9),true,(395097/1000000)⟩, ⟨areaIndex (7,8,9),true,(1941/20000)⟩,
   ⟨areaIndex (2,3,7),true,(19001/125000)⟩, ⟨areaIndex (2,5,7),true,(6069/50000)⟩, ⟨areaIndex (5,7,8),true,(195179/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(172731/1000000)⟩, ⟨areaIndex (0,2,7),true,(9193/50000)⟩, ⟨areaIndex (1,4,7),true,(349651/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(183467/1000000)⟩, ⟨areaIndex (0,3,7),true,(168399/1000000)⟩, ⟨areaIndex (1,2,8),true,(409017/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[9, 229, 3],⟨areaIndex (1,2,3),true,(17139/40000)⟩⟩, .regular ⟨.polynomial 44,[10, 18, 212],⟨areaIndex (1,2,8),true,(409029/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 215, 41],⟨areaIndex (2,3,6),true,(188233/500000)⟩⟩, .regular ⟨.polynomial 31,[211, 208, 9],⟨areaIndex (3,4,7),true,(358731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[145, 215, 18, 11, 5, 222, 207],⟨areaIndex (3,7,9),true,(133699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[191, 220, 131, 18, 13, 222, 20],⟨areaIndex (4,6,7),true,(128867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[189, 1, 22, 235, 257, 248, 6],⟨areaIndex (0,7,8),true,(21603/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,1,2, false⟩,[147, 26, 229, 233, 241, 5],⟨areaIndex (1,2,6),true,(11791/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[146, 13, 219, 12, 195, 173, 148],⟨areaIndex (1,4,7),false,(117929/200000)⟩⟩, .regular ⟨.polynomial 46,[238, 25, 4],⟨areaIndex (1,3,9),true,(68731/200000)⟩⟩,
   .regular ⟨.polynomial 37,[266, 6, 189, 239, 194],⟨areaIndex (0,3,7),true,(421/2500)⟩⟩, .regular ⟨.polynomial 41,[221, 267, 246, 10, 254, 240, 194],⟨areaIndex (0,2,7),true,(91931/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(91931/500000)⟩, ⟨areaIndex (0,3,7),true,(421/2500)⟩, ⟨areaIndex (1,3,9),true,(68731/200000)⟩,
   ⟨areaIndex (1,4,7),false,(117929/200000)⟩, ⟨areaIndex (1,2,6),true,(11791/100000)⟩, ⟨areaIndex (0,7,8),true,(21603/125000)⟩,
   ⟨areaIndex (4,6,7),true,(128867/1000000)⟩, ⟨areaIndex (3,7,9),true,(133699/1000000)⟩, ⟨areaIndex (3,4,7),true,(358731/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(188233/500000)⟩, ⟨areaIndex (1,2,8),true,(409029/1000000)⟩, ⟨areaIndex (1,2,3),true,(17139/40000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 26,[1, 247, 7],⟨areaIndex (0,3,9),true,(395099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[154, 224, 6, 1, 0, 231, 216],⟨areaIndex (3,7,9),true,(1337/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 6,3,9, true⟩,[5, 8, 237, 240, 4, 221, 0],⟨areaIndex (3,6,9),true,(101251/500000)⟩⟩, .regular ⟨.polynomial 40,[4, 250, 1],⟨areaIndex (0,3,9),true,(3951/10000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(3951/10000)⟩, ⟨areaIndex (3,6,9),true,(101251/500000)⟩, ⟨areaIndex (3,7,9),true,(1337/10000)⟩,
   ⟨areaIndex (0,3,9),true,(395099/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(3951/10000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(6901/50000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(727513/1000000)⟩, ⟨areaIndex (1,2,6),true,(11791/100000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(66281/500000)⟩,
   ⟨areaIndex (2,3,6),true,(188233/500000)⟩, ⟨areaIndex (2,3,8),true,(80759/500000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,6),true,(287157/1000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,9),true,(101251/500000)⟩]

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
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhhhStage0
