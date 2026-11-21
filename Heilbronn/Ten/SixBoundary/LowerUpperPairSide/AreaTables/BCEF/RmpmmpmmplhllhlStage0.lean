module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHLLHL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhllhlStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((41937/250000),(1031407/4000000)), ((59783/500000),(217427/1000000)), ((574987/1000000),(673943/1000000)), ((161821/200000),(907/1000)), ((59783/500000),(139213/500000)), ((161821/200000),(1754033/2000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((71357/125000),(629953/1000000)), ((35929/100000),(210079/500000)), ((692509/1000000),(808707/1000000)), ((378941/500000),(825663/1000000)), ((91687/100000),(1)), ((680741/2000000),(111749/250000))]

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
   Bracket.fact (1,8,9) false, Bracket.fact (0,2,6) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,5,6) false,
   Bracket.fact (1,7,9) false, Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (0,6,7) false, Bracket.fact (0,6,8) false, Bracket.fact (0,4,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false, Bracket.fact (1,4,6) false,
   Bracket.fact (0,3,6) true, Bracket.fact (0,6,9) false, Bracket.fact (3,6,7) true,
   Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(1073229391551/2000000000000)⟩, ⟨areaIndex (2,5,8),false,(679721787761/1000000000000)⟩, ⟨areaIndex (1,5,7),false,(995708863627/2000000000000)⟩,
   ⟨areaIndex (1,4,9),false,(440217/500000)⟩, ⟨areaIndex (1,3,5),false,(1767071444909/2000000000000)⟩, ⟨areaIndex (1,3,4),false,(440217/500000)⟩,
   ⟨areaIndex (1,2,5),false,(972395552441/2000000000000)⟩, ⟨areaIndex (1,2,4),false,(554377/1000000)⟩, ⟨areaIndex (1,2,3),false,(502819939/1000000000)⟩,
   ⟨areaIndex (0,7,9),false,(7693370507/50000000000)⟩, ⟨areaIndex (0,5,7),false,(893611638761/2000000000000)⟩, ⟨areaIndex (0,4,9),false,(162322443633/200000000000)⟩,
   ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩, ⟨areaIndex (0,3,5),false,(1418537/2000000)⟩, ⟨areaIndex (0,3,4),false,(377783754469/500000000000)⟩,
   ⟨areaIndex (0,2,8),false,(295599466223/500000000000)⟩, ⟨areaIndex (0,2,5),false,(956013081391/2000000000000)⟩, ⟨areaIndex (0,1,8),false,(331984011841/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(308428244299/2000000000000)⟩, ⟨areaIndex (5,8,9),true,(357317132869/2000000000000)⟩, ⟨areaIndex (5,7,8),true,(14817575969/62500000000)⟩,
   ⟨areaIndex (4,7,8),true,(1549917007/10000000000)⟩, ⟨areaIndex (4,5,9),true,(41043928187/250000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(96604228173/1000000000000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(114635314029/1000000000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(851887532433/2000000000000)⟩,
   ⟨areaIndex (2,5,8),true,(131447778039/250000000000)⟩, ⟨areaIndex (2,5,7),true,(303463961069/2000000000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(755098638097/2000000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(351150537107/2000000000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(55062831233/500000000000)⟩, ⟨areaIndex (2,3,5),true,(161821/200000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(68646903903/125000000000)⟩, ⟨areaIndex (1,4,8),true,(424717382663/1000000000000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(59783/500000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(161821/200000)⟩, ⟨areaIndex (1,3,4),true,(727246907/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(6085143799/50000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(30879299259/100000000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(101223520867/400000000000)⟩,
   ⟨areaIndex (0,2,8),true,(45548637799/100000000000)⟩, ⟨areaIndex (0,2,7),true,(822087574603/4000000000000)⟩, ⟨areaIndex (0,2,3),true,(536519937359/1000000000000)⟩,
   ⟨areaIndex (0,1,8),true,(23340870197/125000000000)⟩, ⟨areaIndex (0,1,7),true,(5933093153/50000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(122216245531/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (1073229391551/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (679721787761/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (995708863627/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (440217/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (1767071444909/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (440217/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (972395552441/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (554377/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (502819939/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,7,9) false false
      [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12])] (7693370507/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (893611638761/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (162322443633/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[0])] (1418537/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (377783754469/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (295599466223/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (956013081391/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (331984011841/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (308428244299/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (5,8,9) false true
      [((1),[10, 13]), ((-1),[5, 10]), ((-1),[11, 12]), ((1),[5, 12])] (357317132869/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (5,7,8) true true
      [((-1),[8, 11]), ((1),[5, 8]), ((1),[9, 10]), ((-1),[5, 10])] (14817575969/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,7,8) true true
      [((-1),[8, 11]), ((1),[8]), ((1),[4, 11]), ((1),[9, 10]), ((-1),[4, 9]), ((-1),[10])] (1549917007/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (41043928187/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,7,9) true true
      [((-1),[8, 13]), ((1),[3, 8]), ((1),[13]), ((1),[9, 12]), ((-1),[9]), ((-1),[3, 12])] (96604228173/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,5) true true
      [((-1),[4, 5]), ((1),[3, 4]), ((1),[5]), ((-1),[])] (114635314029/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (851887532433/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (131447778039/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false true
      [((-1),[2, 9]), ((-1),[5, 8]), ((1),[2, 5])] (303463961069/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,9) false true
      [((1),[4, 13]), ((-1),[2, 13]), ((-1),[12]), ((1),[2])] (755098638097/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (351150537107/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (55062831233/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (161821/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (68646903903/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (424717382663/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (59783/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (161821/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (727246907/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (6085143799/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,9) false true
      [((1),[13]), ((-1),[0]), ((-1),[3, 12]), ((1),[0, 12])] (30879299259/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (101223520867/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (45548637799/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (822087574603/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (536519937359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (23340870197/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (5933093153/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (122216245531/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,8) 6

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,4,8) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (3,5,7) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .fan (3,5,9) 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨0,1,2,6,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨0,2,3,6,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨0,3,4,5,6⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨0,3,4,5,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨0,3,5,6,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨0,3,5,6,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨0,4,5,6,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨1,0,3,6,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨3,0,1,5,9⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨5,0,1,3,8⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨5,0,2,6,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,1,2,3,6⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨5,1,2,6,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 0 3 1 4 5 6

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 0 3 1 5 6 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 0 3 2 4 5 6

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 0 3 4 5 6 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 0 5 1 4 6 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 0 6 1 2 3 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 8 1 2 5 6

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 0 9 1 2 3 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 0 9 1 3 5 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 1 3 0 5 7 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 1 3 2 4 7 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 1 3 2 5 7 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 1 4 0 3 5 6

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 1 4 2 5 6 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 1 7 0 3 5 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 5 0 1 3 6

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 5 0 1 6 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 5 1 3 4 6

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 5 1 4 6 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 7 0 3 5 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 4 6 0 1 3 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 7 8 0 1 3 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,1,5,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,2,3,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,2,4,6)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,2,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,4,6,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,5,6,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,2,3,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,2,5,6)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,2,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (2,4,7,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,5,7,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (3,5,7,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def terms64 : SignedPoly := [((1),[(0,3,5),(0,3,4)]), ((-897/1000),[(0,3,5)]), ((897/1000),[(0,4,5)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 0) (b := 3) (c := 4) (d := 5) (sg := true) (ps := [6, 8]) (i := 2) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms65 : SignedPoly := [((1),[(0,3,4),(0,3,5)]), ((-897/1000),[(0,3,4)]), ((897/1000),[(3,4,5)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 3) (b := 0) (c := 5) (d := 4) (sg := false) (ps := [6, 8]) (i := 2) (by decide +kernel)
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms66 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms67 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   clause64_holds S hs,
   clause65_holds S hs,
   clause66_holds S hs,
   clause67_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 62, 28],⟨areaIndex (0,5,8),false,(523269/1000000)⟩⟩, .regular ⟨.polynomial 1,[0, 59, 57],⟨areaIndex (5,6,8),false,(337269/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 12, 11],⟨areaIndex (5,7,9),true,(46663/500000)⟩⟩, .regular ⟨.polynomial 3,[54, 46, 29],⟨areaIndex (1,3,9),true,(70651/250000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 34, 25],⟨areaIndex (2,4,8),true,(340991/1000000)⟩⟩, .regular ⟨.polynomial 5,[33, 32, 25],⟨areaIndex (3,5,7),true,(423081/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 34, 33],⟨areaIndex (5,7,8),false,(70123/200000)⟩⟩, .regular ⟨.polynomial 6,[35, 32, 26],⟨areaIndex (3,5,9),true,(182329/500000)⟩⟩,
   .regular ⟨.polynomial 7,[82, 65, 80, 73, 24],⟨areaIndex (0,1,9),true,(184257/1000000)⟩⟩, .regular ⟨.polynomial 8,[83, 65, 80, 75, 26],⟨areaIndex (0,2,6),true,(153649/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[83, 70, 82, 74, 23],⟨areaIndex (0,1,4),true,(15381/125000)⟩⟩, .regular ⟨.polynomial 10,[79, 67, 1, 73, 26],⟨areaIndex (0,3,6),true,(13571/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(13571/125000)⟩, ⟨areaIndex (0,1,4),true,(15381/125000)⟩, ⟨areaIndex (0,2,6),true,(153649/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(184257/1000000)⟩, ⟨areaIndex (3,5,9),true,(182329/500000)⟩, ⟨areaIndex (5,7,8),false,(70123/200000)⟩,
   ⟨areaIndex (3,5,7),true,(423081/1000000)⟩, ⟨areaIndex (2,4,8),true,(340991/1000000)⟩, ⟨areaIndex (1,3,9),true,(70651/250000)⟩,
   ⟨areaIndex (5,7,9),true,(46663/500000)⟩, ⟨areaIndex (5,6,8),false,(337269/1000000)⟩, ⟨areaIndex (0,5,8),false,(523269/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[75, 71, 0, 72, 26],⟨areaIndex (0,5,6),true,(19757/200000)⟩⟩, .regular ⟨.polynomial 12,[77, 70, 74, 73, 26],⟨areaIndex (0,4,9),true,(719549/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[77, 70, 76, 1, 13],⟨areaIndex (0,3,6),true,(1409/10000)⟩⟩, .regular ⟨.polynomial 14,[0, 72, 76, 2, 28],⟨areaIndex (0,6,9),true,(90437/500000)⟩⟩,
   .regular ⟨.polynomial 15,[76, 0, 75, 73, 27],⟨areaIndex (0,5,6),true,(12531/125000)⟩⟩, .regular ⟨.polynomial 16,[90, 61, 88, 67, 34],⟨areaIndex (1,3,6),true,(47263/500000)⟩⟩,
   .regular ⟨.polynomial 17,[70, 66, 0, 67, 23],⟨areaIndex (1,5,6),true,(49151/500000)⟩⟩, .regular ⟨.polynomial 18,[60, 49, 59, 53, 20],⟨areaIndex (2,3,7),true,(27057/200000)⟩⟩,
   .regular ⟨.polynomial 19,[93, 14, 83, 71, 24],⟨areaIndex (0,3,7),true,(11881/62500)⟩⟩, .regular ⟨.polynomial 20,[94, 49, 83, 73, 34],⟨areaIndex (1,3,8),true,(6907/50000)⟩⟩,
   .regular ⟨.polynomial 21,[95, 14, 85, 18, 26],⟨areaIndex (0,3,9),true,(322863/1000000)⟩⟩, .regular ⟨.polynomial 22,[87, 51, 85, 52, 36],⟨areaIndex (3,4,8),true,(106029/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(106029/1000000)⟩, ⟨areaIndex (0,3,9),true,(322863/1000000)⟩, ⟨areaIndex (1,3,8),true,(6907/50000)⟩,
   ⟨areaIndex (0,3,7),true,(11881/62500)⟩, ⟨areaIndex (2,3,7),true,(27057/200000)⟩, ⟨areaIndex (1,5,6),true,(49151/500000)⟩,
   ⟨areaIndex (1,3,6),true,(47263/500000)⟩, ⟨areaIndex (0,5,6),true,(12531/125000)⟩, ⟨areaIndex (0,6,9),true,(90437/500000)⟩,
   ⟨areaIndex (0,3,6),true,(1409/10000)⟩, ⟨areaIndex (0,4,9),true,(719549/1000000)⟩, ⟨areaIndex (0,5,6),true,(19757/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[76, 4, 75, 65, 24],⟨areaIndex (1,2,3),true,(344207/1000000)⟩⟩, .regular ⟨.polynomial 24,[97, 54, 85, 77, 38],⟨areaIndex (1,4,5),true,(121121/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[98, 54, 89, 72, 30],⟨areaIndex (0,5,8),true,(88231/200000)⟩⟩, .regular ⟨.polynomial 26,[10, 59, 84, 62, 43],⟨areaIndex (5,6,9),true,(7011/31250)⟩⟩,
   .regular ⟨.polynomial 27,[80, 63, 9, 69, 34],⟨areaIndex (3,5,6),true,(159177/500000)⟩⟩, .regular ⟨.polynomial 28,[10, 62, 75, 64, 27],⟨areaIndex (1,2,5),true,(304681/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[64, 57, 60, 24, 23],⟨areaIndex (2,3,7),true,(38117/250000)⟩⟩, .regular ⟨.polynomial 30,[5, 16, 55, 104, 79, 94, 45],⟨areaIndex (1,5,6),true,(27619/200000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 9, 4, 105, 77, 17, 45],⟨areaIndex (1,6,9),true,(139023/500000)⟩⟩, .regular ⟨.polynomial 32,[71, 18, 57, 101, 68, 97, 46],⟨areaIndex (2,4,6),true,(7849/40000)⟩⟩,
   .regular ⟨.polynomial 33,[58, 11, 6, 98, 56, 19, 47],⟨areaIndex (4,6,9),true,(29447/100000)⟩⟩, .regular ⟨.polynomial 34,[83, 92, 0, 107, 2, 95, 38],⟨areaIndex (0,5,6),true,(133781/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(133781/1000000)⟩, ⟨areaIndex (4,6,9),true,(29447/100000)⟩, ⟨areaIndex (2,4,6),true,(7849/40000)⟩,
   ⟨areaIndex (1,6,9),true,(139023/500000)⟩, ⟨areaIndex (1,5,6),true,(27619/200000)⟩, ⟨areaIndex (2,3,7),true,(38117/250000)⟩,
   ⟨areaIndex (1,2,5),true,(304681/1000000)⟩, ⟨areaIndex (3,5,6),true,(159177/500000)⟩, ⟨areaIndex (5,6,9),true,(7011/31250)⟩,
   ⟨areaIndex (0,5,8),true,(88231/200000)⟩, ⟨areaIndex (1,4,5),true,(121121/1000000)⟩, ⟨areaIndex (1,2,3),true,(344207/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[11, 0, 77, 107, 6, 21, 40],⟨areaIndex (0,2,6),true,(11617/62500)⟩⟩, .regular ⟨.polynomial 36,[7, 93, 72, 106, 5, 103, 36],⟨areaIndex (1,2,6),true,(207543/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 93, 7, 29, 89, 103, 50],⟨areaIndex (1,2,7),true,(147607/1000000)⟩⟩, .regular ⟨.polynomial 38,[91, 94, 33, 30, 90, 96, 51],⟨areaIndex (1,5,7),true,(9607/25000)⟩⟩,
   .regular ⟨.polynomial 38,[92, 95, 34, 31, 91, 97, 42],⟨areaIndex (0,3,9),true,(87473/200000)⟩⟩, .regular ⟨.polynomial 39,[38, 114, 96, 93, 98, 92, 51],⟨areaIndex (1,3,9),true,(363917/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[79, 20, 72, 95, 37, 93, 50],⟨areaIndex (4,7,8),true,(223127/1000000)⟩⟩, .regular ⟨.polynomial 41,[77, 21, 73, 95, 76, 94, 51],⟨areaIndex (5,7,8),true,(288583/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[107, 92, 15, 33, 29, 18, 49],⟨areaIndex (0,5,6),true,(137183/1000000)⟩⟩, .regular ⟨.polynomial 43,[80, 92, 76, 19, 78, 93, 52],⟨areaIndex (5,6,8),true,(220409/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[74, 116, 19, 97, 108, 6, 59],⟨areaIndex (1,7,8),true,(12379/100000)⟩⟩, .regular ⟨.polynomial 45,[120, 82, 32, 17, 118, 88, 63],⟨areaIndex (1,3,6),true,(294783/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(294783/1000000)⟩, ⟨areaIndex (1,7,8),true,(12379/100000)⟩, ⟨areaIndex (5,6,8),true,(220409/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(137183/1000000)⟩, ⟨areaIndex (5,7,8),true,(288583/1000000)⟩, ⟨areaIndex (4,7,8),true,(223127/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(363917/1000000)⟩, ⟨areaIndex (0,3,9),true,(87473/200000)⟩, ⟨areaIndex (1,5,7),true,(9607/25000)⟩,
   ⟨areaIndex (1,2,7),true,(147607/1000000)⟩, ⟨areaIndex (1,2,6),true,(207543/1000000)⟩, ⟨areaIndex (0,2,6),true,(11617/62500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[119, 81, 104, 18, 117, 83, 64],⟨areaIndex (1,6,8),true,(12369/62500)⟩⟩, .regular ⟨.polynomial 47,[102, 84, 97, 90, 1, 87, 55],⟨areaIndex (3,4,6),true,(16013/40000)⟩⟩,
   .regular ⟨.polynomial 48,[98, 83, 1, 88, 97, 85, 56],⟨areaIndex (4,6,8),true,(1583/6250)⟩⟩, .regular ⟨.polynomial 49,[114, 81, 79, 118, 113, 85, 50],⟨areaIndex (2,3,7),true,(93419/500000)⟩⟩,
   .regular ⟨.polynomial 50,[125, 76, 115, 100, 124, 2, 56],⟨areaIndex (0,4,6),true,(35229/250000)⟩⟩, .regular ⟨.polynomial 51,[126, 9, 116, 6, 125, 80, 57],⟨areaIndex (0,7,8),true,(9343/50000)⟩⟩,
   .regular ⟨.polynomial 52,[72, 45, 111],⟨areaIndex (1,5,9),true,(362021/500000)⟩⟩, .regular ⟨.polynomial 53,[122, 34, 3],⟨areaIndex (0,2,3),true,(116491/200000)⟩⟩,
   .regular ⟨.polynomial 54,[19, 3, 22],⟨areaIndex (0,2,4),true,(523013/1000000)⟩⟩, .regular ⟨.polynomial 55,[124, 3, 87],⟨areaIndex (0,2,8),true,(485381/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 114, 7],⟨areaIndex (0,4,8),true,(121799/250000)⟩⟩, .regular ⟨.polynomial 57,[14, 115, 13],⟨areaIndex (0,5,8),true,(14081/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(14081/31250)⟩, ⟨areaIndex (0,4,8),true,(121799/250000)⟩, ⟨areaIndex (0,2,8),true,(485381/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(523013/1000000)⟩, ⟨areaIndex (0,2,3),true,(116491/200000)⟩, ⟨areaIndex (1,5,9),true,(362021/500000)⟩,
   ⟨areaIndex (0,7,8),true,(9343/50000)⟩, ⟨areaIndex (0,4,6),true,(35229/250000)⟩, ⟨areaIndex (2,3,7),true,(93419/500000)⟩,
   ⟨areaIndex (4,6,8),true,(1583/6250)⟩, ⟨areaIndex (3,4,6),true,(16013/40000)⟩, ⟨areaIndex (1,6,8),true,(12369/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 58,[21, 111, 8],⟨areaIndex (1,2,3),true,(85489/200000)⟩⟩, .regular ⟨.polynomial 59,[23, 29, 96],⟨areaIndex (1,2,5),true,(219319/500000)⟩⟩,
   .regular ⟨.polynomial 60,[23, 15, 92],⟨areaIndex (1,2,8),true,(364397/1000000)⟩⟩, .regular ⟨.polynomial 61,[100, 93, 20],⟨areaIndex (2,4,8),true,(409127/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[98, 94, 20],⟨areaIndex (2,5,8),true,(266657/500000)⟩⟩, .regular ⟨.polynomial 63,[93, 92, 21],⟨areaIndex (3,5,7),true,(474583/1000000)⟩⟩,
   .support 64 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [129, 80] ⟨areaIndex (0,4,5),true,(6839/62500)⟩, .support 65 ⟨areaIndex (0,3,4), areaIndex (0,3,5), areaIndex (3,4,5), (897/1000)⟩ [131, 80] ⟨areaIndex (3,4,5),true,(29049/200000)⟩,
   .regular ⟨.polynomial 66,[74],⟨areaIndex (1,2,3),false,(243099/500000)⟩⟩, .regular ⟨.polynomial 67,[1],⟨areaIndex (2,3,5),false,(170951/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[86, 105, 25, 33, 134, 112, 2],⟨areaIndex (3,4,6),true,(51187/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,5, false⟩,[87, 106, 26, 34, 134, 112],⟨areaIndex (3,5,6),true,(91807/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(91807/250000)⟩, ⟨areaIndex (3,4,6),true,(51187/125000)⟩, ⟨areaIndex (2,3,5),false,(170951/200000)⟩,
   ⟨areaIndex (1,2,3),false,(243099/500000)⟩, ⟨areaIndex (3,4,5),true,(29049/200000)⟩, ⟨areaIndex (0,4,5),true,(6839/62500)⟩,
   ⟨areaIndex (3,5,7),true,(474583/1000000)⟩, ⟨areaIndex (2,5,8),true,(266657/500000)⟩, ⟨areaIndex (2,4,8),true,(409127/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(364397/1000000)⟩, ⟨areaIndex (1,2,5),true,(219319/500000)⟩, ⟨areaIndex (1,2,3),true,(85489/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[88, 107, 27, 35, 13, 8, 95],⟨areaIndex (4,6,8),true,(260419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[89, 108, 28, 36, 59, 109, 95],⟨areaIndex (4,6,9),true,(41683/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,5,8, true⟩,[90, 109, 29, 37, 14, 9],⟨areaIndex (5,6,8),true,(240721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[90, 105, 21, 142, 34, 114, 100],⟨areaIndex (3,7,9),true,(147171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,0,5, true⟩,[90, 5, 23, 61, 139, 9],⟨areaIndex (0,5,6),true,(149839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,5, true⟩,[91, 53, 18, 139, 140, 10],⟨areaIndex (0,5,8),true,(92193/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,0,9, false⟩,[91, 6, 1, 63, 37, 135],⟨areaIndex (0,6,9),true,(230263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[92, 107, 1, 141, 93, 12],⟨areaIndex (0,4,8),false,(543079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[93, 108, 2, 142, 71, 38, 25],⟨areaIndex (1,8,9),true,(185899/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[93, 5, 136, 60, 155, 20, 135],⟨areaIndex (1,2,7),true,(157521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,0,2, false⟩,[2, 9, 138, 29, 25, 24],⟨areaIndex (0,2,6),true,(53877/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,0,5, true⟩,[94, 9, 4, 30, 16, 140],⟨areaIndex (0,5,6),true,(7577/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(7577/50000)⟩, ⟨areaIndex (0,2,6),true,(53877/250000)⟩, ⟨areaIndex (1,2,7),true,(157521/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(185899/500000)⟩, ⟨areaIndex (0,4,8),false,(543079/1000000)⟩, ⟨areaIndex (0,6,9),true,(230263/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(92193/200000)⟩, ⟨areaIndex (0,5,6),true,(149839/1000000)⟩, ⟨areaIndex (3,7,9),true,(147171/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(240721/1000000)⟩, ⟨areaIndex (4,6,9),true,(41683/125000)⟩, ⟨areaIndex (4,6,8),true,(260419/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,5), 6,0,3, false⟩,[83, 9, 140, 0, 147, 146],⟨areaIndex (0,3,6),true,(37569/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[84, 10, 141, 1, 159, 23, 22],⟨areaIndex (1,2,6),true,(233027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,9, false⟩,[85, 11, 142, 2, 77, 31, 5],⟨areaIndex (1,6,9),true,(41813/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[18, 35, 138, 5, 158, 4, 2],⟨areaIndex (0,6,7),true,(134989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,0,2, true⟩,[94, 123, 56, 2, 162, 104],⟨areaIndex (0,2,6),false,(29127/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,0,3, true⟩,[95, 124, 57, 3, 162, 33, 102],⟨areaIndex (0,3,6),false,(39989/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[93, 16, 3, 138, 162, 23, 147],⟨areaIndex (0,5,6),true,(162723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,6, false⟩,[21, 25, 125, 39, 2, 1, 0],⟨areaIndex (0,6,7),false,(16693/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,6,7),false,(16693/125000)⟩, ⟨areaIndex (0,5,6),true,(162723/1000000)⟩, ⟨areaIndex (0,3,6),false,(39989/250000)⟩,
   ⟨areaIndex (0,2,6),false,(29127/125000)⟩, ⟨areaIndex (0,6,7),true,(134989/1000000)⟩, ⟨areaIndex (1,6,9),true,(41813/125000)⟩,
   ⟨areaIndex (1,2,6),true,(233027/1000000)⟩, ⟨areaIndex (0,3,6),true,(37569/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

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
  exact false_of_endpoints (l := 4) (u := 0)
    (index := areaIndex (0,6,7)) (low := (134989/1000000))
    (high := (16693/125000)) hb8
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhllhlStage0
