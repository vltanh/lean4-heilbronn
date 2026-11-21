module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmmppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((22029/100000),(295313/500000)), ((4771/40000),(77087/200000)), ((233807/500000),(366463/500000)), ((672683/1000000),(907/1000)), ((162513/1000000),(9813/15625)), ((397893/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((102259/200000),(6363/8000)), ((28073/125000),(497417/1000000)), ((230289/1000000),(56679/100000)), ((416631/1000000),(148211/200000)), ((891279/1000000),(1)), ((71543/200000),(73777/125000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(50523704039/62500000000)⟩, ⟨areaIndex (2,3,5),false,(478255949/500000000)⟩, ⟨areaIndex (1,5,9),false,(4755615067/5000000000)⟩,
   ⟨areaIndex (1,4,9),false,(86525811883/100000000000)⟩, ⟨areaIndex (1,4,7),false,(41649339813/62500000000)⟩, ⟨areaIndex (1,3,9),false,(3870152253/8000000000)⟩,
   ⟨areaIndex (1,3,5),false,(39556297/40000000)⟩, ⟨areaIndex (1,3,4),false,(425819766223/500000000000)⟩, ⟨areaIndex (1,2,4),false,(613651/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(556581457/1000000000)⟩, ⟨areaIndex (0,5,9),false,(77971/100000)⟩, ⟨areaIndex (0,3,5),false,(77971/100000)⟩,
   ⟨areaIndex (0,3,4),false,(706190256391/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(29521713913/50000000000)⟩, ⟨areaIndex (0,2,4),false,(35490945037/50000000000)⟩,
   ⟨areaIndex (0,1,9),false,(2362308389/4000000000)⟩, ⟨areaIndex (0,1,3),false,(71256761269/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(168817205301/500000000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(38420798767/250000000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(149667559039/200000000000)⟩,
   ⟨areaIndex (1,3,4),true,(394529521/1000000000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(91233269919/250000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(1199196103/12500000000)⟩,
   ⟨areaIndex (0,2,3),true,(215917650151/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(70715839/625000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(6439994951/50000000000)⟩, ⟨areaIndex (0,1,3),true,(10969967003/40000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (50523704039/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (478255949/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (4755615067/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (86525811883/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (41649339813/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (3870152253/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (39556297/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (425819766223/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (613651/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (556581457/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (77971/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (77971/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (706190256391/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (29521713913/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (35490945037/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (2362308389/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (71256761269/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (168817205301/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (38420798767/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (149667559039/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (394529521/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (91233269919/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (1199196103/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (215917650151/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (70715839/625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (6439994951/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (10969967003/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,4,5,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 1 2 5 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 1 2 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 2 5 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 7 1 3 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 8 1 3 4 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 4 0 2 3 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 4 5 7 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 8 0 2 3 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 1 3 5 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,7,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,5,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,5,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,4,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,5,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,7,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,4,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (0,5,7) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (0,5,9) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (1,2,3) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,3,4) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 0 8 1 2 3 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 9 2 3 5 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 5 0 1 7 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 7 0 1 5 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 3 8 0 1 5 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 4 8 0 1 5 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 7 8 1 4 5 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,2,3,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,4,8,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,3,4,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[59, 48, 36],⟨areaIndex (0,1,9),true,(59829/200000)⟩⟩, .regular ⟨.polynomial 1,[14, 49, 25],⟨areaIndex (0,2,7),false,(80887/200000)⟩⟩,
   .regular ⟨.polynomial 2,[65, 46, 62, 49, 18],⟨areaIndex (1,2,5),true,(134081/1000000)⟩⟩, .regular ⟨.polynomial 3,[44, 38, 43, 41, 6],⟨areaIndex (1,5,8),true,(124147/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 31, 60, 37, 5],⟨areaIndex (0,2,7),true,(135287/1000000)⟩⟩, .regular ⟨.polynomial 5,[52, 32, 2, 38, 6],⟨areaIndex (1,2,7),true,(5901/62500)⟩⟩,
   .regular ⟨.polynomial 6,[39, 31, 37, 33, 7],⟨areaIndex (2,7,9),true,(94603/1000000)⟩⟩, .regular ⟨.polynomial 7,[69, 40, 64, 50, 16],⟨areaIndex (0,3,7),true,(5899/50000)⟩⟩,
   .regular ⟨.polynomial 8,[52, 30, 50, 31, 15],⟨areaIndex (3,5,9),true,(56093/500000)⟩⟩, .regular ⟨.polynomial 9,[54, 37, 49, 43, 17],⟨areaIndex (3,4,8),true,(1387/12500)⟩⟩,
   .regular ⟨.polynomial 10,[40, 1, 35, 33, 11],⟨areaIndex (4,5,9),true,(100199/1000000)⟩⟩, .regular ⟨.polynomial 11,[10, 33, 63, 53, 14],⟨areaIndex (0,3,9),true,(2341/15625)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(2341/15625)⟩, ⟨areaIndex (4,5,9),true,(100199/1000000)⟩, ⟨areaIndex (3,4,8),true,(1387/12500)⟩,
   ⟨areaIndex (3,5,9),true,(56093/500000)⟩, ⟨areaIndex (0,3,7),true,(5899/50000)⟩, ⟨areaIndex (2,7,9),true,(94603/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(5901/62500)⟩, ⟨areaIndex (0,2,7),true,(135287/1000000)⟩, ⟨areaIndex (1,5,8),true,(124147/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(134081/1000000)⟩, ⟨areaIndex (0,2,7),false,(80887/200000)⟩, ⟨areaIndex (0,1,9),true,(59829/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[64, 48, 60, 51, 27],⟨areaIndex (4,7,9),true,(166753/1000000)⟩⟩, .regular ⟨.polynomial 13,[62, 6, 61, 38, 26],⟨areaIndex (5,7,9),true,(30803/200000)⟩⟩,
   .regular ⟨.polynomial 14,[41, 13, 0, 77, 7, 74, 14],⟨areaIndex (0,1,7),true,(131847/1000000)⟩⟩, .regular ⟨.polynomial 15,[61, 70, 43, 77, 55, 72, 27],⟨areaIndex (1,2,8),true,(2027/15625)⟩⟩,
   .regular ⟨.polynomial 16,[43, 71, 34, 73, 42, 8, 27],⟨areaIndex (2,7,8),true,(98857/1000000)⟩⟩, .regular ⟨.polynomial 17,[61, 65, 8, 2, 59, 68, 19],⟨areaIndex (0,3,7),true,(42641/250000)⟩⟩,
   .regular ⟨.polynomial 18,[40, 76, 57, 73, 60, 71, 25],⟨areaIndex (0,8,9),true,(14551/125000)⟩⟩, .regular ⟨.polynomial 19,[76, 59, 51, 80, 74, 65, 26],⟨areaIndex (0,2,8),true,(119819/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[38, 59, 37, 61, 6, 60, 24],⟨areaIndex (5,8,9),true,(27959/200000)⟩⟩, .regular ⟨.polynomial 21,[78, 39, 54, 71, 3, 47, 19],⟨areaIndex (3,5,8),true,(159907/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[66, 39, 13, 59, 64, 40, 24],⟨areaIndex (3,7,8),true,(111421/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 71, 59],⟨areaIndex (0,1,9),true,(317847/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(317847/1000000)⟩, ⟨areaIndex (3,7,8),true,(111421/1000000)⟩, ⟨areaIndex (3,5,8),true,(159907/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(27959/200000)⟩, ⟨areaIndex (0,2,8),true,(119819/1000000)⟩, ⟨areaIndex (0,8,9),true,(14551/125000)⟩,
   ⟨areaIndex (0,3,7),true,(42641/250000)⟩, ⟨areaIndex (2,7,8),true,(98857/1000000)⟩, ⟨areaIndex (1,2,8),true,(2027/15625)⟩,
   ⟨areaIndex (0,1,7),true,(131847/1000000)⟩, ⟨areaIndex (5,7,9),true,(30803/200000)⟩, ⟨areaIndex (4,7,9),true,(166753/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[79, 77, 14],⟨areaIndex (0,3,4),true,(928/3125)⟩⟩, .regular ⟨.polynomial 25,[80, 75, 3],⟨areaIndex (0,3,5),true,(345907/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[76, 7, 5],⟨areaIndex (0,5,9),true,(349203/1000000)⟩⟩, .regular ⟨.polynomial 27,[21, 70, 60],⟨areaIndex (1,2,3),true,(8763/31250)⟩⟩,
   .regular ⟨.polynomial 28,[12, 68, 56],⟨areaIndex (1,2,4),true,(19733/62500)⟩⟩, .regular ⟨.polynomial 29,[25, 66, 47],⟨areaIndex (1,5,7),true,(310147/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[63, 13, 7],⟨areaIndex (2,3,8),true,(151639/500000)⟩⟩, .regular ⟨.polynomial 31,[60, 24, 18],⟨areaIndex (2,4,9),true,(88589/250000)⟩⟩,
   .regular ⟨.polynomial 32,[58, 15, 50],⟨areaIndex (2,5,7),true,(284857/1000000)⟩⟩, .regular ⟨.polynomial 33,[33, 26, 19],⟨areaIndex (2,5,7),false,(279881/500000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 27, 51],⟨areaIndex (2,8,9),true,(14323/50000)⟩⟩, .support 35 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [86, 1] ⟨areaIndex (0,2,5),true,(126337/1000000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(126337/1000000)⟩, ⟨areaIndex (2,8,9),true,(14323/50000)⟩, ⟨areaIndex (2,5,7),false,(279881/500000)⟩,
   ⟨areaIndex (2,5,7),true,(284857/1000000)⟩, ⟨areaIndex (2,4,9),true,(88589/250000)⟩, ⟨areaIndex (2,3,8),true,(151639/500000)⟩,
   ⟨areaIndex (1,5,7),true,(310147/1000000)⟩, ⟨areaIndex (1,2,4),true,(19733/62500)⟩, ⟨areaIndex (1,2,3),true,(8763/31250)⟩,
   ⟨areaIndex (0,5,9),true,(349203/1000000)⟩, ⟨areaIndex (0,3,5),true,(345907/1000000)⟩, ⟨areaIndex (0,3,4),true,(928/3125)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[8],⟨areaIndex (1,2,5),true,(8763/31250)⟩⟩, .regular ⟨.polynomial 37,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[53, 74, 86, 23, 99, 41],⟨areaIndex (1,4,7),false,(286233/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[54, 75, 87, 24, 99, 41],⟨areaIndex (1,5,7),false,(318463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[55, 76, 88, 25, 4, 3, 40],⟨areaIndex (2,5,7),false,(489731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[56, 77, 89, 26, 16, 86, 63],⟨areaIndex (3,4,7),true,(863/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[57, 78, 90, 27, 16, 86, 33],⟨areaIndex (3,5,7),true,(249167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[57, 71, 96, 23, 31, 74, 65],⟨areaIndex (3,8,9),true,(20089/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[57, 37, 92, 39, 99, 13, 0],⟨areaIndex (3,7,8),true,(127827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[58, 38, 93, 40, 18, 70],⟨areaIndex (5,7,9),true,(10329/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[58, 36, 99, 101, 109, 18, 17],⟨areaIndex (1,2,8),true,(36753/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[59, 37, 100, 102, 23, 89, 86],⟨areaIndex (1,8,9),true,(84939/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(84939/250000)⟩, ⟨areaIndex (1,2,8),true,(36753/250000)⟩, ⟨areaIndex (5,7,9),true,(10329/62500)⟩,
   ⟨areaIndex (3,7,8),true,(127827/1000000)⟩, ⟨areaIndex (3,8,9),true,(20089/200000)⟩, ⟨areaIndex (3,5,7),true,(249167/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(863/5000)⟩, ⟨areaIndex (2,5,7),false,(489731/1000000)⟩, ⟨areaIndex (1,5,7),false,(318463/500000)⟩,
   ⟨areaIndex (1,4,7),false,(286233/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(8763/31250)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[60, 38, 101, 103, 96, 69, 35],⟨areaIndex (7,8,9),true,(12839/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[60, 27, 99, 104, 34, 92, 19],⟨areaIndex (1,7,8),true,(126867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[58, 78, 90, 3, 89, 18],⟨areaIndex (4,8,9),true,(993/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[56, 72, 87, 94, 109, 106, 32],⟨areaIndex (0,7,8),true,(97499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[13, 71, 2, 92, 112, 106, 103],⟨areaIndex (0,5,8),true,(7701/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,5, true⟩,[56, 2, 5, 93, 94, 91],⟨areaIndex (1,5,8),true,(67469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[14, 72, 4, 0, 96, 45, 75],⟨areaIndex (3,8,9),true,(6199/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[15, 73, 5, 1, 94, 44, 42],⟨areaIndex (4,8,9),true,(100501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[18, 13, 23, 89, 28, 19],⟨areaIndex (1,2,7),true,(116821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[19, 14, 24, 90, 88, 82],⟨areaIndex (2,7,9),true,(100367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[17, 76, 41, 84, 92, 81, 16],⟨areaIndex (3,4,8),true,(38643/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[18, 77, 42, 85, 84, 13],⟨areaIndex (5,8,9),true,(81587/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(81587/500000)⟩, ⟨areaIndex (3,4,8),true,(38643/250000)⟩, ⟨areaIndex (2,7,9),true,(100367/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(116821/1000000)⟩, ⟨areaIndex (4,8,9),true,(100501/500000)⟩, ⟨areaIndex (3,8,9),true,(6199/50000)⟩,
   ⟨areaIndex (1,5,8),true,(67469/500000)⟩, ⟨areaIndex (0,5,8),true,(7701/62500)⟩, ⟨areaIndex (0,7,8),true,(97499/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(993/6250)⟩, ⟨areaIndex (1,7,8),true,(126867/1000000)⟩, ⟨areaIndex (7,8,9),true,(12839/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[60, 14, 2, 27, 123, 120, 36],⟨areaIndex (0,1,7),true,(172231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[61, 1, 26, 87, 124, 121, 37],⟨areaIndex (0,1,8),true,(118867/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[81, 13],⟨areaIndex (1,4,9),true,(351281/500000)⟩⟩, .regular ⟨.polynomial 39,[81, 14],⟨areaIndex (1,5,9),true,(351281/500000)⟩⟩,
   .regular ⟨.polynomial 40,[19, 82],⟨areaIndex (2,3,5),true,(727677/1000000)⟩⟩, .regular ⟨.polynomial 41,[83, 16],⟨areaIndex (2,5,9),true,(351281/500000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 114, 102],⟨areaIndex (0,1,9),true,(358231/1000000)⟩⟩, .regular ⟨.polynomial 42,[120, 48, 11],⟨areaIndex (0,4,9),true,(41041/100000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 16, 86],⟨areaIndex (0,5,7),true,(62743/200000)⟩⟩, .regular ⟨.polynomial 44,[16, 50, 9],⟨areaIndex (0,5,9),true,(201399/500000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 113, 103],⟨areaIndex (1,2,3),true,(302821/1000000)⟩⟩, .regular ⟨.polynomial 46,[104, 100, 29],⟨areaIndex (2,3,4),true,(1793/5000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(1793/5000)⟩, ⟨areaIndex (1,2,3),true,(302821/1000000)⟩, ⟨areaIndex (0,5,9),true,(201399/500000)⟩,
   ⟨areaIndex (0,5,7),true,(62743/200000)⟩, ⟨areaIndex (0,4,9),true,(41041/100000)⟩, ⟨areaIndex (0,1,9),true,(358231/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(351281/500000)⟩, ⟨areaIndex (2,3,5),true,(727677/1000000)⟩, ⟨areaIndex (1,5,9),true,(351281/500000)⟩,
   ⟨areaIndex (1,4,9),true,(351281/500000)⟩, ⟨areaIndex (0,1,8),true,(118867/1000000)⟩, ⟨areaIndex (0,1,7),true,(172231/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 5,[1, 39, 35, 105, 34],⟨areaIndex (1,2,7),true,(61929/500000)⟩⟩, .regular ⟨.polynomial 6,[106, 7, 104, 40, 35],⟨areaIndex (2,7,9),true,(20249/200000)⟩⟩,
   .regular ⟨.polynomial 47,[134, 8, 4, 37, 76],⟨areaIndex (0,2,5),true,(187451/1000000)⟩⟩, .regular ⟨.polynomial 48,[38, 15, 11, 101, 75],⟨areaIndex (1,5,8),true,(137429/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[106, 67, 10, 99, 38],⟨areaIndex (4,5,9),true,(106547/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 95, 103, 34, 36],⟨areaIndex (3,5,8),true,(92751/500000)⟩⟩,
   .regular ⟨.polynomial 11,[11, 100, 10, 120, 81],⟨areaIndex (0,3,9),true,(170839/1000000)⟩⟩, .regular ⟨.polynomial 13,[9, 5, 127, 13, 92],⟨areaIndex (5,7,9),true,(179731/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 135, 98, 137, 106, 62, 91],⟨areaIndex (2,7,8),true,(105827/1000000)⟩⟩, .regular ⟨.polynomial 17,[125, 129, 72, 20, 123, 12, 83],⟨areaIndex (0,3,7),true,(185511/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 29, 17, 20, 45, 137, 88],⟨areaIndex (0,2,8),true,(151569/1000000)⟩⟩, .regular ⟨.polynomial 18,[105, 21, 20, 138, 125, 136, 90],⟨areaIndex (0,8,9),true,(15021/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(15021/125000)⟩, ⟨areaIndex (0,2,8),true,(151569/1000000)⟩, ⟨areaIndex (0,3,7),true,(185511/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(105827/1000000)⟩, ⟨areaIndex (5,7,9),true,(179731/1000000)⟩, ⟨areaIndex (0,3,9),true,(170839/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(92751/500000)⟩, ⟨areaIndex (4,5,9),true,(106547/1000000)⟩, ⟨areaIndex (1,5,8),true,(137429/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(187451/1000000)⟩, ⟨areaIndex (2,7,9),true,(20249/200000)⟩, ⟨areaIndex (1,2,7),true,(61929/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 51,[19, 132, 51, 5, 117, 14, 97],⟨areaIndex (3,5,7),true,(65121/250000)⟩⟩, .regular ⟨.polynomial 20,[103, 22, 36, 126, 5, 125, 46],⟨areaIndex (5,8,9),true,(85453/500000)⟩⟩,
   .regular ⟨.polynomial 52,[122, 11, 134, 49, 19, 53, 86],⟨areaIndex (0,1,7),true,(180059/1000000)⟩⟩, .regular ⟨.polynomial 53,[147, 13, 17, 14, 20, 54, 89],⟨areaIndex (0,2,7),true,(169641/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[148, 33, 24, 143, 21, 10, 98],⟨areaIndex (1,3,8),true,(183813/1000000)⟩⟩, .regular ⟨.polynomial 55,[149, 33, 19, 129, 22, 109, 91],⟨areaIndex (0,4,8),true,(47033/500000)⟩⟩,
   .regular ⟨.polynomial 56,[131, 41, 13, 40, 27, 108, 92],⟨areaIndex (4,7,8),true,(6219/62500)⟩⟩, .regular ⟨.polynomial 23,[4, 139, 127],⟨areaIndex (0,1,9),true,(366059/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[4, 10, 125],⟨areaIndex (0,2,3),true,(56019/125000)⟩⟩, .regular ⟨.polynomial 24,[148, 3, 34],⟨areaIndex (0,3,4),true,(170819/500000)⟩⟩,
   .regular ⟨.polynomial 58,[4, 10, 38],⟨areaIndex (0,4,9),true,(103809/250000)⟩⟩, .regular ⟨.polynomial 26,[42, 11, 9],⟨areaIndex (0,5,9),true,(41429/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(41429/100000)⟩, ⟨areaIndex (0,4,9),true,(103809/250000)⟩, ⟨areaIndex (0,3,4),true,(170819/500000)⟩,
   ⟨areaIndex (0,2,3),true,(56019/125000)⟩, ⟨areaIndex (0,1,9),true,(366059/1000000)⟩, ⟨areaIndex (4,7,8),true,(6219/62500)⟩,
   ⟨areaIndex (0,4,8),true,(47033/500000)⟩, ⟨areaIndex (1,3,8),true,(183813/1000000)⟩, ⟨areaIndex (0,2,7),true,(169641/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(180059/1000000)⟩, ⟨areaIndex (5,8,9),true,(85453/500000)⟩, ⟨areaIndex (3,5,7),true,(65121/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[23, 139, 129],⟨areaIndex (1,2,3),true,(154929/500000)⟩⟩, .regular ⟨.polynomial 59,[8, 137, 38],⟨areaIndex (1,3,4),true,(86277/200000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 48, 116],⟨areaIndex (1,5,7),true,(22331/62500)⟩⟩, .regular ⟨.polynomial 30,[132, 18, 54],⟨areaIndex (2,3,8),true,(163327/500000)⟩⟩,
   .regular ⟨.polynomial 32,[126, 19, 118],⟨areaIndex (2,5,7),true,(291827/1000000)⟩⟩, .regular ⟨.polynomial 34,[20, 27, 52],⟨areaIndex (2,8,9),true,(38723/125000)⟩⟩,
   .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(154929/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[118, 139, 151, 16, 28, 0, 103],⟨areaIndex (2,5,7),false,(475471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[119, 140, 152, 17, 10, 6, 126],⟨areaIndex (3,4,7),true,(1159/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[120, 141, 153, 18, 10, 42],⟨areaIndex (4,7,9),true,(176023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[119, 32, 154, 18, 161, 6, 51],⟨areaIndex (3,7,8),true,(8669/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[120, 33, 155, 19, 11, 41],⟨areaIndex (5,7,9),true,(181701/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(181701/1000000)⟩, ⟨areaIndex (3,7,8),true,(8669/62500)⟩, ⟨areaIndex (4,7,9),true,(176023/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(1159/6250)⟩, ⟨areaIndex (2,5,7),false,(475471/1000000)⟩, ⟨areaIndex (1,2,5),true,(154929/500000)⟩,
   ⟨areaIndex (2,8,9),true,(38723/125000)⟩, ⟨areaIndex (2,5,7),true,(291827/1000000)⟩, ⟨areaIndex (2,3,8),true,(163327/500000)⟩,
   ⟨areaIndex (1,5,7),true,(22331/62500)⟩, ⟨areaIndex (1,3,4),true,(86277/200000)⟩, ⟨areaIndex (1,2,3),true,(154929/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[120, 49, 18, 163, 16, 150, 45],⟨areaIndex (1,8,9),true,(70767/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[121, 50, 19, 164, 157, 130, 3],⟨areaIndex (7,8,9),true,(103933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[121, 32, 57, 165, 23, 153, 11],⟨areaIndex (1,7,8),true,(36309/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[120, 144, 154, 38, 49, 28, 166],⟨areaIndex (0,7,8),true,(26777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[73, 21, 1, 152, 172, 166, 43],⟨areaIndex (0,5,8),true,(16107/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[74, 22, 2, 153, 155, 135, 134],⟨areaIndex (3,8,9),true,(125329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,5, true⟩,[117, 58, 5, 154, 155, 50],⟨areaIndex (1,5,8),true,(138359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[75, 133, 4, 0, 52, 38, 9],⟨areaIndex (4,8,9),true,(41733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[78, 31, 15, 149, 19, 13],⟨areaIndex (1,2,7),true,(32867/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[79, 32, 16, 150, 148, 51],⟨areaIndex (2,7,9),true,(2549/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[14, 136, 37, 144, 46, 141, 13],⟨areaIndex (3,4,8),true,(163031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 137, 38, 145, 53, 11],⟨areaIndex (5,8,9),true,(172957/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(172957/1000000)⟩, ⟨areaIndex (3,4,8),true,(163031/1000000)⟩, ⟨areaIndex (2,7,9),true,(2549/25000)⟩,
   ⟨areaIndex (1,2,7),true,(32867/250000)⟩, ⟨areaIndex (4,8,9),true,(41733/200000)⟩, ⟨areaIndex (1,5,8),true,(138359/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(125329/1000000)⟩, ⟨areaIndex (0,5,8),true,(16107/125000)⟩, ⟨areaIndex (0,7,8),true,(26777/250000)⟩,
   ⟨areaIndex (1,7,8),true,(36309/250000)⟩, ⟨areaIndex (7,8,9),true,(103933/1000000)⟩, ⟨areaIndex (1,8,9),true,(70767/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[120, 12, 2, 19, 183, 180, 28],⟨areaIndex (0,1,7),true,(7663/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[121, 1, 19, 147, 184, 181, 29],⟨areaIndex (0,1,8),true,(62207/500000)⟩⟩,
   .regular ⟨.polynomial 38,[31, 12],⟨areaIndex (1,4,9),true,(710287/1000000)⟩⟩, .regular ⟨.polynomial 39,[141, 13],⟨areaIndex (1,5,9),true,(703783/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 142],⟨areaIndex (2,3,5),true,(369277/500000)⟩⟩, .regular ⟨.polynomial 41,[143, 15],⟨areaIndex (2,5,9),true,(703783/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 174, 162],⟨areaIndex (0,1,9),true,(15103/40000)⟩⟩, .regular ⟨.polynomial 42,[37, 43, 11],⟨areaIndex (0,4,9),true,(422899/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 16, 146],⟨areaIndex (0,5,7),true,(82241/250000)⟩⟩, .regular ⟨.polynomial 44,[16, 45, 9],⟨areaIndex (0,5,9),true,(421981/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 173, 163],⟨areaIndex (1,2,3),true,(79367/250000)⟩⟩, .regular ⟨.polynomial 60,[191, 8, 4, 172, 133],⟨areaIndex (0,1,4),true,(6523/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(6523/50000)⟩, ⟨areaIndex (1,2,3),true,(79367/250000)⟩, ⟨areaIndex (0,5,9),true,(421981/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(82241/250000)⟩, ⟨areaIndex (0,4,9),true,(422899/1000000)⟩, ⟨areaIndex (0,1,9),true,(15103/40000)⟩,
   ⟨areaIndex (2,5,9),true,(703783/1000000)⟩, ⟨areaIndex (2,3,5),true,(369277/500000)⟩, ⟨areaIndex (1,5,9),true,(703783/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(710287/1000000)⟩, ⟨areaIndex (0,1,8),true,(62207/500000)⟩, ⟨areaIndex (0,1,7),true,(7663/40000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 5,[1, 31, 29, 165, 94],⟨areaIndex (1,2,7),true,(33479/250000)⟩⟩, .regular ⟨.polynomial 6,[166, 7, 164, 32, 95],⟨areaIndex (2,7,9),true,(20417/200000)⟩⟩,
   .regular ⟨.polynomial 47,[194, 8, 4, 31, 136],⟨areaIndex (0,2,5),true,(12893/62500)⟩⟩, .regular ⟨.polynomial 48,[32, 15, 11, 161, 135],⟨areaIndex (1,5,8),true,(73631/500000)⟩⟩,
   .regular ⟨.polynomial 10,[166, 127, 10, 159, 98],⟨areaIndex (4,5,9),true,(6667/62500)⟩⟩, .regular ⟨.polynomial 49,[12, 155, 163, 52, 33],⟨areaIndex (3,5,8),true,(195407/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[164, 30, 12, 156, 34],⟨areaIndex (5,8,9),true,(43299/250000)⟩⟩, .regular ⟨.polynomial 11,[12, 161, 11, 181, 142],⟨areaIndex (0,3,9),true,(35389/200000)⟩⟩,
   .regular ⟨.polynomial 16,[39, 195, 158, 47, 166, 58, 151],⟨areaIndex (2,7,8),true,(110387/1000000)⟩⟩, .regular ⟨.polynomial 17,[185, 189, 132, 20, 183, 12, 143],⟨areaIndex (0,3,7),true,(38453/200000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 29, 17, 20, 39, 197, 148],⟨areaIndex (0,2,8),true,(163423/1000000)⟩⟩, .regular ⟨.polynomial 18,[165, 21, 20, 198, 185, 53, 150],⟨areaIndex (0,8,9),true,(60983/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(60983/500000)⟩, ⟨areaIndex (0,2,8),true,(163423/1000000)⟩, ⟨areaIndex (0,3,7),true,(38453/200000)⟩,
   ⟨areaIndex (2,7,8),true,(110387/1000000)⟩, ⟨areaIndex (0,3,9),true,(35389/200000)⟩, ⟨areaIndex (5,8,9),true,(43299/250000)⟩,
   ⟨areaIndex (3,5,8),true,(195407/1000000)⟩, ⟨areaIndex (4,5,9),true,(6667/62500)⟩, ⟨areaIndex (1,5,8),true,(73631/500000)⟩,
   ⟨areaIndex (0,2,5),true,(12893/62500)⟩, ⟨areaIndex (2,7,9),true,(20417/200000)⟩, ⟨areaIndex (1,2,7),true,(33479/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 51,[19, 192, 43, 4, 177, 14, 157],⟨areaIndex (3,5,7),true,(270253/1000000)⟩⟩, .regular ⟨.polynomial 52,[181, 10, 193, 42, 18, 44, 145],⟨areaIndex (0,1,7),true,(39137/200000)⟩⟩,
   .regular ⟨.polynomial 53,[206, 12, 16, 13, 19, 45, 148],⟨areaIndex (0,2,7),true,(46311/250000)⟩⟩, .regular ⟨.polynomial 54,[207, 33, 23, 202, 20, 9, 157],⟨areaIndex (1,3,8),true,(96759/500000)⟩⟩,
   .regular ⟨.polynomial 55,[208, 32, 18, 188, 21, 168, 150],⟨areaIndex (0,4,8),true,(49291/500000)⟩⟩, .regular ⟨.polynomial 56,[190, 39, 12, 38, 26, 167, 151],⟨areaIndex (4,7,8),true,(102533/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 198, 186],⟨areaIndex (0,1,9),true,(76337/200000)⟩⟩, .regular ⟨.polynomial 57,[4, 9, 184],⟨areaIndex (0,2,3),true,(470509/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[207, 3, 33],⟨areaIndex (0,3,4),true,(354613/1000000)⟩⟩, .regular ⟨.polynomial 58,[4, 9, 37],⟨areaIndex (0,4,9),true,(429213/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[41, 10, 15],⟨areaIndex (0,5,9),true,(212009/500000)⟩⟩, .regular ⟨.polynomial 27,[22, 198, 188],⟨areaIndex (1,2,3),true,(79979/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(79979/250000)⟩, ⟨areaIndex (0,5,9),true,(212009/500000)⟩, ⟨areaIndex (0,4,9),true,(429213/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(354613/1000000)⟩, ⟨areaIndex (0,2,3),true,(470509/1000000)⟩, ⟨areaIndex (0,1,9),true,(76337/200000)⟩,
   ⟨areaIndex (4,7,8),true,(102533/1000000)⟩, ⟨areaIndex (0,4,8),true,(49291/500000)⟩, ⟨areaIndex (1,3,8),true,(96759/500000)⟩,
   ⟨areaIndex (0,2,7),true,(46311/250000)⟩, ⟨areaIndex (0,1,7),true,(39137/200000)⟩, ⟨areaIndex (3,5,7),true,(270253/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 59,[8, 196, 37],⟨areaIndex (1,3,4),true,(449549/1000000)⟩⟩, .regular ⟨.polynomial 29,[21, 46, 175],⟨areaIndex (1,5,7),true,(192749/500000)⟩⟩,
   .regular ⟨.polynomial 30,[191, 17, 51],⟨areaIndex (2,3,8),true,(342091/1000000)⟩⟩, .regular ⟨.polynomial 32,[185, 18, 177],⟨areaIndex (2,5,7),true,(296387/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 26, 50],⟨areaIndex (2,8,9),true,(63281/200000)⟩⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(79979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[177, 198, 210, 16, 30, 165],⟨areaIndex (1,4,7),false,(114441/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[178, 199, 211, 17, 28, 1, 163],⟨areaIndex (2,5,7),false,(470921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[179, 200, 212, 18, 11, 7, 186],⟨areaIndex (3,4,7),true,(190343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[180, 201, 213, 19, 11, 42],⟨areaIndex (4,7,9),true,(2243/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[179, 32, 214, 19, 221, 7, 52],⟨areaIndex (3,7,8),true,(142377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[180, 33, 215, 20, 12, 41],⟨areaIndex (5,7,9),true,(36833/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(36833/200000)⟩, ⟨areaIndex (3,7,8),true,(142377/1000000)⟩, ⟨areaIndex (4,7,9),true,(2243/12500)⟩,
   ⟨areaIndex (3,4,7),true,(190343/1000000)⟩, ⟨areaIndex (2,5,7),false,(470921/1000000)⟩, ⟨areaIndex (1,4,7),false,(114441/200000)⟩,
   ⟨areaIndex (1,2,5),true,(79979/250000)⟩, ⟨areaIndex (2,8,9),true,(63281/200000)⟩, ⟨areaIndex (2,5,7),true,(296387/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(342091/1000000)⟩, ⟨areaIndex (1,5,7),true,(192749/500000)⟩, ⟨areaIndex (1,3,4),true,(449549/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[180, 49, 19, 223, 216, 189, 2],⟨areaIndex (7,8,9),true,(104383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[180, 31, 56, 224, 23, 212, 11],⟨areaIndex (1,7,8),true,(76811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[179, 203, 213, 37, 48, 27, 225],⟨areaIndex (0,7,8),true,(1719/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 21, 1, 211, 231, 225, 42],⟨areaIndex (0,5,8),true,(131351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[9, 22, 2, 212, 214, 194, 193],⟨areaIndex (3,8,9),true,(126329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[133, 191, 3, 37, 16, 196, 8],⟨areaIndex (3,4,8),true,(167567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[134, 192, 4, 38, 51, 37, 8],⟨areaIndex (4,8,9),true,(13227/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[137, 30, 15, 208, 19, 13],⟨areaIndex (1,2,7),true,(2146/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[138, 31, 16, 209, 207, 50],⟨areaIndex (2,7,9),true,(102553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[13, 195, 36, 203, 51, 9],⟨areaIndex (5,8,9),true,(43839/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[178, 10, 1, 18, 241, 238, 27],⟨areaIndex (0,1,7),true,(49711/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[179, 1, 18, 205, 242, 239, 28],⟨areaIndex (0,1,8),true,(126211/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(126211/1000000)⟩, ⟨areaIndex (0,1,7),true,(49711/250000)⟩, ⟨areaIndex (5,8,9),true,(43839/250000)⟩,
   ⟨areaIndex (2,7,9),true,(102553/1000000)⟩, ⟨areaIndex (1,2,7),true,(2146/15625)⟩, ⟨areaIndex (4,8,9),true,(13227/62500)⟩,
   ⟨areaIndex (3,4,8),true,(167567/1000000)⟩, ⟨areaIndex (3,8,9),true,(126329/1000000)⟩, ⟨areaIndex (0,5,8),true,(131351/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(1719/15625)⟩, ⟨areaIndex (1,7,8),true,(76811/500000)⟩, ⟨areaIndex (7,8,9),true,(104383/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[30, 11],⟨areaIndex (1,4,9),true,(356883/500000)⟩⟩, .regular ⟨.polynomial 39,[199, 12],⟨areaIndex (1,5,9),true,(704233/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 200],⟨areaIndex (2,3,5),true,(742227/1000000)⟩⟩, .regular ⟨.polynomial 41,[201, 14],⟨areaIndex (2,5,9),true,(704233/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 232, 220],⟨areaIndex (0,1,9),true,(96211/250000)⟩⟩, .regular ⟨.polynomial 42,[36, 41, 10],⟨areaIndex (0,4,9),true,(21609/50000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 15, 204],⟨areaIndex (0,5,7),true,(334367/1000000)⟩⟩, .regular ⟨.polynomial 44,[15, 43, 9],⟨areaIndex (0,5,9),true,(428673/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 231, 221],⟨areaIndex (1,2,3),true,(20209/62500)⟩⟩, .regular ⟨.polynomial 60,[249, 8, 4, 230, 191],⟨areaIndex (0,1,4),true,(65987/500000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 30, 28, 223, 152],⟨areaIndex (1,2,7),true,(4327/31250)⟩⟩, .regular ⟨.polynomial 6,[224, 7, 222, 31, 153],⟨areaIndex (2,7,9),true,(102599/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(102599/1000000)⟩, ⟨areaIndex (1,2,7),true,(4327/31250)⟩, ⟨areaIndex (0,1,4),true,(65987/500000)⟩,
   ⟨areaIndex (1,2,3),true,(20209/62500)⟩, ⟨areaIndex (0,5,9),true,(428673/1000000)⟩, ⟨areaIndex (0,5,7),true,(334367/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(21609/50000)⟩, ⟨areaIndex (0,1,9),true,(96211/250000)⟩, ⟨areaIndex (2,5,9),true,(704233/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(742227/1000000)⟩, ⟨areaIndex (1,5,9),true,(704233/1000000)⟩, ⟨areaIndex (1,4,9),true,(356883/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 47,[252, 8, 4, 30, 194],⟨areaIndex (0,2,5),true,(106523/500000)⟩⟩, .regular ⟨.polynomial 48,[31, 15, 11, 219, 193],⟨areaIndex (1,5,8),true,(30083/200000)⟩⟩,
   .regular ⟨.polynomial 10,[224, 185, 10, 217, 156],⟨areaIndex (4,5,9),true,(53359/500000)⟩⟩, .regular ⟨.polynomial 49,[12, 213, 221, 50, 31],⟨areaIndex (3,5,8),true,(199949/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[222, 28, 12, 214, 32],⟨areaIndex (5,8,9),true,(35089/200000)⟩⟩, .regular ⟨.polynomial 11,[12, 219, 11, 239, 200],⟨areaIndex (0,3,9),true,(180719/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[38, 253, 216, 46, 224, 56, 209],⟨areaIndex (2,7,8),true,(28601/250000)⟩⟩, .regular ⟨.polynomial 17,[243, 247, 190, 20, 241, 12, 201],⟨areaIndex (0,3,7),true,(48677/250000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 28, 17, 20, 38, 255, 206],⟨areaIndex (0,2,8),true,(167761/1000000)⟩⟩, .regular ⟨.polynomial 18,[223, 21, 20, 256, 243, 52, 208],⟨areaIndex (0,8,9),true,(62011/500000)⟩⟩,
   .regular ⟨.polynomial 51,[19, 250, 42, 4, 235, 14, 215],⟨areaIndex (3,5,7),true,(275147/1000000)⟩⟩, .regular ⟨.polynomial 52,[239, 10, 251, 41, 18, 43, 203],⟨areaIndex (0,1,7),true,(40483/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(40483/200000)⟩, ⟨areaIndex (3,5,7),true,(275147/1000000)⟩, ⟨areaIndex (0,8,9),true,(62011/500000)⟩,
   ⟨areaIndex (0,2,8),true,(167761/1000000)⟩, ⟨areaIndex (0,3,7),true,(48677/250000)⟩, ⟨areaIndex (2,7,8),true,(28601/250000)⟩,
   ⟨areaIndex (0,3,9),true,(180719/1000000)⟩, ⟨areaIndex (5,8,9),true,(35089/200000)⟩, ⟨areaIndex (3,5,8),true,(199949/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(53359/500000)⟩, ⟨areaIndex (1,5,8),true,(30083/200000)⟩, ⟨areaIndex (0,2,5),true,(106523/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 53,[264, 12, 16, 13, 19, 44, 206],⟨areaIndex (0,2,7),true,(96181/500000)⟩⟩, .regular ⟨.polynomial 54,[265, 32, 23, 260, 20, 9, 215],⟨areaIndex (1,3,8),true,(98877/500000)⟩⟩,
   .regular ⟨.polynomial 55,[266, 31, 18, 246, 21, 226, 208],⟨areaIndex (0,4,8),true,(50119/500000)⟩⟩, .regular ⟨.polynomial 56,[248, 38, 12, 37, 26, 225, 209],⟨areaIndex (4,7,8),true,(51947/500000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 256, 244],⟨areaIndex (0,1,9),true,(77683/200000)⟩⟩, .regular ⟨.polynomial 57,[4, 9, 242],⟨areaIndex (0,2,3),true,(48007/100000)⟩⟩,
   .regular ⟨.polynomial 24,[265, 3, 36],⟨areaIndex (0,3,4),true,(72161/200000)⟩⟩, .regular ⟨.polynomial 58,[4, 9, 36],⟨areaIndex (0,4,9),true,(108973/250000)⟩⟩,
   .regular ⟨.polynomial 26,[40, 10, 15],⟨areaIndex (0,5,9),true,(215409/500000)⟩⟩, .regular ⟨.polynomial 27,[22, 256, 246],⟨areaIndex (1,2,3),true,(20279/62500)⟩⟩,
   .regular ⟨.polynomial 59,[8, 254, 40],⟨areaIndex (1,3,4),true,(458321/1000000)⟩⟩, .regular ⟨.polynomial 29,[21, 45, 233],⟨areaIndex (1,5,7),true,(397037/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(397037/1000000)⟩, ⟨areaIndex (1,3,4),true,(458321/1000000)⟩, ⟨areaIndex (1,2,3),true,(20279/62500)⟩,
   ⟨areaIndex (0,5,9),true,(215409/500000)⟩, ⟨areaIndex (0,4,9),true,(108973/250000)⟩, ⟨areaIndex (0,3,4),true,(72161/200000)⟩,
   ⟨areaIndex (0,2,3),true,(48007/100000)⟩, ⟨areaIndex (0,1,9),true,(77683/200000)⟩, ⟨areaIndex (4,7,8),true,(51947/500000)⟩,
   ⟨areaIndex (0,4,8),true,(50119/500000)⟩, ⟨areaIndex (1,3,8),true,(98877/500000)⟩, ⟨areaIndex (0,2,7),true,(96181/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 30,[249, 17, 49],⟨areaIndex (2,3,8),true,(349781/1000000)⟩⟩, .regular ⟨.polynomial 32,[243, 18, 235],⟨areaIndex (2,5,7),true,(75101/250000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 26, 49],⟨areaIndex (2,8,9),true,(160693/500000)⟩⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(20279/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[235, 256, 268, 16, 30, 223],⟨areaIndex (1,4,7),false,(571967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[236, 257, 269, 17, 28, 1, 221],⟨areaIndex (2,5,7),false,(23457/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[237, 258, 270, 18, 11, 7, 244],⟨areaIndex (3,4,7),true,(1927/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[238, 259, 271, 19, 11, 42],⟨areaIndex (4,7,9),true,(2263/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[237, 32, 272, 19, 279, 7, 51],⟨areaIndex (3,7,8),true,(9019/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[238, 33, 273, 20, 12, 41],⟨areaIndex (5,7,9),true,(185787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[238, 52, 19, 281, 274, 247, 2],⟨areaIndex (7,8,9),true,(52297/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[238, 31, 55, 282, 23, 270, 11],⟨areaIndex (1,7,8),true,(78661/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(78661/500000)⟩, ⟨areaIndex (7,8,9),true,(52297/500000)⟩, ⟨areaIndex (5,7,9),true,(185787/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(9019/62500)⟩, ⟨areaIndex (4,7,9),true,(2263/12500)⟩, ⟨areaIndex (3,4,7),true,(1927/10000)⟩,
   ⟨areaIndex (2,5,7),false,(23457/50000)⟩, ⟨areaIndex (1,4,7),false,(571967/1000000)⟩, ⟨areaIndex (1,2,5),true,(20279/62500)⟩,
   ⟨areaIndex (2,8,9),true,(160693/500000)⟩, ⟨areaIndex (2,5,7),true,(75101/250000)⟩, ⟨areaIndex (2,3,8),true,(349781/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[237, 261, 271, 37, 48, 27, 283],⟨areaIndex (0,7,8),true,(111041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 21, 1, 269, 289, 283, 42],⟨areaIndex (0,5,8),true,(26449/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[9, 22, 2, 270, 272, 252, 251],⟨areaIndex (3,8,9),true,(25357/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[191, 249, 3, 37, 16, 254, 8],⟨areaIndex (3,4,8),true,(84943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[192, 250, 4, 38, 51, 37, 8],⟨areaIndex (4,8,9),true,(212907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[195, 30, 15, 266, 19, 13],⟨areaIndex (1,2,7),true,(140733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[196, 31, 16, 267, 265, 50],⟨areaIndex (2,7,9),true,(103011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[13, 253, 36, 261, 51, 9],⟨areaIndex (5,8,9),true,(176433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[236, 10, 1, 18, 299, 296, 27],⟨areaIndex (0,1,7),true,(202779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[237, 1, 18, 263, 300, 297, 28],⟨areaIndex (0,1,8),true,(63493/500000)⟩⟩,
   .regular ⟨.polynomial 38,[30, 11],⟨areaIndex (1,4,9),true,(357669/500000)⟩⟩, .regular ⟨.polynomial 39,[257, 12],⟨areaIndex (1,5,9),true,(176111/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(176111/250000)⟩, ⟨areaIndex (1,4,9),true,(357669/500000)⟩, ⟨areaIndex (0,1,8),true,(63493/500000)⟩,
   ⟨areaIndex (0,1,7),true,(202779/1000000)⟩, ⟨areaIndex (5,8,9),true,(176433/1000000)⟩, ⟨areaIndex (2,7,9),true,(103011/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(140733/1000000)⟩, ⟨areaIndex (4,8,9),true,(212907/1000000)⟩, ⟨areaIndex (3,4,8),true,(84943/500000)⟩,
   ⟨areaIndex (3,8,9),true,(25357/200000)⟩, ⟨areaIndex (0,5,8),true,(26449/200000)⟩, ⟨areaIndex (0,7,8),true,(111041/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 40,[15, 258],⟨areaIndex (2,3,5),true,(372077/500000)⟩⟩, .regular ⟨.polynomial 41,[259, 14],⟨areaIndex (2,5,9),true,(176111/250000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 290, 278],⟨areaIndex (0,1,9),true,(388779/1000000)⟩⟩, .regular ⟨.polynomial 42,[36, 41, 10],⟨areaIndex (0,4,9),true,(437167/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 15, 262],⟨areaIndex (0,5,7),true,(168143/500000)⟩⟩, .regular ⟨.polynomial 44,[15, 43, 9],⟨areaIndex (0,5,9),true,(4327/10000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 289, 279],⟨areaIndex (1,2,3),true,(326733/1000000)⟩⟩, .regular ⟨.polynomial 60,[307, 8, 4, 288, 249],⟨areaIndex (0,1,4),true,(33191/250000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 30, 28, 281, 210],⟨areaIndex (1,2,7),true,(28297/200000)⟩⟩, .regular ⟨.polynomial 6,[282, 7, 280, 31, 211],⟨areaIndex (2,7,9),true,(12879/125000)⟩⟩,
   .regular ⟨.polynomial 47,[310, 8, 4, 30, 252],⟨areaIndex (0,2,5),true,(21649/100000)⟩⟩, .regular ⟨.polynomial 48,[31, 15, 11, 277, 251],⟨areaIndex (1,5,8),true,(75929/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(75929/500000)⟩, ⟨areaIndex (0,2,5),true,(21649/100000)⟩, ⟨areaIndex (2,7,9),true,(12879/125000)⟩,
   ⟨areaIndex (1,2,7),true,(28297/200000)⟩, ⟨areaIndex (0,1,4),true,(33191/250000)⟩, ⟨areaIndex (1,2,3),true,(326733/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(4327/10000)⟩, ⟨areaIndex (0,5,7),true,(168143/500000)⟩, ⟨areaIndex (0,4,9),true,(437167/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(388779/1000000)⟩, ⟨areaIndex (2,5,9),true,(176111/250000)⟩, ⟨areaIndex (2,3,5),true,(372077/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 10,[282, 243, 10, 275, 214],⟨areaIndex (4,5,9),true,(5337/50000)⟩⟩, .regular ⟨.polynomial 49,[12, 271, 279, 50, 31],⟨areaIndex (3,5,8),true,(202061/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[280, 28, 12, 272, 32],⟨areaIndex (5,8,9),true,(7059/40000)⟩⟩, .regular ⟨.polynomial 11,[12, 277, 11, 297, 258],⟨areaIndex (0,3,9),true,(731/4000)⟩⟩,
   .regular ⟨.polynomial 16,[38, 311, 274, 46, 282, 56, 267],⟨areaIndex (2,7,8),true,(58157/500000)⟩⟩, .regular ⟨.polynomial 17,[301, 305, 248, 20, 299, 12, 259],⟨areaIndex (0,3,7),true,(39147/200000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 28, 17, 20, 38, 313, 264],⟨areaIndex (0,2,8),true,(42441/250000)⟩⟩, .regular ⟨.polynomial 18,[281, 21, 20, 314, 301, 52, 266],⟨areaIndex (0,8,9),true,(124821/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[19, 308, 42, 4, 293, 14, 273],⟨areaIndex (3,5,7),true,(69587/250000)⟩⟩, .regular ⟨.polynomial 52,[297, 10, 309, 41, 18, 43, 261],⟨areaIndex (0,1,7),true,(206709/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[322, 12, 16, 13, 19, 44, 264],⟨areaIndex (0,2,7),true,(197233/1000000)⟩⟩, .regular ⟨.polynomial 54,[323, 32, 23, 318, 20, 9, 273],⟨areaIndex (1,3,8),true,(24987/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(24987/125000)⟩, ⟨areaIndex (0,2,7),true,(197233/1000000)⟩, ⟨areaIndex (0,1,7),true,(206709/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(69587/250000)⟩, ⟨areaIndex (0,8,9),true,(124821/1000000)⟩, ⟨areaIndex (0,2,8),true,(42441/250000)⟩,
   ⟨areaIndex (0,3,7),true,(39147/200000)⟩, ⟨areaIndex (2,7,8),true,(58157/500000)⟩, ⟨areaIndex (0,3,9),true,(731/4000)⟩,
   ⟨areaIndex (5,8,9),true,(7059/40000)⟩, ⟨areaIndex (3,5,8),true,(202061/1000000)⟩, ⟨areaIndex (4,5,9),true,(5337/50000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 55,[324, 31, 18, 304, 21, 284, 266],⟨areaIndex (0,4,8),true,(101141/1000000)⟩⟩, .regular ⟨.polynomial 56,[306, 38, 12, 37, 26, 283, 267],⟨areaIndex (4,7,8),true,(104501/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 314, 302],⟨areaIndex (0,1,9),true,(392709/1000000)⟩⟩, .regular ⟨.polynomial 57,[4, 9, 300],⟨areaIndex (0,2,3),true,(30373/62500)⟩⟩,
   .regular ⟨.polynomial 24,[323, 3, 36],⟨areaIndex (0,3,4),true,(364027/1000000)⟩⟩, .regular ⟨.polynomial 58,[4, 9, 36],⟨areaIndex (0,4,9),true,(438869/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[40, 10, 15],⟨areaIndex (0,5,9),true,(433541/1000000)⟩⟩, .regular ⟨.polynomial 27,[22, 314, 304],⟨areaIndex (1,2,3),true,(65497/200000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 312, 40],⟨areaIndex (1,3,4),true,(231391/500000)⟩⟩, .regular ⟨.polynomial 29,[21, 45, 291],⟨areaIndex (1,5,7),true,(20109/50000)⟩⟩,
   .regular ⟨.polynomial 30,[307, 17, 49],⟨areaIndex (2,3,8),true,(176809/500000)⟩⟩, .regular ⟨.polynomial 32,[301, 18, 293],⟨areaIndex (2,5,7),true,(151157/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(151157/500000)⟩, ⟨areaIndex (2,3,8),true,(176809/500000)⟩, ⟨areaIndex (1,5,7),true,(20109/50000)⟩,
   ⟨areaIndex (1,3,4),true,(231391/500000)⟩, ⟨areaIndex (1,2,3),true,(65497/200000)⟩, ⟨areaIndex (0,5,9),true,(433541/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(438869/1000000)⟩, ⟨areaIndex (0,3,4),true,(364027/1000000)⟩, ⟨areaIndex (0,2,3),true,(30373/62500)⟩,
   ⟨areaIndex (0,1,9),true,(392709/1000000)⟩, ⟨areaIndex (4,7,8),true,(104501/1000000)⟩, ⟨areaIndex (0,4,8),true,(101141/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 34,[19, 26, 49],⟨areaIndex (2,8,9),true,(16197/50000)⟩⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(65497/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[293, 314, 326, 16, 30, 281],⟨areaIndex (1,4,7),false,(285921/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[294, 315, 327, 17, 28, 1, 279],⟨areaIndex (2,5,7),false,(234061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[295, 316, 328, 18, 11, 7, 302],⟨areaIndex (3,4,7),true,(19391/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[296, 317, 329, 19, 11, 42],⟨areaIndex (4,7,9),true,(45439/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[295, 32, 330, 19, 337, 7, 51],⟨areaIndex (3,7,8),true,(18167/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[296, 33, 331, 20, 12, 41],⟨areaIndex (5,7,9),true,(186611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[296, 52, 19, 339, 332, 305, 2],⟨areaIndex (7,8,9),true,(6543/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[296, 31, 55, 340, 23, 328, 11],⟨areaIndex (1,7,8),true,(31869/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[295, 319, 329, 37, 48, 27, 341],⟨areaIndex (0,7,8),true,(22301/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 21, 1, 327, 347, 341, 42],⟨areaIndex (0,5,8),true,(66283/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(66283/500000)⟩, ⟨areaIndex (0,7,8),true,(22301/200000)⟩, ⟨areaIndex (1,7,8),true,(31869/200000)⟩,
   ⟨areaIndex (7,8,9),true,(6543/62500)⟩, ⟨areaIndex (5,7,9),true,(186611/1000000)⟩, ⟨areaIndex (3,7,8),true,(18167/125000)⟩,
   ⟨areaIndex (4,7,9),true,(45439/250000)⟩, ⟨areaIndex (3,4,7),true,(19391/100000)⟩, ⟨areaIndex (2,5,7),false,(234061/500000)⟩,
   ⟨areaIndex (1,4,7),false,(285921/500000)⟩, ⟨areaIndex (1,2,5),true,(65497/200000)⟩, ⟨areaIndex (2,8,9),true,(16197/50000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[9, 22, 2, 328, 330, 310, 309],⟨areaIndex (3,8,9),true,(12699/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[249, 307, 3, 37, 16, 312, 8],⟨areaIndex (3,4,8),true,(42763/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[250, 308, 4, 38, 51, 37, 8],⟨areaIndex (4,8,9),true,(213489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[253, 30, 15, 324, 19, 13],⟨areaIndex (1,2,7),true,(142733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[12, 310, 35, 318, 50, 8],⟨areaIndex (5,8,9),true,(88511/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[293, 0, 16, 319, 356, 353, 26],⟨areaIndex (0,1,8),true,(3187/25000)⟩⟩,
   .regular ⟨.polynomial 38,[28, 9],⟨areaIndex (1,4,9),true,(716039/1000000)⟩⟩, .regular ⟨.polynomial 39,[313, 10],⟨areaIndex (1,5,9),true,(352269/500000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 314],⟨areaIndex (2,3,5),true,(372593/500000)⟩⟩, .regular ⟨.polynomial 41,[315, 12],⟨areaIndex (2,5,9),true,(352269/500000)⟩⟩,
   .regular ⟨.polynomial 42,[33, 38, 7],⟨areaIndex (0,4,9),true,(439451/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 12, 317],⟨areaIndex (0,5,7),true,(337071/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(337071/1000000)⟩, ⟨areaIndex (0,4,9),true,(439451/1000000)⟩, ⟨areaIndex (2,5,9),true,(352269/500000)⟩,
   ⟨areaIndex (2,3,5),true,(372593/500000)⟩, ⟨areaIndex (1,5,9),true,(352269/500000)⟩, ⟨areaIndex (1,4,9),true,(716039/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(3187/25000)⟩, ⟨areaIndex (5,8,9),true,(88511/500000)⟩, ⟨areaIndex (1,2,7),true,(142733/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(213489/1000000)⟩, ⟨areaIndex (3,4,8),true,(42763/250000)⟩, ⟨areaIndex (3,8,9),true,(12699/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 44,[12, 40, 7],⟨areaIndex (0,5,9),true,(434409/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 344, 334],⟨areaIndex (1,2,3),true,(328733/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[362, 7, 35, 343, 304],⟨areaIndex (0,1,4),true,(133467/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 27, 25, 336, 265],⟨areaIndex (1,2,7),true,(143149/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[337, 6, 335, 28, 266],⟨areaIndex (2,7,9),true,(51619/500000)⟩⟩, .regular ⟨.polynomial 47,[365, 7, 4, 27, 307],⟨areaIndex (0,2,5),true,(109231/500000)⟩⟩,
   .regular ⟨.polynomial 48,[28, 13, 10, 332, 306],⟨areaIndex (1,5,8),true,(152767/1000000)⟩⟩, .regular ⟨.polynomial 10,[337, 298, 9, 330, 269],⟨areaIndex (4,5,9),true,(106749/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 326, 334, 47, 28],⟨areaIndex (3,5,8),true,(203341/1000000)⟩⟩, .regular ⟨.polynomial 61,[335, 25, 11, 327, 29],⟨areaIndex (5,8,9),true,(177041/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[43, 332, 11, 352, 313],⟨areaIndex (0,3,9),true,(183909/1000000)⟩⟩, .regular ⟨.polynomial 16,[35, 366, 329, 43, 337, 53, 322],⟨areaIndex (2,7,8),true,(14671/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(14671/125000)⟩, ⟨areaIndex (0,3,9),true,(183909/1000000)⟩, ⟨areaIndex (5,8,9),true,(177041/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(203341/1000000)⟩, ⟨areaIndex (4,5,9),true,(106749/1000000)⟩, ⟨areaIndex (1,5,8),true,(152767/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(109231/500000)⟩, ⟨areaIndex (2,7,9),true,(51619/500000)⟩, ⟨areaIndex (1,2,7),true,(143149/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(133467/1000000)⟩, ⟨areaIndex (1,2,3),true,(328733/1000000)⟩, ⟨areaIndex (0,5,9),true,(434409/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 17,[356, 360, 303, 50, 354, 12, 314],⟨areaIndex (0,3,7),true,(49107/250000)⟩⟩, .regular ⟨.polynomial 50,[11, 25, 16, 19, 35, 368, 319],⟨areaIndex (0,2,8),true,(170927/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[336, 20, 19, 369, 356, 49, 321],⟨areaIndex (0,8,9),true,(125247/1000000)⟩⟩, .regular ⟨.polynomial 51,[18, 363, 39, 4, 348, 14, 328],⟨areaIndex (3,5,7),true,(69991/250000)⟩⟩,
   .regular ⟨.polynomial 52,[352, 10, 364, 38, 49, 40, 316],⟨areaIndex (0,1,7),true,(26209/125000)⟩⟩, .regular ⟨.polynomial 53,[377, 12, 16, 13, 50, 41, 319],⟨areaIndex (0,2,7),true,(200297/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[378, 29, 22, 373, 51, 9, 328],⟨areaIndex (1,3,8),true,(40319/200000)⟩⟩, .regular ⟨.polynomial 55,[379, 28, 18, 359, 52, 339, 321],⟨areaIndex (0,4,8),true,(101749/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[361, 35, 12, 34, 25, 338, 322],⟨areaIndex (4,7,8),true,(104813/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 369, 357],⟨areaIndex (0,1,9),true,(49459/125000)⟩⟩,
   .regular ⟨.polynomial 57,[4, 9, 355],⟨areaIndex (0,2,3),true,(19589/40000)⟩⟩, .regular ⟨.polynomial 24,[378, 3, 33],⟨areaIndex (0,3,4),true,(365801/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(365801/1000000)⟩, ⟨areaIndex (0,2,3),true,(19589/40000)⟩, ⟨areaIndex (0,1,9),true,(49459/125000)⟩,
   ⟨areaIndex (4,7,8),true,(104813/1000000)⟩, ⟨areaIndex (0,4,8),true,(101749/1000000)⟩, ⟨areaIndex (1,3,8),true,(40319/200000)⟩,
   ⟨areaIndex (0,2,7),true,(200297/1000000)⟩, ⟨areaIndex (0,1,7),true,(26209/125000)⟩, ⟨areaIndex (3,5,7),true,(69991/250000)⟩,
   ⟨areaIndex (0,8,9),true,(125247/1000000)⟩, ⟨areaIndex (0,2,8),true,(170927/1000000)⟩, ⟨areaIndex (0,3,7),true,(49107/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 58,[4, 9, 33],⟨areaIndex (0,4,9),true,(88097/200000)⟩⟩, .regular ⟨.polynomial 26,[37, 10, 15],⟨areaIndex (0,5,9),true,(217427/500000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 369, 359],⟨areaIndex (1,2,3),true,(329149/1000000)⟩⟩, .regular ⟨.polynomial 59,[8, 367, 37],⟨areaIndex (1,3,4),true,(465647/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[21, 42, 346],⟨areaIndex (1,5,7),true,(50639/125000)⟩⟩, .regular ⟨.polynomial 30,[362, 17, 46],⟨areaIndex (2,3,8),true,(44463/125000)⟩⟩,
   .regular ⟨.polynomial 32,[356, 18, 348],⟨areaIndex (2,5,7),true,(37921/125000)⟩⟩, .regular ⟨.polynomial 34,[19, 26, 46],⟨areaIndex (2,8,9),true,(162647/500000)⟩⟩,
   .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(329149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[348, 369, 381, 16, 30, 336],⟨areaIndex (1,4,7),false,(571731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[349, 370, 382, 17, 28, 1, 334],⟨areaIndex (2,5,7),false,(9351/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[350, 371, 383, 18, 11, 7, 357],⟨areaIndex (3,4,7),true,(2433/12500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(2433/12500)⟩, ⟨areaIndex (2,5,7),false,(9351/20000)⟩, ⟨areaIndex (1,4,7),false,(571731/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(329149/1000000)⟩, ⟨areaIndex (2,8,9),true,(162647/500000)⟩, ⟨areaIndex (2,5,7),true,(37921/125000)⟩,
   ⟨areaIndex (2,3,8),true,(44463/125000)⟩, ⟨areaIndex (1,5,7),true,(50639/125000)⟩, ⟨areaIndex (1,3,4),true,(465647/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(329149/1000000)⟩, ⟨areaIndex (0,5,9),true,(217427/500000)⟩, ⟨areaIndex (0,4,9),true,(88097/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[351, 372, 384, 19, 11, 41],⟨areaIndex (4,7,9),true,(182121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[350, 32, 385, 19, 392, 7, 48],⟨areaIndex (3,7,8),true,(145909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[351, 33, 386, 20, 12, 40],⟨areaIndex (5,7,9),true,(187007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[351, 49, 19, 394, 387, 360, 2],⟨areaIndex (7,8,9),true,(3273/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[351, 31, 52, 395, 23, 383, 11],⟨areaIndex (1,7,8),true,(80327/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[350, 374, 384, 37, 47, 27, 396],⟨areaIndex (0,7,8),true,(55891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 21, 1, 382, 402, 396, 42],⟨areaIndex (0,5,8),true,(132701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[9, 22, 2, 383, 385, 365, 364],⟨areaIndex (3,8,9),true,(63549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[304, 362, 3, 37, 16, 367, 8],⟨areaIndex (3,4,8),true,(17179/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[305, 363, 4, 38, 50, 37, 8],⟨areaIndex (4,8,9),true,(213791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[308, 30, 15, 379, 19, 13],⟨areaIndex (1,2,7),true,(143841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[12, 365, 35, 373, 49, 8],⟨areaIndex (5,8,9),true,(22167/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(22167/125000)⟩, ⟨areaIndex (1,2,7),true,(143841/1000000)⟩, ⟨areaIndex (4,8,9),true,(213791/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(17179/100000)⟩, ⟨areaIndex (3,8,9),true,(63549/500000)⟩, ⟨areaIndex (0,5,8),true,(132701/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(55891/500000)⟩, ⟨areaIndex (1,7,8),true,(80327/500000)⟩, ⟨areaIndex (7,8,9),true,(3273/31250)⟩,
   ⟨areaIndex (5,7,9),true,(187007/1000000)⟩, ⟨areaIndex (3,7,8),true,(145909/1000000)⟩, ⟨areaIndex (4,7,9),true,(182121/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[348, 0, 16, 374, 411, 408, 26],⟨areaIndex (0,1,8),true,(6391/50000)⟩⟩, .regular ⟨.polynomial 38,[28, 9],⟨areaIndex (1,4,9),true,(716399/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[368, 10],⟨areaIndex (1,5,9),true,(352293/500000)⟩⟩, .regular ⟨.polynomial 40,[13, 369],⟨areaIndex (2,3,5),true,(745759/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[370, 12],⟨areaIndex (2,5,9),true,(352293/500000)⟩⟩, .regular ⟨.polynomial 42,[33, 38, 7],⟨areaIndex (0,4,9),true,(440787/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 12, 372],⟨areaIndex (0,5,7),true,(337483/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 40, 7],⟨areaIndex (0,5,9),true,(108821/250000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 399, 389],⟨areaIndex (1,2,3),true,(329841/1000000)⟩⟩, .regular ⟨.polynomial 60,[417, 7, 35, 398, 359],⟨areaIndex (0,1,4),true,(133981/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 27, 25, 391, 320],⟨areaIndex (1,2,7),true,(18009/125000)⟩⟩, .regular ⟨.polynomial 6,[392, 6, 390, 28, 321],⟨areaIndex (2,7,9),true,(103351/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(103351/1000000)⟩, ⟨areaIndex (1,2,7),true,(18009/125000)⟩, ⟨areaIndex (0,1,4),true,(133981/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(329841/1000000)⟩, ⟨areaIndex (0,5,9),true,(108821/250000)⟩, ⟨areaIndex (0,5,7),true,(337483/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(440787/1000000)⟩, ⟨areaIndex (2,5,9),true,(352293/500000)⟩, ⟨areaIndex (2,3,5),true,(745759/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(352293/500000)⟩, ⟨areaIndex (1,4,9),true,(716399/1000000)⟩, ⟨areaIndex (0,1,8),true,(6391/50000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 47,[420, 7, 4, 27, 362],⟨areaIndex (0,2,5),true,(219529/1000000)⟩⟩, .regular ⟨.polynomial 48,[28, 13, 10, 387, 361],⟨areaIndex (1,5,8),true,(30653/200000)⟩⟩,
   .regular ⟨.polynomial 10,[392, 353, 9, 385, 324],⟨areaIndex (4,5,9),true,(53377/500000)⟩⟩, .regular ⟨.polynomial 49,[11, 381, 389, 47, 28],⟨areaIndex (3,5,8),true,(8161/40000)⟩⟩,
   .regular ⟨.polynomial 61,[390, 25, 11, 382, 29],⟨areaIndex (5,8,9),true,(88673/500000)⟩⟩, .regular ⟨.polynomial 11,[43, 387, 11, 407, 368],⟨areaIndex (0,3,9),true,(92329/500000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 421, 384, 43, 392, 53, 377],⟨areaIndex (2,7,8),true,(4721/40000)⟩⟩, .regular ⟨.polynomial 17,[411, 415, 358, 50, 409, 12, 369],⟨areaIndex (0,3,7),true,(196899/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 25, 16, 19, 35, 423, 374],⟨areaIndex (0,2,8),true,(171607/1000000)⟩⟩, .regular ⟨.polynomial 18,[391, 20, 19, 424, 411, 49, 376],⟨areaIndex (0,8,9),true,(62761/500000)⟩⟩,
   .regular ⟨.polynomial 51,[18, 418, 39, 4, 403, 14, 383],⟨areaIndex (3,5,7),true,(56181/200000)⟩⟩, .regular ⟨.polynomial 52,[407, 10, 419, 38, 49, 40, 371],⟨areaIndex (0,1,7),true,(21161/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(21161/100000)⟩, ⟨areaIndex (3,5,7),true,(56181/200000)⟩, ⟨areaIndex (0,8,9),true,(62761/500000)⟩,
   ⟨areaIndex (0,2,8),true,(171607/1000000)⟩, ⟨areaIndex (0,3,7),true,(196899/1000000)⟩, ⟨areaIndex (2,7,8),true,(4721/40000)⟩,
   ⟨areaIndex (0,3,9),true,(92329/500000)⟩, ⟨areaIndex (5,8,9),true,(88673/500000)⟩, ⟨areaIndex (3,5,8),true,(8161/40000)⟩,
   ⟨areaIndex (4,5,9),true,(53377/500000)⟩, ⟨areaIndex (1,5,8),true,(30653/200000)⟩, ⟨areaIndex (0,2,5),true,(219529/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 53,[432, 12, 16, 13, 50, 41, 374],⟨areaIndex (0,2,7),true,(202243/1000000)⟩⟩, .regular ⟨.polynomial 54,[433, 29, 22, 428, 51, 9, 383],⟨areaIndex (1,3,8),true,(202733/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[434, 28, 18, 414, 52, 394, 376],⟨areaIndex (0,4,8),true,(51077/500000)⟩⟩, .regular ⟨.polynomial 56,[416, 35, 12, 34, 25, 393, 377],⟨areaIndex (4,7,8),true,(26251/250000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 424, 412],⟨areaIndex (0,1,9),true,(39761/100000)⟩⟩, .regular ⟨.polynomial 57,[4, 9, 410],⟨areaIndex (0,2,3),true,(246071/500000)⟩⟩,
   .regular ⟨.polynomial 24,[433, 3, 33],⟨areaIndex (0,3,4),true,(11467/31250)⟩⟩, .regular ⟨.polynomial 58,[4, 9, 33],⟨areaIndex (0,4,9),true,(441467/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[37, 10, 15],⟨areaIndex (0,5,9),true,(435569/1000000)⟩⟩, .regular ⟨.polynomial 27,[22, 424, 414],⟨areaIndex (1,2,3),true,(41259/125000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 422, 37],⟨areaIndex (1,3,4),true,(467523/1000000)⟩⟩, .regular ⟨.polynomial 29,[21, 42, 401],⟨areaIndex (1,5,7),true,(406919/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(406919/1000000)⟩, ⟨areaIndex (1,3,4),true,(467523/1000000)⟩, ⟨areaIndex (1,2,3),true,(41259/125000)⟩,
   ⟨areaIndex (0,5,9),true,(435569/1000000)⟩, ⟨areaIndex (0,4,9),true,(441467/1000000)⟩, ⟨areaIndex (0,3,4),true,(11467/31250)⟩,
   ⟨areaIndex (0,2,3),true,(246071/500000)⟩, ⟨areaIndex (0,1,9),true,(39761/100000)⟩, ⟨areaIndex (4,7,8),true,(26251/250000)⟩,
   ⟨areaIndex (0,4,8),true,(51077/500000)⟩, ⟨areaIndex (1,3,8),true,(202733/1000000)⟩, ⟨areaIndex (0,2,7),true,(202243/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 30,[417, 17, 46],⟨areaIndex (2,3,8),true,(178467/500000)⟩⟩, .regular ⟨.polynomial 32,[411, 18, 403],⟨areaIndex (2,5,7),true,(12161/40000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 26, 46],⟨areaIndex (2,8,9),true,(10191/31250)⟩⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(41259/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[403, 424, 436, 16, 30, 391],⟨areaIndex (1,4,7),false,(11433/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[404, 425, 437, 17, 28, 1, 389],⟨areaIndex (2,5,7),false,(116809/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[405, 426, 438, 18, 11, 7, 412],⟨areaIndex (3,4,7),true,(48779/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[406, 427, 439, 19, 11, 41],⟨areaIndex (4,7,9),true,(45583/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[405, 32, 440, 19, 447, 7, 48],⟨areaIndex (3,7,8),true,(36563/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[406, 33, 441, 20, 12, 40],⟨areaIndex (5,7,9),true,(187223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[406, 49, 19, 449, 442, 415, 2],⟨areaIndex (7,8,9),true,(26191/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[406, 31, 52, 450, 23, 438, 11],⟨areaIndex (1,7,8),true,(161479/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(161479/1000000)⟩, ⟨areaIndex (7,8,9),true,(26191/250000)⟩, ⟨areaIndex (5,7,9),true,(187223/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(36563/250000)⟩, ⟨areaIndex (4,7,9),true,(45583/250000)⟩, ⟨areaIndex (3,4,7),true,(48779/250000)⟩,
   ⟨areaIndex (2,5,7),false,(116809/250000)⟩, ⟨areaIndex (1,4,7),false,(11433/20000)⟩, ⟨areaIndex (1,2,5),true,(41259/125000)⟩,
   ⟨areaIndex (2,8,9),true,(10191/31250)⟩, ⟨areaIndex (2,5,7),true,(12161/40000)⟩, ⟨areaIndex (2,3,8),true,(178467/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[405, 429, 439, 37, 47, 27, 451],⟨areaIndex (0,7,8),true,(6997/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 21, 1, 437, 457, 451, 42],⟨areaIndex (0,5,8),true,(66387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[9, 22, 2, 438, 440, 420, 419],⟨areaIndex (3,8,9),true,(25433/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[359, 417, 3, 37, 16, 422, 8],⟨areaIndex (3,4,8),true,(172257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[360, 418, 4, 38, 50, 37, 8],⟨areaIndex (4,8,9),true,(213957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[363, 30, 15, 434, 19, 13],⟨areaIndex (1,2,7),true,(144483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[12, 420, 35, 428, 49, 8],⟨areaIndex (5,8,9),true,(44377/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[403, 0, 16, 429, 466, 463, 26],⟨areaIndex (0,1,8),true,(128043/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[28, 9],⟨areaIndex (1,4,9),true,(358309/500000)⟩⟩, .regular ⟨.polynomial 39,[423, 10],⟨areaIndex (1,5,9),true,(352307/500000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 424],⟨areaIndex (2,3,5),true,(373051/500000)⟩⟩, .regular ⟨.polynomial 41,[425, 12],⟨areaIndex (2,5,9),true,(352307/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(352307/500000)⟩, ⟨areaIndex (2,3,5),true,(373051/500000)⟩, ⟨areaIndex (1,5,9),true,(352307/500000)⟩,
   ⟨areaIndex (1,4,9),true,(358309/500000)⟩, ⟨areaIndex (0,1,8),true,(128043/1000000)⟩, ⟨areaIndex (5,8,9),true,(44377/250000)⟩,
   ⟨areaIndex (1,2,7),true,(144483/1000000)⟩, ⟨areaIndex (4,8,9),true,(213957/1000000)⟩, ⟨areaIndex (3,4,8),true,(172257/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(25433/200000)⟩, ⟨areaIndex (0,5,8),true,(66387/500000)⟩, ⟨areaIndex (0,7,8),true,(6997/62500)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 42,[33, 38, 7],⟨areaIndex (0,4,9),true,(441633/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 12, 427],⟨areaIndex (0,5,7),true,(168863/500000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 40, 7],⟨areaIndex (0,5,9),true,(108951/250000)⟩⟩, .regular ⟨.polynomial 45,[9, 454, 444],⟨areaIndex (1,2,3),true,(330483/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[472, 7, 35, 453, 414],⟨areaIndex (0,1,4),true,(33579/250000)⟩⟩, .regular ⟨.polynomial 5,[1, 27, 25, 446, 375],⟨areaIndex (1,2,7),true,(144621/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[447, 6, 445, 28, 376],⟨areaIndex (2,7,9),true,(103421/1000000)⟩⟩, .regular ⟨.polynomial 47,[475, 7, 4, 27, 417],⟨areaIndex (0,2,5),true,(44027/200000)⟩⟩,
   .regular ⟨.polynomial 48,[28, 13, 10, 442, 416],⟨areaIndex (1,5,8),true,(153541/1000000)⟩⟩, .regular ⟨.polynomial 10,[447, 408, 9, 440, 379],⟨areaIndex (4,5,9),true,(106757/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 436, 444, 47, 28],⟨areaIndex (3,5,8),true,(102209/500000)⟩⟩, .regular ⟨.polynomial 61,[445, 25, 11, 437, 29],⟨areaIndex (5,8,9),true,(177513/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(177513/1000000)⟩, ⟨areaIndex (3,5,8),true,(102209/500000)⟩, ⟨areaIndex (4,5,9),true,(106757/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(153541/1000000)⟩, ⟨areaIndex (0,2,5),true,(44027/200000)⟩, ⟨areaIndex (2,7,9),true,(103421/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(144621/1000000)⟩, ⟨areaIndex (0,1,4),true,(33579/250000)⟩, ⟨areaIndex (1,2,3),true,(330483/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(108951/250000)⟩, ⟨areaIndex (0,5,7),true,(168863/500000)⟩, ⟨areaIndex (0,4,9),true,(441633/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 11,[43, 442, 11, 462, 423],⟨areaIndex (0,3,9),true,(185139/1000000)⟩⟩, .regular ⟨.polynomial 16,[35, 476, 439, 43, 447, 53, 432],⟨areaIndex (2,7,8),true,(7403/62500)⟩⟩,
   .regular ⟨.polynomial 17,[466, 470, 413, 50, 464, 12, 424],⟨areaIndex (0,3,7),true,(197199/1000000)⟩⟩, .regular ⟨.polynomial 50,[11, 25, 16, 19, 35, 478, 429],⟨areaIndex (0,2,8),true,(172017/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[446, 20, 19, 479, 466, 49, 431],⟨areaIndex (0,8,9),true,(125703/1000000)⟩⟩, .regular ⟨.polynomial 51,[18, 473, 39, 4, 458, 14, 438],⟨areaIndex (3,5,7),true,(140747/500000)⟩⟩,
   .regular ⟨.polynomial 52,[462, 10, 474, 38, 49, 40, 426],⟨areaIndex (0,1,7),true,(53209/250000)⟩⟩, .regular ⟨.polynomial 53,[487, 12, 16, 13, 50, 41, 429],⟨areaIndex (0,2,7),true,(203473/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[488, 29, 22, 483, 51, 9, 438],⟨areaIndex (1,3,8),true,(50863/250000)⟩⟩, .regular ⟨.polynomial 55,[489, 28, 18, 469, 52, 449, 431],⟨areaIndex (0,4,8),true,(102411/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[471, 35, 12, 34, 25, 448, 432],⟨areaIndex (4,7,8),true,(105123/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 479, 467],⟨areaIndex (0,1,9),true,(99709/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(99709/250000)⟩, ⟨areaIndex (4,7,8),true,(105123/1000000)⟩, ⟨areaIndex (0,4,8),true,(102411/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(50863/250000)⟩, ⟨areaIndex (0,2,7),true,(203473/1000000)⟩, ⟨areaIndex (0,1,7),true,(53209/250000)⟩,
   ⟨areaIndex (3,5,7),true,(140747/500000)⟩, ⟨areaIndex (0,8,9),true,(125703/1000000)⟩, ⟨areaIndex (0,2,8),true,(172017/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(197199/1000000)⟩, ⟨areaIndex (2,7,8),true,(7403/62500)⟩, ⟨areaIndex (0,3,9),true,(185139/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 57,[4, 9, 465],⟨areaIndex (0,2,3),true,(61709/125000)⟩⟩, .regular ⟨.polynomial 24,[488, 3, 33],⟨areaIndex (0,3,4),true,(91917/250000)⟩⟩,
   .regular ⟨.polynomial 58,[4, 9, 33],⟨areaIndex (0,4,9),true,(442071/1000000)⟩⟩, .regular ⟨.polynomial 26,[37, 10, 15],⟨areaIndex (0,5,9),true,(43599/100000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 479, 469],⟨areaIndex (1,2,3),true,(330621/1000000)⟩⟩, .regular ⟨.polynomial 59,[8, 477, 37],⟨areaIndex (1,3,4),true,(468709/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[21, 42, 456],⟨areaIndex (1,5,7),true,(20401/50000)⟩⟩, .regular ⟨.polynomial 30,[472, 17, 46],⟨areaIndex (2,3,8),true,(3577/10000)⟩⟩,
   .regular ⟨.polynomial 32,[466, 18, 458],⟨areaIndex (2,5,7),true,(4757/15625)⟩⟩, .regular ⟨.polynomial 34,[19, 26, 46],⟨areaIndex (2,8,9),true,(326633/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(330621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[458, 479, 491, 16, 30, 446],⟨areaIndex (1,4,7),false,(285799/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(285799/500000)⟩, ⟨areaIndex (1,2,5),true,(330621/1000000)⟩, ⟨areaIndex (2,8,9),true,(326633/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(4757/15625)⟩, ⟨areaIndex (2,3,8),true,(3577/10000)⟩, ⟨areaIndex (1,5,7),true,(20401/50000)⟩,
   ⟨areaIndex (1,3,4),true,(468709/1000000)⟩, ⟨areaIndex (1,2,3),true,(330621/1000000)⟩, ⟨areaIndex (0,5,9),true,(43599/100000)⟩,
   ⟨areaIndex (0,4,9),true,(442071/1000000)⟩, ⟨areaIndex (0,3,4),true,(91917/250000)⟩, ⟨areaIndex (0,2,3),true,(61709/125000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[459, 480, 492, 17, 28, 1, 444],⟨areaIndex (2,5,7),false,(93411/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[460, 481, 493, 18, 11, 7, 467],⟨areaIndex (3,4,7),true,(24427/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[461, 482, 494, 19, 11, 41],⟨areaIndex (4,7,9),true,(91231/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[460, 32, 495, 19, 502, 7, 48],⟨areaIndex (3,7,8),true,(146467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[461, 33, 496, 20, 12, 40],⟨areaIndex (5,7,9),true,(23419/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[461, 49, 19, 504, 497, 470, 2],⟨areaIndex (7,8,9),true,(104781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[461, 31, 52, 505, 23, 493, 11],⟨areaIndex (1,7,8),true,(161991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[460, 484, 494, 37, 47, 27, 506],⟨areaIndex (0,7,8),true,(56029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 21, 1, 492, 512, 506, 42],⟨areaIndex (0,5,8),true,(132817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[9, 22, 2, 493, 495, 475, 474],⟨areaIndex (3,8,9),true,(127207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[414, 472, 3, 37, 16, 477, 8],⟨areaIndex (3,4,8),true,(172547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[415, 473, 4, 38, 50, 37, 8],⟨areaIndex (4,8,9),true,(42811/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(42811/200000)⟩, ⟨areaIndex (3,4,8),true,(172547/1000000)⟩, ⟨areaIndex (3,8,9),true,(127207/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(132817/1000000)⟩, ⟨areaIndex (0,7,8),true,(56029/500000)⟩, ⟨areaIndex (1,7,8),true,(161991/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(104781/1000000)⟩, ⟨areaIndex (5,7,9),true,(23419/125000)⟩, ⟨areaIndex (3,7,8),true,(146467/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(91231/500000)⟩, ⟨areaIndex (3,4,7),true,(24427/125000)⟩, ⟨areaIndex (2,5,7),false,(93411/200000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[418, 30, 15, 489, 19, 13],⟨areaIndex (1,2,7),true,(72439/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[12, 475, 35, 483, 49, 8],⟨areaIndex (5,8,9),true,(22201/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[458, 0, 16, 484, 521, 518, 26],⟨areaIndex (0,1,8),true,(16023/125000)⟩⟩, .regular ⟨.polynomial 38,[28, 9],⟨areaIndex (1,4,9),true,(358377/500000)⟩⟩,
   .regular ⟨.polynomial 39,[478, 10],⟨areaIndex (1,5,9),true,(704631/1000000)⟩⟩, .regular ⟨.polynomial 40,[13, 479],⟨areaIndex (2,3,5),true,(746317/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[480, 12],⟨areaIndex (2,5,9),true,(704631/1000000)⟩⟩, .regular ⟨.polynomial 42,[33, 38, 7],⟨areaIndex (0,4,9),true,(442169/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 12, 482],⟨areaIndex (0,5,7),true,(2703/8000)⟩⟩, .regular ⟨.polynomial 44,[12, 40, 7],⟨areaIndex (0,5,9),true,(13629/31250)⟩⟩,
   .regular ⟨.polynomial 45,[9, 509, 499],⟨areaIndex (1,2,3),true,(165439/500000)⟩⟩, .regular ⟨.polynomial 60,[527, 7, 35, 508, 469],⟨areaIndex (0,1,4),true,(134527/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(134527/1000000)⟩, ⟨areaIndex (1,2,3),true,(165439/500000)⟩, ⟨areaIndex (0,5,9),true,(13629/31250)⟩,
   ⟨areaIndex (0,5,7),true,(2703/8000)⟩, ⟨areaIndex (0,4,9),true,(442169/1000000)⟩, ⟨areaIndex (2,5,9),true,(704631/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(746317/1000000)⟩, ⟨areaIndex (1,5,9),true,(704631/1000000)⟩, ⟨areaIndex (1,4,9),true,(358377/500000)⟩,
   ⟨areaIndex (0,1,8),true,(16023/125000)⟩, ⟨areaIndex (5,8,9),true,(22201/125000)⟩, ⟨areaIndex (1,2,7),true,(72439/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 5,[1, 27, 25, 501, 430],⟨areaIndex (1,2,7),true,(36241/250000)⟩⟩, .regular ⟨.polynomial 6,[502, 6, 500, 28, 431],⟨areaIndex (2,7,9),true,(51733/500000)⟩⟩,
   .regular ⟨.polynomial 47,[530, 7, 4, 27, 472],⟨areaIndex (0,2,5),true,(220501/1000000)⟩⟩, .regular ⟨.polynomial 48,[28, 13, 10, 497, 471],⟨areaIndex (1,5,8),true,(19213/125000)⟩⟩,
   .regular ⟨.polynomial 10,[502, 463, 9, 495, 434],⟨areaIndex (4,5,9),true,(106759/1000000)⟩⟩, .regular ⟨.polynomial 49,[11, 491, 499, 47, 28],⟨areaIndex (3,5,8),true,(204657/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[500, 25, 11, 492, 29],⟨areaIndex (5,8,9),true,(177611/1000000)⟩⟩, .regular ⟨.polynomial 11,[43, 497, 11, 517, 478],⟨areaIndex (0,3,9),true,(185443/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 531, 494, 43, 502, 53, 487],⟨areaIndex (2,7,8),true,(29679/250000)⟩⟩, .regular ⟨.polynomial 17,[521, 525, 468, 50, 519, 12, 479],⟨areaIndex (0,3,7),true,(197387/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[500, 19, 18, 533, 520, 48, 485],⟨areaIndex (0,8,9),true,(62909/500000)⟩⟩, .regular ⟨.polynomial 51,[17, 527, 38, 3, 512, 13, 492],⟨areaIndex (3,5,7),true,(281869/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(281869/1000000)⟩, ⟨areaIndex (0,8,9),true,(62909/500000)⟩, ⟨areaIndex (0,3,7),true,(197387/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(29679/250000)⟩, ⟨areaIndex (0,3,9),true,(185443/1000000)⟩, ⟨areaIndex (5,8,9),true,(177611/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(204657/1000000)⟩, ⟨areaIndex (4,5,9),true,(106759/1000000)⟩, ⟨areaIndex (1,5,8),true,(19213/125000)⟩,
   ⟨areaIndex (0,2,5),true,(220501/1000000)⟩, ⟨areaIndex (2,7,9),true,(51733/500000)⟩, ⟨areaIndex (1,2,7),true,(36241/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 52,[516, 9, 528, 37, 48, 39, 480],⟨areaIndex (0,1,7),true,(213611/1000000)⟩⟩, .regular ⟨.polynomial 53,[541, 11, 15, 12, 49, 40, 483],⟨areaIndex (0,2,7),true,(204253/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[542, 28, 21, 537, 50, 8, 492],⟨areaIndex (1,3,8),true,(203903/1000000)⟩⟩, .regular ⟨.polynomial 55,[543, 27, 17, 523, 51, 503, 485],⟨areaIndex (0,4,8),true,(25643/250000)⟩⟩,
   .regular ⟨.polynomial 56,[525, 34, 11, 33, 24, 502, 486],⟨areaIndex (4,7,8),true,(26299/250000)⟩⟩, .regular ⟨.polynomial 23,[4, 533, 521],⟨areaIndex (0,1,9),true,(399611/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[4, 8, 519],⟨areaIndex (0,2,3),true,(6183/12500)⟩⟩, .regular ⟨.polynomial 24,[542, 3, 32],⟨areaIndex (0,3,4),true,(368119/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[4, 9, 32],⟨areaIndex (0,4,9),true,(88489/200000)⟩⟩, .regular ⟨.polynomial 26,[36, 10, 14],⟨areaIndex (0,5,9),true,(218123/500000)⟩⟩,
   .regular ⟨.polynomial 27,[21, 533, 523],⟨areaIndex (1,2,3),true,(82741/250000)⟩⟩, .regular ⟨.polynomial 59,[8, 531, 36],⟨areaIndex (1,3,4),true,(9389/20000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(9389/20000)⟩, ⟨areaIndex (1,2,3),true,(82741/250000)⟩, ⟨areaIndex (0,5,9),true,(218123/500000)⟩,
   ⟨areaIndex (0,4,9),true,(88489/200000)⟩, ⟨areaIndex (0,3,4),true,(368119/1000000)⟩, ⟨areaIndex (0,2,3),true,(6183/12500)⟩,
   ⟨areaIndex (0,1,9),true,(399611/1000000)⟩, ⟨areaIndex (4,7,8),true,(26299/250000)⟩, ⟨areaIndex (0,4,8),true,(25643/250000)⟩,
   ⟨areaIndex (1,3,8),true,(203903/1000000)⟩, ⟨areaIndex (0,2,7),true,(204253/1000000)⟩, ⟨areaIndex (0,1,7),true,(213611/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 29,[20, 41, 510],⟨areaIndex (1,5,7),true,(81739/200000)⟩⟩, .regular ⟨.polynomial 30,[526, 16, 45],⟨areaIndex (2,3,8),true,(358183/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[520, 17, 512],⟨areaIndex (2,5,7),true,(76179/250000)⟩⟩, .regular ⟨.polynomial 34,[18, 25, 45],⟨areaIndex (2,8,9),true,(326963/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(82741/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[512, 533, 545, 16, 29, 500],⟨areaIndex (1,4,7),false,(142891/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[513, 534, 546, 17, 27, 1, 498],⟨areaIndex (2,5,7),false,(466943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[514, 535, 547, 18, 11, 7, 521],⟨areaIndex (3,4,7),true,(48901/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[515, 536, 548, 19, 11, 40],⟨areaIndex (4,7,9),true,(91271/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[514, 31, 549, 19, 556, 7, 47],⟨areaIndex (3,7,8),true,(73301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[515, 32, 550, 20, 12, 39],⟨areaIndex (5,7,9),true,(187433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[515, 48, 19, 558, 551, 524, 2],⟨areaIndex (7,8,9),true,(13099/125000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(13099/125000)⟩, ⟨areaIndex (5,7,9),true,(187433/1000000)⟩, ⟨areaIndex (3,7,8),true,(73301/500000)⟩,
   ⟨areaIndex (4,7,9),true,(91271/500000)⟩, ⟨areaIndex (3,4,7),true,(48901/250000)⟩, ⟨areaIndex (2,5,7),false,(466943/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(142891/250000)⟩, ⟨areaIndex (1,2,5),true,(82741/250000)⟩, ⟨areaIndex (2,8,9),true,(326963/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(76179/250000)⟩, ⟨areaIndex (2,3,8),true,(358183/1000000)⟩, ⟨areaIndex (1,5,7),true,(81739/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[515, 30, 51, 559, 23, 547, 11],⟨areaIndex (1,7,8),true,(20289/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 20, 0, 545, 565, 559, 40],⟨areaIndex (0,5,8),true,(132843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[466, 524, 1, 34, 14, 529, 6],⟨areaIndex (3,4,8),true,(172727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[467, 525, 2, 35, 47, 34, 6],⟨areaIndex (4,8,9),true,(107057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[470, 28, 13, 541, 17, 11],⟨areaIndex (1,2,7),true,(72563/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[10, 527, 32, 535, 46, 6],⟨areaIndex (5,8,9),true,(17767/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[510, 0, 14, 536, 573, 570, 24],⟨areaIndex (0,1,8),true,(64137/500000)⟩⟩, .regular ⟨.polynomial 38,[26, 7],⟨areaIndex (1,4,9),true,(358419/500000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 530],⟨areaIndex (2,3,5),true,(186613/250000)⟩⟩, .regular ⟨.polynomial 41,[531, 9],⟨areaIndex (2,5,9),true,(352321/500000)⟩⟩,
   .regular ⟨.polynomial 42,[30, 35, 6],⟨areaIndex (0,4,9),true,(55313/125000)⟩⟩, .regular ⟨.polynomial 44,[9, 36, 5],⟨areaIndex (0,5,9),true,(436331/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(436331/1000000)⟩, ⟨areaIndex (0,4,9),true,(55313/125000)⟩, ⟨areaIndex (2,5,9),true,(352321/500000)⟩,
   ⟨areaIndex (2,3,5),true,(186613/250000)⟩, ⟨areaIndex (1,4,9),true,(358419/500000)⟩, ⟨areaIndex (0,1,8),true,(64137/500000)⟩,
   ⟨areaIndex (5,8,9),true,(17767/100000)⟩, ⟨areaIndex (1,2,7),true,(72563/500000)⟩, ⟨areaIndex (4,8,9),true,(107057/500000)⟩,
   ⟨areaIndex (3,4,8),true,(172727/1000000)⟩, ⟨areaIndex (0,5,8),true,(132843/1000000)⟩, ⟨areaIndex (1,7,8),true,(20289/125000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 45,[7, 559, 549],⟨areaIndex (1,2,3),true,(165563/500000)⟩⟩, .regular ⟨.polynomial 5,[0, 22, 20, 550, 479],⟨areaIndex (1,2,7),true,(7259/50000)⟩⟩,
   .regular ⟨.polynomial 6,[551, 4, 549, 23, 480],⟨areaIndex (2,7,9),true,(20699/200000)⟩⟩, .regular ⟨.polynomial 47,[579, 5, 3, 22, 521],⟨areaIndex (0,2,5),true,(22073/100000)⟩⟩,
   .regular ⟨.polynomial 61,[546, 17, 6, 538, 21],⟨areaIndex (5,8,9),true,(22209/125000)⟩⟩, .regular ⟨.polynomial 11,[35, 543, 6, 563, 524],⟨areaIndex (0,3,9),true,(37127/200000)⟩⟩,
   .regular ⟨.polynomial 16,[27, 577, 540, 35, 548, 44, 533],⟨areaIndex (2,7,8),true,(59443/500000)⟩⟩, .regular ⟨.polynomial 50,[6, 17, 10, 12, 26, 578, 529],⟨areaIndex (0,2,8),true,(17243/100000)⟩⟩,
   .regular ⟨.polynomial 18,[546, 13, 12, 579, 566, 40, 531],⟨areaIndex (0,8,9),true,(12589/100000)⟩⟩, .regular ⟨.polynomial 51,[12, 573, 30, 3, 558, 9, 538],⟨areaIndex (3,5,7),true,(56421/200000)⟩⟩,
   .regular ⟨.polynomial 52,[562, 6, 574, 29, 40, 31, 526],⟨areaIndex (0,1,7),true,(214101/1000000)⟩⟩, .regular ⟨.polynomial 53,[587, 8, 11, 9, 41, 32, 529],⟨areaIndex (0,2,7),true,(102373/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(102373/500000)⟩, ⟨areaIndex (0,1,7),true,(214101/1000000)⟩, ⟨areaIndex (3,5,7),true,(56421/200000)⟩,
   ⟨areaIndex (0,8,9),true,(12589/100000)⟩, ⟨areaIndex (0,2,8),true,(17243/100000)⟩, ⟨areaIndex (2,7,8),true,(59443/500000)⟩,
   ⟨areaIndex (0,3,9),true,(37127/200000)⟩, ⟨areaIndex (5,8,9),true,(22209/125000)⟩, ⟨areaIndex (0,2,5),true,(22073/100000)⟩,
   ⟨areaIndex (2,7,9),true,(20699/200000)⟩, ⟨areaIndex (1,2,7),true,(7259/50000)⟩, ⟨areaIndex (1,2,3),true,(165563/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 55,[588, 20, 12, 568, 42, 548, 530],⟨areaIndex (0,4,8),true,(102673/1000000)⟩⟩, .regular ⟨.polynomial 23,[2, 577, 565],⟨areaIndex (0,1,9),true,(400101/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[24, 5, 9],⟨areaIndex (0,5,9),true,(87281/200000)⟩⟩, .regular ⟨.polynomial 27,[13, 574, 564],⟨areaIndex (1,2,3),true,(16559/50000)⟩⟩,
   .regular ⟨.polynomial 30,[565, 9, 30],⟨areaIndex (2,3,8),true,(44811/125000)⟩⟩, .regular ⟨.polynomial 32,[559, 10, 551],⟨areaIndex (2,5,7),true,(152443/500000)⟩⟩,
   .regular ⟨.polynomial 36,[2],⟨areaIndex (1,2,5),true,(16559/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[550, 571, 583, 8, 15, 0, 535],⟨areaIndex (2,5,7),false,(466873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[549, 17, 584, 8, 5, 22],⟨areaIndex (5,7,9),true,(46871/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[549, 30, 8, 592, 7, 579, 25],⟨areaIndex (1,8,9),true,(9157/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[547, 571, 581, 20, 27, 14, 593],⟨areaIndex (0,7,8),true,(56083/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[501, 13, 5, 572, 7, 4],⟨areaIndex (1,2,7),true,(145283/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(145283/1000000)⟩, ⟨areaIndex (0,7,8),true,(56083/500000)⟩, ⟨areaIndex (1,8,9),true,(9157/25000)⟩,
   ⟨areaIndex (5,7,9),true,(46871/250000)⟩, ⟨areaIndex (2,5,7),false,(466873/1000000)⟩, ⟨areaIndex (1,2,5),true,(16559/50000)⟩,
   ⟨areaIndex (2,5,7),true,(152443/500000)⟩, ⟨areaIndex (2,3,8),true,(44811/125000)⟩, ⟨areaIndex (1,2,3),true,(16559/50000)⟩,
   ⟨areaIndex (0,5,9),true,(87281/200000)⟩, ⟨areaIndex (0,1,9),true,(400101/1000000)⟩, ⟨areaIndex (0,4,8),true,(102673/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[502, 14, 6, 573, 502],⟨areaIndex (3,5,7),false,(254557/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[5, 559, 18, 567, 27, 4],⟨areaIndex (5,8,9),true,(177709/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(177709/1000000)⟩, ⟨areaIndex (3,5,7),false,(254557/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(214101/1000000)⟩, ⟨areaIndex (0,1,9),true,(400101/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(77971/100000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(87281/200000)⟩,
   ⟨areaIndex (0,7,8),true,(56083/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(16559/50000)⟩,
   ⟨areaIndex (1,2,7),true,(145283/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(358419/500000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,8,9),true,(9157/25000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(44811/125000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(152443/500000)⟩,
   ⟨areaIndex (2,5,9),true,(352321/500000)⟩, ⟨areaIndex (3,5,7),false,(254557/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(177709/1000000)⟩]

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
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hsub : exported.all (state45.contains) = true := by decide +kernel
  intro e he
  exact hb46 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmppmmStage1
