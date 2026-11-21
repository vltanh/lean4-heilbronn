module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmpmmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((96003/500000),(584919/1000000)), ((59861/500000),(168077/500000)), ((652297/1000000),(868573/1000000)), ((171101/200000),(907/1000)), ((317423/1000000),(527397/1000000)), ((171101/200000),(482233/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((236703/500000),(134553/200000)), ((130159/500000),(112519/250000)), ((36443/62500),(747051/1000000)), ((134909/250000),(73253/100000)), ((839647/1000000),(1)), ((31041/250000),(174623/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (3,5,8) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(396025422749/500000000000)⟩, ⟨areaIndex (3,5,7),false,(169235812701/250000000000)⟩, ⟨areaIndex (3,4,9),false,(137314669343/250000000000)⟩,
   ⟨areaIndex (2,5,9),false,(449253780629/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(14417380653/25000000000)⟩, ⟨areaIndex (2,3,5),false,(463490550299/500000000000)⟩,
   ⟨areaIndex (1,5,9),false,(434952208177/500000000000)⟩, ⟨areaIndex (1,3,9),false,(86139163551/125000000000)⟩, ⟨areaIndex (1,2,3),false,(679207857/1000000000)⟩,
   ⟨areaIndex (0,3,9),false,(195709/250000)⟩, ⟨areaIndex (0,3,7),false,(108257164793/200000000000)⟩, ⟨areaIndex (0,2,4),false,(50191572559/62500000000)⟩,
   ⟨areaIndex (0,2,3),false,(864669860413/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(346593908237/500000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(589632937/6250000000)⟩,
   ⟨areaIndex (4,5,7),true,(90050612887/500000000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(340441/500000)⟩,
   ⟨areaIndex (3,4,9),true,(160893437923/500000000000)⟩, ⟨areaIndex (3,4,8),true,(591676373/6250000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(171101/200000)⟩, ⟨areaIndex (2,3,4),true,(10582619347/25000000000)⟩,
   ⟨areaIndex (1,4,9),true,(470097573611/1000000000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(171101/200000)⟩, ⟨areaIndex (1,3,4),true,(490388599/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(32024258979/250000000000)⟩, ⟨areaIndex (0,4,9),true,(95751780723/200000000000)⟩,
   ⟨areaIndex (0,4,7),true,(9572164219/40000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(135293/500000)⟩,
   ⟨areaIndex (0,3,4),true,(245216446843/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,9),true,(69205951107/500000000000)⟩, ⟨areaIndex (0,1,8),true,(38393838347/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (396025422749/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (169235812701/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (137314669343/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (449253780629/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (14417380653/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (463490550299/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (434952208177/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (86139163551/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (679207857/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (195709/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,7) false false
      [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8])] (108257164793/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (50191572559/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (864669860413/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (346593908237/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,8) true true
      [((1),[4, 11]), ((1),[5, 10]), ((-1),[4, 5]), ((-1),[10])] (589632937/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (90050612887/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (340441/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true true
      [((-1),[4, 13]), ((1),[3, 4]), ((1),[13]), ((1),[12]), ((-1),[]), ((-1),[3, 12])] (160893437923/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true true
      [((-1),[4, 11]), ((1),[3, 4]), ((1),[11]), ((1),[10]), ((-1),[]), ((-1),[3, 10])] (591676373/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (171101/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (10582619347/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (470097573611/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (171101/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (490388599/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (32024258979/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (95751780723/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (9572164219/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (135293/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (245216446843/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (69205951107/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (38393838347/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,4,7) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 0 5 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 2 4 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 2 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 9 2 4 5 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 4 7 2 3 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 8 2 3 5 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 9 0 1 3 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 4 9 0 3 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 2 3 5 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,1,3,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,3,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,7,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,4,5,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,4,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,4,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (3,5,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,2,3) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,3,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,3,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (3,4,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,5,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 7 2 3 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 9 2 3 4 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 9 2 3 7 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 5 1 3 4 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 8 0 3 7 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 3 5 2 4 8 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 4 8 1 2 3 5

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 7 9 0 1 2 3

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,3,5,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,4,7,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,3,5,7)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (2,3,4,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (0,4,9) 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (1,3,9) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 8 9 2 3 4 5

def clause66 : Clause := [(relation66.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[52, 45, 34],⟨areaIndex (0,1,3),true,(13583/40000)⟩⟩, .regular ⟨.polynomial 1,[41, 40, 15],⟨areaIndex (0,5,9),true,(314097/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[31, 30, 20],⟨areaIndex (2,4,5),true,(366101/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 32, 31],⟨areaIndex (4,5,7),false,(48837/125000)⟩⟩,
   .regular ⟨.polynomial 3,[26, 23, 20],⟨areaIndex (3,4,7),true,(70167/250000)⟩⟩, .regular ⟨.polynomial 4,[55, 44, 54, 51, 14],⟨areaIndex (0,2,7),true,(115591/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[38, 34, 37, 35, 10],⟨areaIndex (2,3,7),true,(8249/40000)⟩⟩, .regular ⟨.polynomial 6,[55, 41, 52, 44, 20],⟨areaIndex (3,4,8),true,(9869/100000)⟩⟩,
   .regular ⟨.polynomial 7,[55, 42, 53, 44, 21],⟨areaIndex (3,5,8),true,(151079/1000000)⟩⟩, .regular ⟨.polynomial 8,[55, 39, 53, 2, 21],⟨areaIndex (3,7,9),true,(195527/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[55, 0, 54, 29, 20],⟨areaIndex (3,8,9),true,(2388/15625)⟩⟩, .regular ⟨.polynomial 10,[42, 30, 4, 2, 12],⟨areaIndex (2,3,8),true,(40889/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(40889/250000)⟩, ⟨areaIndex (3,8,9),true,(2388/15625)⟩, ⟨areaIndex (3,7,9),true,(195527/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(151079/1000000)⟩, ⟨areaIndex (3,4,8),true,(9869/100000)⟩, ⟨areaIndex (2,3,7),true,(8249/40000)⟩,
   ⟨areaIndex (0,2,7),true,(115591/1000000)⟩, ⟨areaIndex (3,4,7),true,(70167/250000)⟩, ⟨areaIndex (4,5,7),false,(48837/125000)⟩,
   ⟨areaIndex (2,4,5),true,(366101/1000000)⟩, ⟨areaIndex (0,5,9),true,(314097/1000000)⟩, ⟨areaIndex (0,1,3),true,(13583/40000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[63, 42, 56, 50, 19],⟨areaIndex (0,2,9),true,(112339/1000000)⟩⟩, .regular ⟨.polynomial 12,[27, 12, 52, 49, 11, 48, 20],⟨areaIndex (0,5,7),true,(25459/125000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 49, 42, 51, 43, 50, 22],⟨areaIndex (4,5,7),true,(234413/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 50, 43, 52, 44, 51, 11],⟨areaIndex (1,2,3),true,(407517/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 50, 41, 52, 43, 51, 24],⟨areaIndex (5,7,8),true,(6723/40000)⟩⟩, .regular ⟨.polynomial 15,[2, 47, 45, 38, 46, 37, 21],⟨areaIndex (3,7,9),true,(24937/125000)⟩⟩,
   .regular ⟨.polynomial 16,[38, 47, 44, 13, 48, 3, 23],⟨areaIndex (4,7,9),true,(88151/500000)⟩⟩, .regular ⟨.polynomial 17,[50, 34, 45, 11, 49, 36, 19],⟨areaIndex (2,4,8),true,(146291/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[19, 35, 54, 61, 65, 53, 22],⟨areaIndex (0,1,8),true,(54539/250000)⟩⟩, .regular ⟨.polynomial 19,[67, 36, 40, 62, 66, 2, 23],⟨areaIndex (0,7,8),true,(79077/500000)⟩⟩,
   .regular ⟨.polynomial 20,[42, 47, 48, 41, 52, 5, 27],⟨areaIndex (7,8,9),true,(113163/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 68, 57],⟨areaIndex (0,1,3),true,(101039/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(101039/250000)⟩, ⟨areaIndex (7,8,9),true,(113163/1000000)⟩, ⟨areaIndex (0,7,8),true,(79077/500000)⟩,
   ⟨areaIndex (0,1,8),true,(54539/250000)⟩, ⟨areaIndex (2,4,8),true,(146291/1000000)⟩, ⟨areaIndex (4,7,9),true,(88151/500000)⟩,
   ⟨areaIndex (3,7,9),true,(24937/125000)⟩, ⟨areaIndex (5,7,8),true,(6723/40000)⟩, ⟨areaIndex (1,2,3),true,(407517/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(234413/1000000)⟩, ⟨areaIndex (0,5,7),true,(25459/125000)⟩, ⟨areaIndex (0,2,9),true,(112339/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[18, 2, 49],⟨areaIndex (0,2,8),true,(73349/200000)⟩⟩, .regular ⟨.polynomial 23,[70, 3, 44],⟨areaIndex (0,3,7),true,(172077/500000)⟩⟩,
   .regular ⟨.polynomial 24,[35, 65, 8],⟨areaIndex (0,3,7),false,(24517/50000)⟩⟩, .regular ⟨.polynomial 24,[1, 36, 66],⟨areaIndex (3,7,9),false,(172841/500000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 67, 42],⟨areaIndex (0,5,9),true,(48709/125000)⟩⟩, .regular ⟨.polynomial 26,[7, 68, 6],⟨areaIndex (0,8,9),true,(364317/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[59, 58, 15],⟨areaIndex (2,4,5),true,(420413/1000000)⟩⟩, .regular ⟨.polynomial 28,[23, 50, 47],⟨areaIndex (3,4,7),true,(28469/100000)⟩⟩,
   .regular ⟨.polynomial 29,[24, 21, 47],⟨areaIndex (3,4,9),true,(172261/500000)⟩⟩, .regular ⟨.polynomial 30,[53, 5, 47],⟨areaIndex (3,5,7),true,(2141/5000)⟩⟩,
   .regular ⟨.polynomial 31,[18],⟨areaIndex (1,2,5),true,(407517/1000000)⟩⟩, .regular ⟨.polynomial 32,[58],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(407517/1000000)⟩, ⟨areaIndex (3,5,7),true,(2141/5000)⟩,
   ⟨areaIndex (3,4,9),true,(172261/500000)⟩, ⟨areaIndex (3,4,7),true,(28469/100000)⟩, ⟨areaIndex (2,4,5),true,(420413/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(364317/1000000)⟩, ⟨areaIndex (0,5,9),true,(48709/125000)⟩, ⟨areaIndex (3,7,9),false,(172841/500000)⟩,
   ⟨areaIndex (0,3,7),false,(24517/50000)⟩, ⟨areaIndex (0,3,7),true,(172077/500000)⟩, ⟨areaIndex (0,2,8),true,(73349/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[5],⟨areaIndex (2,3,4),false,(579587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[50, 71, 82, 16, 24, 75, 67],⟨areaIndex (2,8,9),true,(47797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[50, 31, 12, 32, 82, 68],⟨areaIndex (3,7,9),true,(40507/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[51, 27, 84, 14, 82, 8, 62],⟨areaIndex (4,5,8),true,(25643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[51, 69, 82, 34, 10, 2, 55],⟨areaIndex (7,8,9),true,(125193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,4, false⟩,[14, 60, 19, 86, 89, 9],⟨areaIndex (3,4,8),true,(12563/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[15, 61, 20, 87, 86, 3],⟨areaIndex (3,8,9),true,(4251/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[52, 0, 13, 88, 52],⟨areaIndex (0,8,9),false,(129949/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[8, 10, 72, 37, 28, 9],⟨areaIndex (1,2,7),true,(67221/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[49, 30, 73, 74, 9, 68],⟨areaIndex (3,5,7),false,(599471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[50, 31, 74, 75, 76, 13, 66],⟨areaIndex (3,7,9),true,(45673/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[50, 61, 71, 75, 27, 7, 62],⟨areaIndex (4,7,8),true,(111321/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(111321/1000000)⟩, ⟨areaIndex (3,7,9),true,(45673/200000)⟩, ⟨areaIndex (3,5,7),false,(599471/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(67221/500000)⟩, ⟨areaIndex (0,8,9),false,(129949/250000)⟩, ⟨areaIndex (3,8,9),true,(4251/25000)⟩,
   ⟨areaIndex (3,4,8),true,(12563/125000)⟩, ⟨areaIndex (7,8,9),true,(125193/1000000)⟩, ⟨areaIndex (4,5,8),true,(25643/200000)⟩,
   ⟨areaIndex (3,7,9),true,(40507/200000)⟩, ⟨areaIndex (2,8,9),true,(47797/500000)⟩, ⟨areaIndex (2,3,4),false,(579587/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[50, 63, 5, 6, 79, 17, 74],⟨areaIndex (2,5,8),true,(52549/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[51, 64, 6, 7, 42, 78, 73],⟨areaIndex (2,7,8),true,(112171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[52, 65, 7, 8, 16, 35, 64],⟨areaIndex (5,7,8),true,(96767/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 70, 42, 82, 44],⟨areaIndex (2,3,8),true,(184693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 71, 43, 82, 78, 76],⟨areaIndex (2,8,9),true,(24371/200000)⟩⟩, .regular ⟨.polynomial 34,[3, 72],⟨areaIndex (0,2,3),true,(712021/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[73, 13],⟨areaIndex (0,3,9),true,(725043/1000000)⟩⟩, .regular ⟨.polynomial 36,[67, 100, 3],⟨areaIndex (0,2,8),false,(586977/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[65, 95, 9],⟨areaIndex (0,3,7),false,(461471/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 92, 50],⟨areaIndex (1,2,3),true,(433667/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 38, 16],⟨areaIndex (2,3,4),true,(6742/15625)⟩⟩, .regular ⟨.polynomial 3,[17, 78, 11],⟨areaIndex (3,4,7),true,(12193/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(12193/40000)⟩, ⟨areaIndex (2,3,4),true,(6742/15625)⟩, ⟨areaIndex (1,2,3),true,(433667/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(461471/1000000)⟩, ⟨areaIndex (0,2,8),false,(586977/1000000)⟩, ⟨areaIndex (0,3,9),true,(725043/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(712021/1000000)⟩, ⟨areaIndex (2,8,9),true,(24371/200000)⟩, ⟨areaIndex (2,3,8),true,(184693/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(96767/500000)⟩, ⟨areaIndex (2,7,8),true,(112171/1000000)⟩, ⟨areaIndex (2,5,8),true,(52549/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[18, 17, 75],⟨areaIndex (3,4,9),true,(45443/125000)⟩⟩, .regular ⟨.polynomial 41,[52, 80, 10],⟨areaIndex (3,5,7),true,(437613/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 90, 93, 91, 66],⟨areaIndex (2,3,7),true,(41509/200000)⟩⟩, .regular ⟨.polynomial 42,[4, 89, 93, 32, 27],⟨areaIndex (2,4,9),true,(43959/250000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 83, 109, 1, 7],⟨areaIndex (2,3,8),true,(185319/1000000)⟩⟩, .regular ⟨.polynomial 44,[113, 84, 110, 5, 8],⟨areaIndex (3,4,8),true,(110849/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[102, 19, 101, 86, 20],⟨areaIndex (1,3,9),true,(431529/1000000)⟩⟩, .regular ⟨.polynomial 46,[30, 67, 97, 90, 98],⟨areaIndex (3,4,9),false,(526489/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[42, 92, 107, 5, 40],⟨areaIndex (0,2,7),true,(5937/40000)⟩⟩, .regular ⟨.polynomial 48,[43, 83, 108, 7, 41],⟨areaIndex (0,5,7),true,(210321/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[121, 100, 15, 108, 77],⟨areaIndex (0,2,9),true,(7283/62500)⟩⟩, .regular ⟨.polynomial 49,[12, 1, 94, 2, 40, 45, 35],⟨areaIndex (0,4,7),true,(274797/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(274797/1000000)⟩, ⟨areaIndex (0,2,9),true,(7283/62500)⟩, ⟨areaIndex (0,5,7),true,(210321/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(5937/40000)⟩, ⟨areaIndex (3,4,9),false,(526489/1000000)⟩, ⟨areaIndex (1,3,9),true,(431529/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(110849/1000000)⟩, ⟨areaIndex (2,3,8),true,(185319/1000000)⟩, ⟨areaIndex (2,4,9),true,(43959/250000)⟩,
   ⟨areaIndex (2,3,7),true,(41509/200000)⟩, ⟨areaIndex (3,5,7),true,(437613/1000000)⟩, ⟨areaIndex (3,4,9),true,(45443/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[13, 43, 95, 1, 41, 17, 36],⟨areaIndex (0,4,9),true,(533399/1000000)⟩⟩, .regular ⟨.polynomial 51,[92, 2, 23, 18, 8, 112, 29],⟨areaIndex (2,3,7),true,(52617/250000)⟩⟩,
   .regular ⟨.polynomial 12,[88, 50, 113, 110, 45, 109, 81],⟨areaIndex (0,5,7),true,(222587/1000000)⟩⟩, .regular ⟨.polynomial 13,[44, 110, 103, 112, 104, 111, 83],⟨areaIndex (4,5,7),true,(4837/20000)⟩⟩,
   .regular ⟨.polynomial 14,[104, 110, 26, 112, 27, 111, 84],⟨areaIndex (5,7,8),true,(105791/500000)⟩⟩, .regular ⟨.polynomial 52,[114, 103, 16, 42, 10, 46, 41],⟨areaIndex (1,4,9),true,(51421/100000)⟩⟩,
   .regular ⟨.polynomial 53,[52, 25, 117, 13, 23, 28, 22],⟨areaIndex (3,7,9),true,(119681/500000)⟩⟩, .regular ⟨.polynomial 54,[94, 110, 26, 102, 15, 70, 79],⟨areaIndex (2,4,8),true,(74149/500000)⟩⟩,
   .regular ⟨.polynomial 16,[100, 109, 106, 20, 110, 4, 44],⟨areaIndex (4,7,9),true,(188379/1000000)⟩⟩, .regular ⟨.polynomial 55,[23, 41, 117, 1, 46, 15, 45],⟨areaIndex (1,4,8),true,(125493/500000)⟩⟩,
   .regular ⟨.polynomial 17,[113, 97, 108, 16, 112, 42, 82],⟨areaIndex (2,4,8),true,(154551/1000000)⟩⟩, .regular ⟨.polynomial 18,[59, 98, 117, 10, 128, 5, 15],⟨areaIndex (0,1,8),true,(128221/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(128221/500000)⟩, ⟨areaIndex (2,4,8),true,(154551/1000000)⟩, ⟨areaIndex (1,4,8),true,(125493/500000)⟩,
   ⟨areaIndex (4,7,9),true,(188379/1000000)⟩, ⟨areaIndex (2,4,8),true,(74149/500000)⟩, ⟨areaIndex (3,7,9),true,(119681/500000)⟩,
   ⟨areaIndex (1,4,9),true,(51421/100000)⟩, ⟨areaIndex (5,7,8),true,(105791/500000)⟩, ⟨areaIndex (4,5,7),true,(4837/20000)⟩,
   ⟨areaIndex (0,5,7),true,(222587/1000000)⟩, ⟨areaIndex (2,3,7),true,(52617/250000)⟩, ⟨areaIndex (0,4,9),true,(533399/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[58, 99, 103, 11, 129, 3, 16],⟨areaIndex (0,7,8),true,(2942/15625)⟩⟩, .regular ⟨.polynomial 20,[105, 35, 111, 104, 115, 8, 49],⟨areaIndex (7,8,9),true,(33627/250000)⟩⟩,
   .regular ⟨.polynomial 56,[139, 7, 28, 125, 62, 110, 98],⟨areaIndex (1,7,9),true,(115857/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 132, 121],⟨areaIndex (0,1,3),true,(221221/500000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 3, 38],⟨areaIndex (0,2,8),true,(112221/250000)⟩⟩, .regular ⟨.polynomial 57,[98, 60, 109],⟨areaIndex (0,3,5),true,(143859/500000)⟩⟩,
   .regular ⟨.polynomial 23,[135, 5, 109],⟨areaIndex (0,3,7),true,(23393/62500)⟩⟩, .regular ⟨.polynomial 24,[100, 130, 12],⟨areaIndex (0,3,7),false,(225237/500000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 101, 131],⟨areaIndex (3,7,9),false,(78887/250000)⟩⟩, .regular ⟨.polynomial 58,[21, 132, 12],⟨areaIndex (0,4,9),true,(34761/62500)⟩⟩,
   .regular ⟨.polynomial 25,[19, 133, 108],⟨areaIndex (0,5,9),true,(408587/1000000)⟩⟩, .regular ⟨.polynomial 26,[10, 134, 9],⟨areaIndex (0,8,9),true,(103949/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(103949/250000)⟩, ⟨areaIndex (0,5,9),true,(408587/1000000)⟩, ⟨areaIndex (0,4,9),true,(34761/62500)⟩,
   ⟨areaIndex (3,7,9),false,(78887/250000)⟩, ⟨areaIndex (0,3,7),false,(225237/500000)⟩, ⟨areaIndex (0,3,7),true,(23393/62500)⟩,
   ⟨areaIndex (0,3,5),true,(143859/500000)⟩, ⟨areaIndex (0,2,8),true,(112221/250000)⟩, ⟨areaIndex (0,1,3),true,(221221/500000)⟩,
   ⟨areaIndex (1,7,9),true,(115857/1000000)⟩, ⟨areaIndex (7,8,9),true,(33627/250000)⟩, ⟨areaIndex (0,7,8),true,(2942/15625)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 59,[132, 131, 50],⟨areaIndex (1,5,7),true,(174517/500000)⟩⟩, .regular ⟨.polynomial 60,[32, 14, 31],⟨areaIndex (2,3,4),true,(450719/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[127, 126, 22],⟨areaIndex (2,4,5),true,(8557/20000)⟩⟩, .regular ⟨.polynomial 28,[33, 118, 51],⟨areaIndex (3,4,7),true,(31517/100000)⟩⟩,
   .regular ⟨.polynomial 30,[120, 7, 114],⟨areaIndex (3,5,7),true,(229167/500000)⟩⟩, .regular ⟨.polynomial 33,[3],⟨areaIndex (2,4,5),false,(549281/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3],⟨areaIndex (2,3,4),false,(11443/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[115, 29, 12, 34, 115],⟨areaIndex (0,2,7),false,(139957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[116, 39, 149, 15, 147, 5, 127],⟨areaIndex (4,5,8),true,(64507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[116, 134, 33, 36, 9, 52, 120],⟨areaIndex (7,8,9),true,(28051/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[14, 125, 21, 151, 118, 2],⟨areaIndex (0,2,8),false,(282719/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,4, false⟩,[15, 126, 22, 152, 155, 7],⟨areaIndex (3,4,8),true,(115691/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(115691/1000000)⟩, ⟨areaIndex (0,2,8),false,(282719/500000)⟩, ⟨areaIndex (7,8,9),true,(28051/200000)⟩,
   ⟨areaIndex (4,5,8),true,(64507/500000)⟩, ⟨areaIndex (0,2,7),false,(139957/500000)⟩, ⟨areaIndex (2,3,4),false,(11443/20000)⟩,
   ⟨areaIndex (2,4,5),false,(549281/1000000)⟩, ⟨areaIndex (3,5,7),true,(229167/500000)⟩, ⟨areaIndex (3,4,7),true,(31517/100000)⟩,
   ⟨areaIndex (2,4,5),true,(8557/20000)⟩, ⟨areaIndex (2,3,4),true,(450719/1000000)⟩, ⟨areaIndex (1,5,7),true,(174517/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[16, 127, 23, 153, 53, 29],⟨areaIndex (3,8,9),true,(1991/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,5,9, true⟩,[17, 128, 24, 154, 14, 109, 123],⟨areaIndex (5,8,9),false,(361463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,7,9, true⟩,[18, 129, 25, 155, 149, 17],⟨areaIndex (7,8,9),false,(166059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[120, 32, 150, 20, 159, 17],⟨areaIndex (0,4,7),true,(295049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[121, 3, 16, 157, 121],⟨areaIndex (0,3,8),false,(8397/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[122, 4, 17, 158, 122],⟨areaIndex (0,8,9),false,(30671/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,5, false⟩,[123, 5, 18, 159, 24, 134],⟨areaIndex (3,5,8),true,(154063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, false⟩,[1, 9, 154, 30, 2, 124],⟨areaIndex (0,3,7),false,(55321/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[2, 10, 155, 31, 61, 7],⟨areaIndex (3,7,9),true,(30619/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[123, 131, 30, 20, 35, 12, 132],⟨areaIndex (4,7,8),true,(57343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[16, 42, 146, 147, 20, 149],⟨areaIndex (2,3,7),true,(221159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[17, 43, 147, 148, 83, 142],⟨areaIndex (3,5,7),false,(292061/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(292061/500000)⟩, ⟨areaIndex (2,3,7),true,(221159/1000000)⟩, ⟨areaIndex (4,7,8),true,(57343/500000)⟩,
   ⟨areaIndex (3,7,9),true,(30619/125000)⟩, ⟨areaIndex (0,3,7),false,(55321/125000)⟩, ⟨areaIndex (3,5,8),true,(154063/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(30671/62500)⟩, ⟨areaIndex (0,3,8),false,(8397/50000)⟩, ⟨areaIndex (0,4,7),true,(295049/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(166059/1000000)⟩, ⟨areaIndex (5,8,9),false,(361463/1000000)⟩, ⟨areaIndex (3,8,9),true,(1991/10000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[52, 135, 11, 12, 1, 149, 144],⟨areaIndex (2,7,8),true,(57819/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[53, 136, 12, 13, 20, 45, 135],⟨areaIndex (5,7,8),true,(213823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 0, 141, 7, 153, 3],⟨areaIndex (2,3,8),true,(97269/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 1, 142, 8, 153, 149, 147],⟨areaIndex (2,8,9),true,(122613/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[143, 18],⟨areaIndex (0,3,9),true,(148021/200000)⟩⟩, .regular ⟨.polynomial 61,[13, 164, 44],⟨areaIndex (0,4,9),true,(144107/250000)⟩⟩,
   .regular ⟨.polynomial 62,[161, 39, 9],⟨areaIndex (1,3,9),true,(453809/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 44, 19],⟨areaIndex (2,3,4),true,(23239/50000)⟩⟩,
   .regular ⟨.polynomial 3,[20, 147, 10],⟨areaIndex (3,4,7),true,(323377/1000000)⟩⟩, .regular ⟨.polynomial 40,[21, 20, 144],⟨areaIndex (3,4,9),true,(407791/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[183, 5, 42, 59, 142],⟨areaIndex (0,1,9),true,(34807/250000)⟩⟩, .regular ⟨.polynomial 5,[3, 159, 162, 160, 29],⟨areaIndex (2,3,7),true,(11177/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(11177/50000)⟩, ⟨areaIndex (0,1,9),true,(34807/250000)⟩, ⟨areaIndex (3,4,9),true,(407791/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(323377/1000000)⟩, ⟨areaIndex (2,3,4),true,(23239/50000)⟩, ⟨areaIndex (1,3,9),true,(453809/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(144107/250000)⟩, ⟨areaIndex (0,3,9),true,(148021/200000)⟩, ⟨areaIndex (2,8,9),true,(122613/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(97269/500000)⟩, ⟨areaIndex (5,7,8),true,(213823/1000000)⟩, ⟨areaIndex (2,7,8),true,(57819/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 9,[177, 15, 7, 151, 16],⟨areaIndex (3,8,9),true,(206997/1000000)⟩⟩, .regular ⟨.polynomial 64,[169, 3, 6, 156, 133],⟨areaIndex (1,3,4),true,(98749/200000)⟩⟩,
   .regular ⟨.polynomial 46,[31, 134, 164, 157, 165],⟨areaIndex (3,4,9),false,(519603/1000000)⟩⟩, .regular ⟨.polynomial 47,[44, 159, 174, 3, 42],⟨areaIndex (0,2,7),true,(35239/200000)⟩⟩,
   .regular ⟨.polynomial 65,[15, 3, 12, 155, 25],⟨areaIndex (2,3,8),true,(106407/500000)⟩⟩, .regular ⟨.polynomial 11,[6, 167, 12, 175, 144],⟨areaIndex (0,2,9),true,(118671/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[157, 0, 17, 13, 1, 177, 24],⟨areaIndex (2,3,7),true,(237219/1000000)⟩⟩, .regular ⟨.polynomial 13,[40, 174, 167, 5, 168, 175, 147],⟨areaIndex (4,5,7),true,(3802/15625)⟩⟩,
   .regular ⟨.polynomial 53,[49, 16, 179, 3, 15, 19, 33],⟨areaIndex (3,7,9),true,(66881/250000)⟩⟩, .regular ⟨.polynomial 16,[161, 170, 167, 12, 171, 1, 105],⟨areaIndex (4,7,9),true,(194237/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[51, 157, 161, 16, 187, 0, 7],⟨areaIndex (0,7,8),true,(102463/500000)⟩⟩, .regular ⟨.polynomial 66,[166, 19, 44, 10, 174, 158, 33],⟨areaIndex (2,3,4),true,(15521/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(15521/31250)⟩, ⟨areaIndex (0,7,8),true,(102463/500000)⟩, ⟨areaIndex (4,7,9),true,(194237/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(66881/250000)⟩, ⟨areaIndex (4,5,7),true,(3802/15625)⟩, ⟨areaIndex (2,3,7),true,(237219/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(118671/1000000)⟩, ⟨areaIndex (2,3,8),true,(106407/500000)⟩, ⟨areaIndex (0,2,7),true,(35239/200000)⟩,
   ⟨areaIndex (3,4,9),false,(519603/1000000)⟩, ⟨areaIndex (1,3,4),true,(98749/200000)⟩, ⟨areaIndex (3,8,9),true,(206997/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 66,[167, 20, 45, 11, 175, 159, 41],⟨areaIndex (5,8,9),true,(156889/500000)⟩⟩, .regular ⟨.polynomial 23,[190, 2, 164],⟨areaIndex (0,3,7),true,(195463/500000)⟩⟩,
   .regular ⟨.polynomial 24,[155, 185, 5],⟨areaIndex (0,3,7),false,(52789/125000)⟩⟩, .regular ⟨.polynomial 24,[1, 156, 186],⟨areaIndex (3,7,9),false,(29891/100000)⟩⟩,
   .regular ⟨.polynomial 27,[177, 176, 8],⟨areaIndex (2,4,5),true,(26833/62500)⟩⟩, .regular ⟨.polynomial 33,[5],⟨areaIndex (2,4,5),false,(15729/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[162, 11, 4, 14, 193, 1, 173],⟨areaIndex (4,5,7),true,(245057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,7,9, true⟩,[4, 170, 8, 196, 190, 3],⟨areaIndex (7,8,9),false,(146781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[2, 1, 180, 181, 28, 167, 7],⟨areaIndex (7,8,9),true,(14821/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(14821/100000)⟩, ⟨areaIndex (7,8,9),false,(146781/1000000)⟩, ⟨areaIndex (4,5,7),true,(245057/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(15729/31250)⟩, ⟨areaIndex (2,4,5),true,(26833/62500)⟩, ⟨areaIndex (3,7,9),false,(29891/100000)⟩,
   ⟨areaIndex (0,3,7),false,(52789/125000)⟩, ⟨areaIndex (0,3,7),true,(195463/500000)⟩, ⟨areaIndex (5,8,9),true,(156889/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (7,8,9)) (low := (14821/100000))
    (high := (146781/1000000)) hb13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmmmpStage1
