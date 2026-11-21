module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpppmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((62371/500000),(585839/1000000)), ((53127/500000),(456859/1000000)), ((733613/1000000),(841521/1000000)), ((14811/31250),(136981/200000)), ((733613/1000000),(841521/1000000)), ((685471/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((324777/1000000),(591557/1000000)), ((45071/200000),(554287/1000000)), ((69417/250000),(498921/1000000)), ((333189/500000),(890747/1000000)), ((45551/50000),(1)), ((31209/250000),(362547/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(157263025167/200000000000)⟩, ⟨areaIndex (2,4,9),false,(266387/1000000)⟩, ⟨areaIndex (2,4,5),false,(841521/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(149195100703/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(153768442353/200000000000)⟩, ⟨areaIndex (2,3,4),false,(266387/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(841521/1000000)⟩, ⟨areaIndex (0,5,9),false,(437629/500000)⟩, ⟨areaIndex (0,4,9),false,(437594520189/500000000000)⟩,
   ⟨areaIndex (0,4,5),false,(368273993709/500000000000)⟩, ⟨areaIndex (0,2,5),false,(368273993709/500000000000)⟩, ⟨areaIndex (0,2,4),false,(841521/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(334602559693/500000000000)⟩, ⟨areaIndex (0,1,4),false,(341104500709/500000000000)⟩, ⟨areaIndex (0,1,3),false,(315549096847/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(103053854651/1000000000000)⟩, ⟨areaIndex (3,4,7),true,(149398557107/1000000000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(30538332917/200000000000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(58673/250000)⟩, ⟨areaIndex (2,4,7),true,(17757/125000)⟩,
   ⟨areaIndex (2,4,5),true,(733613/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(507473319601/1000000000000)⟩,
   ⟨areaIndex (2,3,4),true,(158479/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(588836641179/1000000000000)⟩,
   ⟨areaIndex (1,3,4),true,(27968407289/100000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(94853420567/500000000000)⟩,
   ⟨areaIndex (1,2,4),true,(138377/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(165397440307/500000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(733613/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(38092699573/100000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (157263025167/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (266387/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (841521/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (149195100703/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (153768442353/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (266387/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (841521/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (437629/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (437594520189/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (368273993709/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (368273993709/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (841521/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (334602559693/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (341104500709/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (315549096847/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,8) true true
      [((-1),[4, 11]), ((1),[3, 4]), ((1),[11]), ((1),[10]), ((-1),[]), ((-1),[3, 10])] (103053854651/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (149398557107/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (30538332917/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (58673/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,7) true true
      [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2])] (17757/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (733613/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (507473319601/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (158479/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (588836641179/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (27968407289/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (94853420567/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (138377/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (165397440307/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (733613/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (38092699573/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,3,5,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 1 4 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 7 2 4 5 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 5 0 3 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 5 1 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 7 1 4 5 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 7 0 1 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,1,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (1,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (3,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,1,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,4,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,2,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,4,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,5,8) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨1,2,4,7,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 1 7 2 3 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 5 0 1 3 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 3 8 0 2 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,2,3,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,2,4,7)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,4,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,2,3) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨1,4,5,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 3 7 0 2 4 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (1,2,5,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,4,5,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,3,5,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (2,3,5,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (2,4,5,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,5,7,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (1,4,5) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (2,3,5) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (2,4,5) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨2,1,3,8,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 1 7 3 4 5 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 2 5 0 4 7 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (0,2,7,8)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (1,2,4,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def terms72 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation73 : Relation := .fan (0,2,4) 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (0,2,8) 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 0 7 2 3 4 5

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 1 4 0 3 5 7

def clause82 : Clause := [(relation82.index facts false).getD []]

def terms83 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause83 : Clause := [(terms83.index facts).getD []]

theorem clause83_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause83).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms83 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms83,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   clause72_holds S hs,
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   clause83_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 21],⟨areaIndex (4,7,8),false,(241671/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 33, 17],⟨areaIndex (1,5,8),false,(469521/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 25, 18],⟨areaIndex (2,4,8),false,(469521/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 28, 19],⟨areaIndex (2,5,8),false,(513829/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[23, 21, 20],⟨areaIndex (3,4,5),true,(289053/1000000)⟩⟩, .regular ⟨.polynomial 4,[56, 48, 55, 52, 18],⟨areaIndex (0,2,5),true,(138041/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[54, 48, 52, 51, 17],⟨areaIndex (0,3,8),true,(15177/100000)⟩⟩, .regular ⟨.polynomial 6,[54, 31, 1, 33, 9],⟨areaIndex (0,2,7),true,(104377/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[47, 36, 45, 38, 9],⟨areaIndex (1,2,3),true,(75973/500000)⟩⟩, .regular ⟨.polynomial 8,[36, 30, 34, 33, 5],⟨areaIndex (2,4,7),true,(175257/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[57, 26, 52, 37, 7],⟨areaIndex (0,4,5),true,(290619/1000000)⟩⟩, .regular ⟨.polynomial 10,[47, 27, 43, 6, 17],⟨areaIndex (3,4,8),true,(63371/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(63371/500000)⟩, ⟨areaIndex (0,4,5),true,(290619/1000000)⟩, ⟨areaIndex (2,4,7),true,(175257/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(75973/500000)⟩, ⟨areaIndex (0,2,7),true,(104377/1000000)⟩, ⟨areaIndex (0,3,8),true,(15177/100000)⟩,
   ⟨areaIndex (0,2,5),true,(138041/1000000)⟩, ⟨areaIndex (3,4,5),true,(289053/1000000)⟩, ⟨areaIndex (2,5,8),false,(513829/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(469521/1000000)⟩, ⟨areaIndex (1,5,8),false,(469521/1000000)⟩, ⟨areaIndex (4,7,8),false,(241671/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[62, 39, 1, 50, 18],⟨areaIndex (0,2,5),true,(146589/1000000)⟩⟩, .regular ⟨.polynomial 12,[0, 29, 2, 36, 15],⟨areaIndex (0,5,8),true,(14069/125000)⟩⟩,
   .regular ⟨.polynomial 13,[52, 30, 48, 37, 16],⟨areaIndex (1,5,8),true,(50211/200000)⟩⟩, .regular ⟨.polynomial 14,[48, 36, 46, 5, 14],⟨areaIndex (1,2,7),true,(10323/100000)⟩⟩,
   .regular ⟨.polynomial 15,[49, 9, 47, 61, 48, 60, 30],⟨areaIndex (4,7,8),true,(4489/40000)⟩⟩, .regular ⟨.polynomial 16,[44, 48, 33, 1, 40, 50, 14],⟨areaIndex (1,5,7),true,(221019/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[63, 42, 38, 5, 62, 45, 22],⟨areaIndex (0,4,7),true,(39309/250000)⟩⟩, .regular ⟨.polynomial 18,[55, 43, 39, 57, 52, 48, 21],⟨areaIndex (1,3,7),true,(120671/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[54, 41, 36, 4, 52, 44, 18],⟨areaIndex (2,4,7),true,(213173/1000000)⟩⟩, .regular ⟨.polynomial 20,[55, 65, 10, 1, 71, 41, 34],⟨areaIndex (3,5,7),true,(166379/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[71, 66, 2],⟨areaIndex (0,1,3),true,(306671/1000000)⟩⟩, .regular ⟨.polynomial 22,[65, 9, 39],⟨areaIndex (0,4,5),true,(37319/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(37319/125000)⟩, ⟨areaIndex (0,1,3),true,(306671/1000000)⟩, ⟨areaIndex (3,5,7),true,(166379/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(213173/1000000)⟩, ⟨areaIndex (1,3,7),true,(120671/1000000)⟩, ⟨areaIndex (0,4,7),true,(39309/250000)⟩,
   ⟨areaIndex (1,5,7),true,(221019/1000000)⟩, ⟨areaIndex (4,7,8),true,(4489/40000)⟩, ⟨areaIndex (1,2,7),true,(10323/100000)⟩,
   ⟨areaIndex (1,5,8),true,(50211/200000)⟩, ⟨areaIndex (0,5,8),true,(14069/125000)⟩, ⟨areaIndex (0,2,5),true,(146589/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[8, 55, 45],⟨areaIndex (1,2,8),true,(28923/100000)⟩⟩, .regular ⟨.polynomial 24,[58, 56, 8],⟨areaIndex (1,4,8),true,(11929/40000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 43, 42],⟨areaIndex (3,4,5),true,(156371/500000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (0,2,5),true,(37319/125000)⟩⟩,
   .regular ⟨.polynomial 27,[1],⟨areaIndex (2,3,5),false,(343629/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[43, 9, 73, 78, 71, 3, 17],⟨areaIndex (4,7,8),true,(64107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[43, 63, 11, 79, 78, 21, 60],⟨areaIndex (2,3,7),true,(184051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[43, 0, 75, 23, 7, 58, 4],⟨areaIndex (4,5,7),true,(180613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[44, 1, 76, 24, 18, 55, 49],⟨areaIndex (5,7,8),true,(4969/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[42, 49, 19, 75, 41, 40],⟨areaIndex (0,8,9),false,(382367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 49, 74, 75, 85, 9, 71],⟨areaIndex (1,2,7),true,(116863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,3, false⟩,[41, 3, 17, 68, 71, 70],⟨areaIndex (1,3,7),true,(138531/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(138531/1000000)⟩, ⟨areaIndex (1,2,7),true,(116863/1000000)⟩, ⟨areaIndex (0,8,9),false,(382367/500000)⟩,
   ⟨areaIndex (5,7,8),true,(4969/40000)⟩, ⟨areaIndex (4,5,7),true,(180613/500000)⟩, ⟨areaIndex (2,3,7),true,(184051/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(64107/500000)⟩, ⟨areaIndex (2,3,5),false,(343629/500000)⟩, ⟨areaIndex (0,2,5),true,(37319/125000)⟩,
   ⟨areaIndex (3,4,5),true,(156371/500000)⟩, ⟨areaIndex (1,4,8),true,(11929/40000)⟩, ⟨areaIndex (1,2,8),true,(28923/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[42, 4, 18, 69, 42],⟨areaIndex (1,5,7),false,(77459/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[43, 5, 19, 70, 28, 67, 66],⟨areaIndex (2,3,7),true,(24119/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,1,5, false⟩,[44, 54, 23, 12, 44],⟨areaIndex (1,5,8),false,(56287/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[45, 55, 24, 13, 30, 69, 68],⟨areaIndex (2,3,8),true,(279889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[46, 56, 25, 14, 79, 67],⟨areaIndex (2,4,8),true,(36321/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[47, 57, 26, 15, 79, 43],⟨areaIndex (2,5,8),false,(429331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[48, 58, 27, 16, 78, 15],⟨areaIndex (3,4,8),true,(141741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 21, 67, 5, 94, 20, 93],⟨areaIndex (0,1,7),true,(60957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[46, 12, 68, 23, 46],⟨areaIndex (2,4,7),false,(77459/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[47, 61, 68, 4, 17, 21],⟨areaIndex (0,5,8),true,(16497/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[48, 62, 69, 5, 85, 52],⟨areaIndex (1,4,8),false,(54867/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 14, 68, 71, 74, 6],⟨areaIndex (2,4,7),true,(110927/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(110927/500000)⟩, ⟨areaIndex (1,4,8),false,(54867/125000)⟩, ⟨areaIndex (0,5,8),true,(16497/125000)⟩,
   ⟨areaIndex (2,4,7),false,(77459/200000)⟩, ⟨areaIndex (0,1,7),true,(60957/500000)⟩, ⟨areaIndex (3,4,8),true,(141741/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(429331/1000000)⟩, ⟨areaIndex (2,4,8),true,(36321/125000)⟩, ⟨areaIndex (2,3,8),true,(279889/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(56287/125000)⟩, ⟨areaIndex (2,3,7),true,(24119/125000)⟩, ⟨areaIndex (1,5,7),false,(77459/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[6, 15, 69, 72, 78, 21, 5],⟨areaIndex (3,4,7),true,(1469/8000)⟩⟩, .regular ⟨.polynomial 28,[80, 16],⟨areaIndex (1,4,5),true,(28963/40000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 94, 14],⟨areaIndex (0,1,3),true,(70689/200000)⟩⟩, .regular ⟨.polynomial 30,[93, 5, 67],⟨areaIndex (0,4,5),true,(39747/125000)⟩⟩,
   .regular ⟨.polynomial 31,[17, 83, 73],⟨areaIndex (1,2,8),true,(302863/1000000)⟩⟩, .regular ⟨.polynomial 32,[86, 84, 23],⟨areaIndex (1,4,8),true,(157107/500000)⟩⟩,
   .regular ⟨.polynomial 33,[78, 75, 21],⟨areaIndex (2,5,8),true,(12409/40000)⟩⟩, .regular ⟨.polynomial 3,[12, 72, 71],⟨areaIndex (3,4,5),true,(327741/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[95, 87, 3, 89, 9],⟨areaIndex (1,2,7),true,(61403/500000)⟩⟩, .regular ⟨.polynomial 6,[104, 81, 29, 9, 59],⟨areaIndex (0,2,7),true,(159783/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[88, 80, 86, 85, 29],⟨areaIndex (2,4,9),true,(67241/500000)⟩⟩, .regular ⟨.polynomial 36,[106, 3, 7, 89, 61],⟨areaIndex (0,3,4),true,(345597/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(345597/1000000)⟩, ⟨areaIndex (2,4,9),true,(67241/500000)⟩, ⟨areaIndex (0,2,7),true,(159783/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(61403/500000)⟩, ⟨areaIndex (3,4,5),true,(327741/1000000)⟩, ⟨areaIndex (2,5,8),true,(12409/40000)⟩,
   ⟨areaIndex (1,4,8),true,(157107/500000)⟩, ⟨areaIndex (1,2,8),true,(302863/1000000)⟩, ⟨areaIndex (0,4,5),true,(39747/125000)⟩,
   ⟨areaIndex (0,1,3),true,(70689/200000)⟩, ⟨areaIndex (1,4,5),true,(28963/40000)⟩, ⟨areaIndex (3,4,7),true,(1469/8000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[99, 76, 6, 87, 66],⟨areaIndex (2,4,8),true,(304507/1000000)⟩⟩, .regular ⟨.polynomial 10,[97, 77, 7, 5, 67],⟨areaIndex (3,4,8),true,(153283/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[34, 78, 10, 7, 64],⟨areaIndex (0,5,8),true,(30043/200000)⟩⟩, .regular ⟨.polynomial 13,[101, 79, 13, 8, 65],⟨areaIndex (1,5,8),true,(143947/500000)⟩⟩,
   .regular ⟨.polynomial 38,[27, 19, 97, 88, 32],⟨areaIndex (1,2,7),false,(195651/500000)⟩⟩, .regular ⟨.polynomial 39,[95, 47, 9, 8, 94, 98, 67],⟨areaIndex (1,3,7),true,(72767/500000)⟩⟩,
   .regular ⟨.polynomial 16,[93, 97, 82, 9, 11, 99, 63],⟨areaIndex (1,5,7),true,(115541/500000)⟩⟩, .regular ⟨.polynomial 40,[16, 91, 1, 39, 111, 105, 38],⟨areaIndex (0,1,7),true,(1709/12500)⟩⟩,
   .regular ⟨.polynomial 17,[8, 92, 19, 40, 112, 95, 39],⟨areaIndex (0,4,7),true,(225807/1000000)⟩⟩, .regular ⟨.polynomial 19,[19, 90, 85, 12, 15, 93, 30],⟨areaIndex (2,4,7),true,(239801/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[117, 87, 18, 30, 42, 8, 72],⟨areaIndex (0,3,8),true,(120607/500000)⟩⟩, .regular ⟨.polynomial 42,[13, 115, 33],⟨areaIndex (0,2,3),true,(89147/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(89147/200000)⟩, ⟨areaIndex (0,3,8),true,(120607/500000)⟩, ⟨areaIndex (2,4,7),true,(239801/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(225807/1000000)⟩, ⟨areaIndex (0,1,7),true,(1709/12500)⟩, ⟨areaIndex (1,5,7),true,(115541/500000)⟩,
   ⟨areaIndex (1,3,7),true,(72767/500000)⟩, ⟨areaIndex (1,2,7),false,(195651/500000)⟩, ⟨areaIndex (1,5,8),true,(143947/500000)⟩,
   ⟨areaIndex (0,5,8),true,(30043/200000)⟩, ⟨areaIndex (3,4,8),true,(153283/1000000)⟩, ⟨areaIndex (2,4,8),true,(304507/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[114, 9, 88],⟨areaIndex (0,4,5),true,(67243/200000)⟩⟩, .regular ⟨.polynomial 43,[8, 106, 28],⟨areaIndex (1,2,4),false,(685597/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 105, 95],⟨areaIndex (1,2,8),true,(154403/500000)⟩⟩, .regular ⟨.polynomial 44,[81, 21, 91],⟨areaIndex (1,5,8),false,(434307/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[78, 21, 92],⟨areaIndex (2,4,8),false,(54787/125000)⟩⟩, .regular ⟨.polynomial 25,[15, 94, 93],⟨areaIndex (3,4,5),true,(339283/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (0,2,5),true,(67243/200000)⟩⟩, .regular ⟨.polynomial 27,[1],⟨areaIndex (2,3,5),false,(660717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[94, 14, 124, 12, 7, 30, 2],⟨areaIndex (4,5,7),true,(78807/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[95, 15, 125, 13, 123, 27, 19],⟨areaIndex (4,7,8),true,(69329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[95, 115, 13, 14, 10, 73, 112],⟨areaIndex (2,3,7),true,(38661/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[95, 0, 127, 25, 20, 28, 100],⟨areaIndex (5,7,8),true,(69857/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(69857/500000)⟩, ⟨areaIndex (2,3,7),true,(38661/200000)⟩, ⟨areaIndex (4,7,8),true,(69329/500000)⟩,
   ⟨areaIndex (4,5,7),true,(78807/200000)⟩, ⟨areaIndex (2,3,5),false,(660717/1000000)⟩, ⟨areaIndex (0,2,5),true,(67243/200000)⟩,
   ⟨areaIndex (3,4,5),true,(339283/1000000)⟩, ⟨areaIndex (2,4,8),false,(54787/125000)⟩, ⟨areaIndex (1,5,8),false,(434307/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(154403/500000)⟩, ⟨areaIndex (1,2,4),false,(685597/1000000)⟩, ⟨areaIndex (0,4,5),true,(67243/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[90, 3, 17, 117, 90],⟨areaIndex (1,5,7),false,(177243/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[91, 101, 21, 31, 136, 96, 95],⟨areaIndex (0,2,8),false,(87381/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[92, 102, 22, 32, 124, 88],⟨areaIndex (2,5,8),false,(206671/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[93, 103, 23, 33, 123, 9],⟨areaIndex (3,4,8),true,(157593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,1,2, false⟩,[41, 6, 119, 121, 127, 13],⟨areaIndex (1,2,7),true,(62033/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[91, 8, 113, 19, 136, 10],⟨areaIndex (0,2,7),true,(88441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[92, 9, 114, 20, 92],⟨areaIndex (2,4,7),false,(177243/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[93, 107, 36, 30, 12, 18],⟨areaIndex (0,5,8),true,(161101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[94, 108, 37, 31, 131, 98],⟨areaIndex (1,4,8),false,(407711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,5, false⟩,[6, 9, 114, 117, 6],⟨areaIndex (2,5,7),false,(45157/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 10, 115, 118, 124, 16, 6],⟨areaIndex (3,4,7),true,(198771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,8, true⟩,[8, 11, 116, 119, 18, 111],⟨areaIndex (4,7,8),false,(220143/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(220143/1000000)⟩, ⟨areaIndex (3,4,7),true,(198771/1000000)⟩, ⟨areaIndex (2,5,7),false,(45157/250000)⟩,
   ⟨areaIndex (1,4,8),false,(407711/1000000)⟩, ⟨areaIndex (0,5,8),true,(161101/1000000)⟩, ⟨areaIndex (2,4,7),false,(177243/500000)⟩,
   ⟨areaIndex (0,2,7),true,(88441/500000)⟩, ⟨areaIndex (1,2,7),true,(62033/500000)⟩, ⟨areaIndex (3,4,8),true,(157593/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(206671/500000)⟩, ⟨areaIndex (0,2,8),false,(87381/125000)⟩, ⟨areaIndex (1,5,7),false,(177243/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[127, 12],⟨areaIndex (1,4,5),true,(184891/250000)⟩⟩, .regular ⟨.polynomial 0,[118, 15],⟨areaIndex (2,4,5),true,(184627/250000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 142, 15],⟨areaIndex (0,2,3),true,(463187/1000000)⟩⟩, .regular ⟨.polynomial 30,[141, 7, 115],⟨areaIndex (0,4,5),true,(347101/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 131, 121],⟨areaIndex (1,2,8),true,(155033/500000)⟩⟩, .regular ⟨.polynomial 32,[134, 132, 19],⟨areaIndex (1,4,8),true,(162329/500000)⟩⟩,
   .regular ⟨.polynomial 33,[126, 123, 18],⟨areaIndex (2,5,8),true,(162857/500000)⟩⟩, .regular ⟨.polynomial 3,[15, 120, 119],⟨areaIndex (3,4,5),true,(343593/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 135, 137, 40, 11],⟨areaIndex (1,5,7),true,(46873/200000)⟩⟩, .regular ⟨.polynomial 48,[156, 46, 152, 142, 31],⟨areaIndex (0,2,9),true,(23551/200000)⟩⟩,
   .regular ⟨.polynomial 49,[157, 3, 27, 5, 20],⟨areaIndex (1,2,5),true,(96231/500000)⟩⟩, .regular ⟨.polynomial 50,[28, 48, 1, 9, 118],⟨areaIndex (2,5,9),true,(15707/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(15707/100000)⟩, ⟨areaIndex (1,2,5),true,(96231/500000)⟩, ⟨areaIndex (0,2,9),true,(23551/200000)⟩,
   ⟨areaIndex (1,5,7),true,(46873/200000)⟩, ⟨areaIndex (3,4,5),true,(343593/1000000)⟩, ⟨areaIndex (2,5,8),true,(162857/500000)⟩,
   ⟨areaIndex (1,4,8),true,(162329/500000)⟩, ⟨areaIndex (1,2,8),true,(155033/500000)⟩, ⟨areaIndex (0,4,5),true,(347101/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(463187/1000000)⟩, ⟨areaIndex (2,4,5),true,(184627/250000)⟩, ⟨areaIndex (1,4,5),true,(184891/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[138, 0, 136, 10, 28],⟨areaIndex (2,4,9),true,(17703/125000)⟩⟩, .regular ⟨.polynomial 51,[138, 127, 137, 5, 114],⟨areaIndex (3,5,9),true,(1857/6250)⟩⟩,
   .regular ⟨.polynomial 36,[157, 6, 10, 140, 112],⟨areaIndex (0,3,4),true,(364901/1000000)⟩⟩, .regular ⟨.polynomial 10,[147, 127, 9, 7, 117],⟨areaIndex (3,4,8),true,(81733/500000)⟩⟩,
   .regular ⟨.polynomial 12,[33, 128, 12, 9, 114],⟨areaIndex (0,5,8),true,(171503/1000000)⟩⟩, .regular ⟨.polynomial 38,[28, 22, 146, 137, 32],⟨areaIndex (1,2,7),false,(296957/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[147, 135, 145, 44, 18],⟨areaIndex (1,2,7),true,(8787/62500)⟩⟩, .regular ⟨.polynomial 52,[148, 31, 146, 34, 30],⟨areaIndex (4,7,8),true,(140029/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[140, 0, 137, 35, 25],⟨areaIndex (5,7,8),true,(8757/62500)⟩⟩, .regular ⟨.polynomial 15,[150, 46, 148, 6, 15, 161, 21],⟨areaIndex (0,1,3),true,(393207/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[148, 13, 14, 3, 147, 151, 120],⟨areaIndex (1,3,7),true,(157623/1000000)⟩⟩, .regular ⟨.polynomial 16,[21, 150, 135, 4, 16, 152, 42],⟨areaIndex (1,5,7),true,(255643/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(255643/1000000)⟩, ⟨areaIndex (1,3,7),true,(157623/1000000)⟩, ⟨areaIndex (0,1,3),true,(393207/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(8757/62500)⟩, ⟨areaIndex (4,7,8),true,(140029/1000000)⟩, ⟨areaIndex (1,2,7),true,(8787/62500)⟩,
   ⟨areaIndex (1,2,7),false,(296957/1000000)⟩, ⟨areaIndex (0,5,8),true,(171503/1000000)⟩, ⟨areaIndex (3,4,8),true,(81733/500000)⟩,
   ⟨areaIndex (0,3,4),true,(364901/1000000)⟩, ⟨areaIndex (3,5,9),true,(1857/6250)⟩, ⟨areaIndex (2,4,9),true,(17703/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[2, 144, 1, 41, 164, 13, 40],⟨areaIndex (0,1,7),true,(32529/200000)⟩⟩, .regular ⟨.polynomial 17,[10, 145, 26, 42, 165, 23, 41],⟨areaIndex (0,4,7),true,(256459/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[25, 143, 138, 7, 20, 146, 31],⟨areaIndex (1,5,8),true,(79021/250000)⟩⟩, .regular ⟨.polynomial 19,[26, 144, 139, 8, 21, 147, 47],⟨areaIndex (2,4,7),true,(257991/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[26, 168, 24, 41, 45, 29, 135],⟨areaIndex (3,5,7),true,(240763/1000000)⟩⟩, .regular ⟨.polynomial 22,[167, 12, 141],⟨areaIndex (0,4,5),true,(357503/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 159, 35],⟨areaIndex (1,2,4),false,(558443/1000000)⟩⟩, .regular ⟨.polynomial 55,[12, 7, 33],⟨areaIndex (1,2,5),true,(215607/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 159, 149],⟨areaIndex (1,2,8),true,(5103/15625)⟩⟩, .regular ⟨.polynomial 56,[162, 9, 48],⟨areaIndex (1,4,5),true,(371339/500000)⟩⟩,
   .regular ⟨.polynomial 24,[163, 161, 14],⟨areaIndex (1,4,8),true,(326029/1000000)⟩⟩, .regular ⟨.polynomial 57,[48, 155, 6],⟨areaIndex (2,3,5),true,(131767/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(131767/250000)⟩, ⟨areaIndex (1,4,8),true,(326029/1000000)⟩, ⟨areaIndex (1,4,5),true,(371339/500000)⟩,
   ⟨areaIndex (1,2,8),true,(5103/15625)⟩, ⟨areaIndex (1,2,5),true,(215607/1000000)⟩, ⟨areaIndex (1,2,4),false,(558443/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(357503/1000000)⟩, ⟨areaIndex (3,5,7),true,(240763/1000000)⟩, ⟨areaIndex (2,4,7),true,(257991/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(79021/250000)⟩, ⟨areaIndex (0,4,7),true,(256459/1000000)⟩, ⟨areaIndex (0,1,7),true,(32529/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 58,[52, 135, 22],⟨areaIndex (2,5,9),false,(512793/1000000)⟩⟩, .regular ⟨.polynomial 59,[9, 157, 52],⟨areaIndex (2,4,5),true,(372513/500000)⟩⟩,
   .regular ⟨.polynomial 60,[158, 155, 17],⟨areaIndex (2,5,8),true,(10191/31250)⟩⟩, .regular ⟨.polynomial 25,[23, 152, 151],⟨areaIndex (3,4,5),true,(174733/500000)⟩⟩,
   .regular ⟨.polynomial 26,[10],⟨areaIndex (0,2,5),true,(357503/1000000)⟩⟩, .regular ⟨.polynomial 27,[1],⟨areaIndex (2,3,5),false,(325267/500000)⟩⟩,
   .regular ⟨.polynomial 27,[6],⟨areaIndex (3,4,5),false,(118233/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[153, 20, 183, 18, 13, 9, 3],⟨areaIndex (4,5,7),true,(409417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[154, 21, 184, 19, 182, 9, 28],⟨areaIndex (4,7,8),true,(145499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[154, 174, 19, 20, 42, 132, 171],⟨areaIndex (2,3,7),true,(48983/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[154, 0, 186, 52, 29, 7, 159],⟨areaIndex (5,7,8),true,(7419/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[149, 3, 23, 176, 149],⟨areaIndex (1,5,7),false,(10597/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(10597/31250)⟩, ⟨areaIndex (5,7,8),true,(7419/50000)⟩, ⟨areaIndex (2,3,7),true,(48983/250000)⟩,
   ⟨areaIndex (4,7,8),true,(145499/1000000)⟩, ⟨areaIndex (4,5,7),true,(409417/1000000)⟩, ⟨areaIndex (3,4,5),false,(118233/250000)⟩,
   ⟨areaIndex (2,3,5),false,(325267/500000)⟩, ⟨areaIndex (0,2,5),true,(357503/1000000)⟩, ⟨areaIndex (3,4,5),true,(174733/500000)⟩,
   ⟨areaIndex (2,5,8),true,(10191/31250)⟩, ⟨areaIndex (2,4,5),true,(372513/500000)⟩, ⟨areaIndex (2,5,9),false,(512793/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,1,5, false⟩,[150, 160, 21, 13, 150],⟨areaIndex (1,5,8),false,(105623/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[151, 161, 22, 14, 136, 175, 13],⟨areaIndex (2,3,8),true,(74933/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[152, 162, 23, 15, 185, 12],⟨areaIndex (2,4,8),true,(319229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[153, 163, 24, 16, 19, 149],⟨areaIndex (2,5,8),false,(79733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[154, 164, 25, 17, 184, 12],⟨areaIndex (3,4,8),true,(83151/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[151, 9, 173, 25, 196, 12],⟨areaIndex (0,2,7),true,(47669/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, true⟩,[152, 10, 174, 26, 13, 24],⟨areaIndex (0,5,7),true,(213441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[153, 11, 175, 27, 153],⟨areaIndex (2,4,7),false,(10597/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[154, 168, 17, 5, 15, 26],⟨areaIndex (0,5,8),true,(178051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[155, 169, 18, 6, 192, 159],⟨areaIndex (1,4,8),false,(24489/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[156, 170, 19, 7, 156],⟨areaIndex (2,4,8),false,(422409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[157, 171, 20, 8, 156, 22],⟨areaIndex (2,8,9),false,(180317/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(180317/500000)⟩, ⟨areaIndex (2,4,8),false,(422409/1000000)⟩, ⟨areaIndex (1,4,8),false,(24489/62500)⟩,
   ⟨areaIndex (0,5,8),true,(178051/1000000)⟩, ⟨areaIndex (2,4,7),false,(10597/31250)⟩, ⟨areaIndex (0,5,7),true,(213441/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(47669/250000)⟩, ⟨areaIndex (3,4,8),true,(83151/500000)⟩, ⟨areaIndex (2,5,8),false,(79733/200000)⟩,
   ⟨areaIndex (2,4,8),true,(319229/1000000)⟩, ⟨areaIndex (2,3,8),true,(74933/250000)⟩, ⟨areaIndex (1,5,8),false,(105623/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,5, false⟩,[8, 13, 177, 180, 8],⟨areaIndex (2,5,7),false,(31457/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[9, 14, 178, 181, 187, 21, 8],⟨areaIndex (3,4,7),true,(204857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,8, true⟩,[10, 15, 179, 182, 3, 174],⟨areaIndex (4,7,8),false,(203637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[20, 175, 176, 10, 203, 37, 8],⟨areaIndex (0,7,8),true,(33499/200000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 204, 18],⟨areaIndex (0,2,3),true,(59951/125000)⟩⟩, .regular ⟨.polynomial 30,[203, 8, 177],⟨areaIndex (0,4,5),true,(364051/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[195, 42, 22],⟨areaIndex (1,4,5),true,(37903/50000)⟩⟩, .regular ⟨.polynomial 32,[196, 194, 22],⟨areaIndex (1,4,8),true,(331499/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 195, 23],⟨areaIndex (1,4,7),false,(6133/40000)⟩⟩, .regular ⟨.polynomial 62,[23, 189, 40],⟨areaIndex (2,3,5),true,(105939/200000)⟩⟩,
   .regular ⟨.polynomial 63,[42, 190, 26],⟨areaIndex (2,4,5),true,(95051/125000)⟩⟩, .regular ⟨.polynomial 33,[191, 188, 24],⟨areaIndex (2,5,8),true,(16719/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(16719/50000)⟩, ⟨areaIndex (2,4,5),true,(95051/125000)⟩, ⟨areaIndex (2,3,5),true,(105939/200000)⟩,
   ⟨areaIndex (1,4,7),false,(6133/40000)⟩, ⟨areaIndex (1,4,8),true,(331499/1000000)⟩, ⟨areaIndex (1,4,5),true,(37903/50000)⟩,
   ⟨areaIndex (0,4,5),true,(364051/1000000)⟩, ⟨areaIndex (0,2,3),true,(59951/125000)⟩, ⟨areaIndex (0,7,8),true,(33499/200000)⟩,
   ⟨areaIndex (4,7,8),false,(203637/1000000)⟩, ⟨areaIndex (3,4,7),true,(204857/1000000)⟩, ⟨areaIndex (2,5,7),false,(31457/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 3,[19, 185, 184],⟨areaIndex (3,4,5),true,(176151/500000)⟩⟩, .regular ⟨.polynomial 48,[220, 60, 216, 206, 42],⟨areaIndex (0,2,9),true,(145757/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[181, 32, 33, 200, 3],⟨areaIndex (0,2,3),false,(645419/1000000)⟩⟩, .regular ⟨.polynomial 50,[34, 62, 1, 4, 182],⟨areaIndex (2,5,9),true,(191873/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[43, 200, 209, 26, 16],⟨areaIndex (1,2,3),true,(32303/200000)⟩⟩, .regular ⟨.polynomial 35,[203, 1, 201, 6, 35],⟨areaIndex (2,4,9),true,(3109/20000)⟩⟩,
   .regular ⟨.polynomial 36,[221, 5, 12, 204, 176],⟨areaIndex (0,3,4),true,(187843/500000)⟩⟩, .regular ⟨.polynomial 66,[8, 193, 1, 6, 175],⟨areaIndex (2,3,4),true,(159583/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[39, 192, 14, 8, 178],⟨areaIndex (0,5,8),true,(36833/200000)⟩⟩, .regular ⟨.polynomial 67,[55, 208, 17, 210, 18],⟨areaIndex (0,1,7),true,(193617/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[34, 26, 211, 202, 38],⟨areaIndex (1,2,7),false,(129871/500000)⟩⟩, .regular ⟨.polynomial 14,[212, 200, 210, 55, 20],⟨areaIndex (1,2,7),true,(32059/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(32059/200000)⟩, ⟨areaIndex (1,2,7),false,(129871/500000)⟩, ⟨areaIndex (0,1,7),true,(193617/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(36833/200000)⟩, ⟨areaIndex (2,3,4),true,(159583/1000000)⟩, ⟨areaIndex (0,3,4),true,(187843/500000)⟩,
   ⟨areaIndex (2,4,9),true,(3109/20000)⟩, ⟨areaIndex (1,2,3),true,(32303/200000)⟩, ⟨areaIndex (2,5,9),true,(191873/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(645419/1000000)⟩, ⟨areaIndex (0,2,9),true,(145757/1000000)⟩, ⟨areaIndex (3,4,5),true,(176151/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 52,[213, 37, 211, 40, 36],⟨areaIndex (4,7,8),true,(152977/1000000)⟩⟩, .regular ⟨.polynomial 53,[205, 0, 202, 41, 29],⟨areaIndex (5,7,8),true,(154237/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 62, 13, 2, 16, 215, 184],⟨areaIndex (1,3,7),true,(1393/8000)⟩⟩, .regular ⟨.polynomial 16,[16, 214, 199, 3, 15, 216, 28],⟨areaIndex (1,5,7),true,(138163/500000)⟩⟩,
   .regular ⟨.polynomial 68,[15, 215, 200, 1, 201, 217, 40],⟨areaIndex (3,4,8),true,(169879/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 209, 27, 48, 229, 18, 47],⟨areaIndex (0,4,7),true,(54999/200000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 18, 5, 49, 228, 210, 188],⟨areaIndex (0,7,8),true,(23067/125000)⟩⟩, .regular ⟨.polynomial 19,[24, 208, 203, 7, 23, 211, 35],⟨areaIndex (1,5,8),true,(13711/40000)⟩⟩,
   .regular ⟨.polynomial 19,[25, 209, 204, 8, 24, 212, 43],⟨areaIndex (2,4,7),true,(275121/1000000)⟩⟩, .regular ⟨.polynomial 54,[22, 233, 27, 47, 52, 31, 200],⟨areaIndex (3,5,7),true,(255827/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[237, 207, 28, 44, 53, 5, 192],⟨areaIndex (0,3,8),true,(282911/1000000)⟩⟩, .regular ⟨.polynomial 70,[41, 4, 212],⟨areaIndex (0,2,8),true,(117053/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(117053/250000)⟩, ⟨areaIndex (0,3,8),true,(282911/1000000)⟩, ⟨areaIndex (3,5,7),true,(255827/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(275121/1000000)⟩, ⟨areaIndex (1,5,8),true,(13711/40000)⟩, ⟨areaIndex (0,7,8),true,(23067/125000)⟩,
   ⟨areaIndex (0,4,7),true,(54999/200000)⟩, ⟨areaIndex (3,4,8),true,(169879/1000000)⟩, ⟨areaIndex (1,5,7),true,(138163/500000)⟩,
   ⟨areaIndex (1,3,7),true,(1393/8000)⟩, ⟨areaIndex (5,7,8),true,(154237/1000000)⟩, ⟨areaIndex (4,7,8),true,(152977/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 22,[234, 15, 208],⟨areaIndex (0,4,5),true,(74033/200000)⟩⟩, .regular ⟨.polynomial 71,[13, 28, 4],⟨areaIndex (1,2,4),true,(282091/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 227, 42],⟨areaIndex (1,2,4),false,(252923/500000)⟩⟩, .regular ⟨.polynomial 55,[15, 11, 38],⟨areaIndex (1,2,5),true,(34917/125000)⟩⟩,
   .regular ⟨.polynomial 56,[229, 12, 56],⟨areaIndex (1,4,5),true,(778743/1000000)⟩⟩, .regular ⟨.polynomial 24,[230, 228, 16],⟨areaIndex (1,4,8),true,(338977/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[56, 222, 8],⟨areaIndex (2,3,5),true,(544759/1000000)⟩⟩, .regular ⟨.polynomial 59,[10, 223, 59],⟨areaIndex (2,4,5),true,(388769/500000)⟩⟩,
   .regular ⟨.polynomial 60,[224, 221, 18],⟨areaIndex (2,5,8),true,(340237/1000000)⟩⟩, .regular ⟨.polynomial 25,[16, 218, 217],⟨areaIndex (3,4,5),true,(355879/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (0,2,5),true,(74033/200000)⟩⟩, .regular ⟨.polynomial 27,[1],⟨areaIndex (2,3,5),false,(644121/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(644121/1000000)⟩, ⟨areaIndex (0,2,5),true,(74033/200000)⟩, ⟨areaIndex (3,4,5),true,(355879/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(340237/1000000)⟩, ⟨areaIndex (2,4,5),true,(388769/500000)⟩, ⟨areaIndex (2,3,5),true,(544759/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(338977/1000000)⟩, ⟨areaIndex (1,4,5),true,(778743/1000000)⟩, ⟨areaIndex (1,2,5),true,(34917/125000)⟩,
   ⟨areaIndex (1,2,4),false,(252923/500000)⟩, ⟨areaIndex (1,2,4),true,(282091/1000000)⟩, ⟨areaIndex (0,4,5),true,(74033/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 72,[28],⟨areaIndex (2,4,5),false,(840417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[219, 22, 249, 27, 12, 8, 3],⟨areaIndex (4,5,7),true,(211067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[219, 239, 20, 28, 45, 33, 30],⟨areaIndex (2,3,7),true,(50997/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[36, 0, 251, 57, 30, 6, 224],⟨areaIndex (5,7,8),true,(78719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[214, 2, 24, 241, 214],⟨areaIndex (1,5,7),false,(326387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,1,5, false⟩,[215, 225, 21, 11, 215],⟨areaIndex (1,5,8),false,(51193/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[216, 226, 22, 12, 37, 34, 11],⟨areaIndex (2,3,8),true,(314951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[217, 227, 23, 13, 17, 11],⟨areaIndex (2,4,8),true,(172189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[218, 228, 24, 14, 16, 7],⟨areaIndex (2,5,8),false,(378137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[219, 229, 25, 15, 249, 11],⟨areaIndex (3,4,8),true,(87131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[9, 8, 238, 25, 9],⟨areaIndex (2,4,7),false,(325283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[10, 231, 14, 3, 12, 22],⟨areaIndex (0,5,8),true,(9541/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(9541/50000)⟩, ⟨areaIndex (2,4,7),false,(325283/1000000)⟩, ⟨areaIndex (3,4,8),true,(87131/500000)⟩,
   ⟨areaIndex (2,5,8),false,(378137/1000000)⟩, ⟨areaIndex (2,4,8),true,(172189/500000)⟩, ⟨areaIndex (2,3,8),true,(314951/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(51193/125000)⟩, ⟨areaIndex (1,5,7),false,(326387/1000000)⟩, ⟨areaIndex (5,7,8),true,(78719/500000)⟩,
   ⟨areaIndex (2,3,7),true,(50997/250000)⟩, ⟨areaIndex (4,5,7),true,(211067/500000)⟩, ⟨areaIndex (2,4,5),false,(840417/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[11, 232, 15, 4, 11],⟨areaIndex (2,4,8),false,(20359/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[4, 9, 238, 241, 14, 25],⟨areaIndex (0,2,7),true,(12887/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[5, 10, 239, 242, 229, 25, 260],⟨areaIndex (0,4,7),false,(156839/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 11, 240, 243, 20, 8],⟨areaIndex (2,3,7),true,(211439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 12, 241, 244, 20, 8],⟨areaIndex (2,4,7),true,(137963/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 13, 242, 245, 45, 19, 7],⟨areaIndex (3,4,7),true,(21147/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[9, 14, 243, 246, 18, 239],⟨areaIndex (3,5,7),false,(60883/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,8, true⟩,[10, 15, 244, 247, 6, 239],⟨areaIndex (4,7,8),false,(92011/500000)⟩⟩,
   .regular ⟨.polynomial 73,[6, 38, 3],⟨areaIndex (0,2,4),true,(757113/1000000)⟩⟩, .regular ⟨.polynomial 74,[7, 38, 246],⟨areaIndex (0,2,8),true,(30233/62500)⟩⟩,
   .regular ⟨.polynomial 30,[268, 10, 242],⟨areaIndex (0,4,5),true,(18841/50000)⟩⟩, .regular ⟨.polynomial 61,[260, 43, 21],⟨areaIndex (1,4,5),true,(39573/50000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(39573/50000)⟩, ⟨areaIndex (0,4,5),true,(18841/50000)⟩, ⟨areaIndex (0,2,8),true,(30233/62500)⟩,
   ⟨areaIndex (0,2,4),true,(757113/1000000)⟩, ⟨areaIndex (4,7,8),false,(92011/500000)⟩, ⟨areaIndex (3,5,7),false,(60883/200000)⟩,
   ⟨areaIndex (3,4,7),true,(21147/100000)⟩, ⟨areaIndex (2,4,7),true,(137963/500000)⟩, ⟨areaIndex (2,3,7),true,(211439/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(156839/500000)⟩, ⟨areaIndex (0,2,7),true,(12887/62500)⟩, ⟨areaIndex (2,4,8),false,(20359/50000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 62,[8, 252, 38],⟨areaIndex (2,3,5),true,(280133/500000)⟩⟩, .regular ⟨.polynomial 63,[8, 253, 23],⟨areaIndex (2,4,5),true,(39553/50000)⟩⟩,
   .regular ⟨.polynomial 33,[254, 251, 22],⟨areaIndex (2,5,8),true,(171719/500000)⟩⟩, .regular ⟨.polynomial 3,[17, 248, 247],⟨areaIndex (3,4,5),true,(180131/500000)⟩⟩,
   .regular ⟨.polynomial 48,[283, 58, 7, 269, 37],⟨areaIndex (0,2,9),true,(6711/40000)⟩⟩, .regular ⟨.polynomial 64,[244, 29, 30, 57, 3],⟨areaIndex (0,2,3),false,(122107/200000)⟩⟩,
   .regular ⟨.polynomial 75,[9, 262, 1, 58, 0],⟨areaIndex (2,4,9),true,(7959/50000)⟩⟩, .regular ⟨.polynomial 76,[32, 256, 9, 259, 22],⟨areaIndex (0,2,7),true,(26251/125000)⟩⟩,
   .regular ⟨.polynomial 77,[40, 1, 273, 6, 41],⟨areaIndex (2,5,9),true,(116669/500000)⟩⟩, .regular ⟨.polynomial 35,[61, 0, 265, 7, 33],⟨areaIndex (2,4,9),true,(6881/40000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 259, 26, 262, 25],⟨areaIndex (2,4,7),true,(69813/250000)⟩⟩, .regular ⟨.polynomial 36,[14, 7, 12, 63, 34],⟨areaIndex (0,3,4),true,(49513/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(49513/125000)⟩, ⟨areaIndex (2,4,7),true,(69813/250000)⟩, ⟨areaIndex (2,4,9),true,(6881/40000)⟩,
   ⟨areaIndex (2,5,9),true,(116669/500000)⟩, ⟨areaIndex (0,2,7),true,(26251/125000)⟩, ⟨areaIndex (2,4,9),true,(7959/50000)⟩,
   ⟨areaIndex (0,2,3),false,(122107/200000)⟩, ⟨areaIndex (0,2,9),true,(6711/40000)⟩, ⟨areaIndex (3,4,5),true,(180131/500000)⟩,
   ⟨areaIndex (2,5,8),true,(171719/500000)⟩, ⟨areaIndex (2,4,5),true,(39553/50000)⟩, ⟨areaIndex (2,3,5),true,(280133/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 66,[10, 258, 2, 8, 240],⟨areaIndex (2,3,4),true,(172377/1000000)⟩⟩, .regular ⟨.polynomial 78,[38, 9, 14, 12, 36],⟨areaIndex (0,3,5),true,(204943/500000)⟩⟩,
   .regular ⟨.polynomial 79,[39, 36, 15, 266, 37],⟨areaIndex (0,5,7),true,(227629/1000000)⟩⟩, .regular ⟨.polynomial 12,[40, 259, 16, 12, 38],⟨areaIndex (0,5,8),true,(3899/20000)⟩⟩,
   .regular ⟨.polynomial 80,[8, 22, 288, 5, 25],⟨areaIndex (2,3,7),true,(56093/250000)⟩⟩, .regular ⟨.polynomial 14,[278, 266, 276, 6, 21],⟨areaIndex (1,2,7),true,(94063/500000)⟩⟩,
   .regular ⟨.polynomial 52,[279, 38, 277, 40, 22],⟨areaIndex (1,5,7),true,(2929/10000)⟩⟩, .regular ⟨.polynomial 15,[280, 56, 278, 7, 49, 291, 23],⟨areaIndex (0,1,3),true,(514467/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[7, 5, 16, 12, 18, 292, 29],⟨areaIndex (2,3,5),true,(600821/1000000)⟩⟩, .regular ⟨.polynomial 82,[26, 262, 7, 282, 293, 21, 6],⟨areaIndex (1,3,4),false,(421517/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 3, 18, 4, 1, 283, 45],⟨areaIndex (1,3,7),true,(103603/500000)⟩⟩, .regular ⟨.polynomial 16,[34, 42, 21, 282, 267, 5, 20],⟨areaIndex (1,4,7),false,(12181/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(12181/100000)⟩, ⟨areaIndex (1,3,7),true,(103603/500000)⟩, ⟨areaIndex (1,3,4),false,(421517/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(600821/1000000)⟩, ⟨areaIndex (0,1,3),true,(514467/1000000)⟩, ⟨areaIndex (1,5,7),true,(2929/10000)⟩,
   ⟨areaIndex (1,2,7),true,(94063/500000)⟩, ⟨areaIndex (2,3,7),true,(56093/250000)⟩, ⟨areaIndex (0,5,8),true,(3899/20000)⟩,
   ⟨areaIndex (0,5,7),true,(227629/1000000)⟩, ⟨areaIndex (0,3,5),true,(204943/500000)⟩, ⟨areaIndex (2,3,4),true,(172377/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 16,[22, 283, 268, 6, 21, 285, 35],⟨areaIndex (1,5,7),true,(302087/1000000)⟩⟩, .regular ⟨.polynomial 68,[21, 284, 269, 2, 270, 286, 44],⟨areaIndex (3,4,8),true,(5881/31250)⟩⟩,
   .regular ⟨.polynomial 40,[6, 278, 3, 51, 298, 58, 50],⟨areaIndex (0,1,7),true,(233689/1000000)⟩⟩, .regular ⟨.polynomial 17,[15, 279, 33, 52, 299, 25, 51],⟨areaIndex (0,4,7),true,(146467/500000)⟩⟩,
   .regular ⟨.polynomial 19,[28, 277, 272, 10, 58, 280, 41],⟨areaIndex (1,5,8),true,(376983/1000000)⟩⟩, .regular ⟨.polynomial 19,[29, 278, 273, 11, 59, 281, 47],⟨areaIndex (2,4,7),true,(299421/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[22, 302, 13],⟨areaIndex (0,2,3),true,(26369/50000)⟩⟩, .regular ⟨.polynomial 22,[301, 15, 275],⟨areaIndex (0,4,5),true,(7619/20000)⟩⟩,
   .regular ⟨.polynomial 71,[14, 8, 2],⟨areaIndex (1,2,4),true,(365737/1000000)⟩⟩, .regular ⟨.polynomial 44,[267, 4, 277],⟨areaIndex (1,4,8),false,(185769/500000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 286, 56],⟨areaIndex (2,4,5),true,(162911/200000)⟩⟩, .regular ⟨.polynomial 25,[9, 280, 279],⟨areaIndex (3,4,5),true,(23387/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(23387/62500)⟩, ⟨areaIndex (2,4,5),true,(162911/200000)⟩, ⟨areaIndex (1,4,8),false,(185769/500000)⟩,
   ⟨areaIndex (1,2,4),true,(365737/1000000)⟩, ⟨areaIndex (0,4,5),true,(7619/20000)⟩, ⟨areaIndex (0,2,3),true,(26369/50000)⟩,
   ⟨areaIndex (2,4,7),true,(299421/1000000)⟩, ⟨areaIndex (1,5,8),true,(376983/1000000)⟩, ⟨areaIndex (0,4,7),true,(146467/500000)⟩,
   ⟨areaIndex (0,1,7),true,(233689/1000000)⟩, ⟨areaIndex (3,4,8),true,(5881/31250)⟩, ⟨areaIndex (1,5,7),true,(302087/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.support 83 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [3, 14] ⟨areaIndex (1,2,3),true,(107519/500000)⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[278, 298, 9, 10, 6, 0, 24],⟨areaIndex (2,3,7),true,(239089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[32, 0, 310, 30, 6, 3, 2],⟨areaIndex (4,5,7),true,(110979/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,8, false⟩,[273, 0, 14, 300, 5, 10],⟨areaIndex (1,7,8),false,(11603/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(11603/125000)⟩, ⟨areaIndex (4,5,7),true,(110979/250000)⟩, ⟨areaIndex (2,3,7),true,(239089/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(107519/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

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
  exact false_of_endpoints (l := 299) (u := 0)
    (index := areaIndex (1,7,8)) (low := (93/1000))
    (high := (11603/125000)) hb23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmpStage1
