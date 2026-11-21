module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/rmpmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((483701/1000000),(701079/1000000)), ((334037/1000000),(533763/1000000)), ((755307/1000000),(833697/1000000)), ((320697/500000),(797877/1000000)), ((755307/1000000),(833697/1000000)), ((391311/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((169477/500000),(519729/1000000)), ((163327/500000),(516571/1000000)), ((177643/500000),(317107/500000)), ((632727/1000000),(207237/250000)), ((938841/1000000),(1)), ((11933/50000),(215553/500000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) true, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(244693/1000000)⟩, ⟨areaIndex (2,4,5),false,(833697/1000000)⟩, ⟨areaIndex (2,3,5),false,(847335083239/1000000000000)⟩,
   ⟨areaIndex (2,3,4),false,(244693/1000000)⟩, ⟨areaIndex (1,4,7),false,(174873103157/500000000000)⟩, ⟨areaIndex (1,4,5),false,(833697/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(19813906691/50000000000)⟩, ⟨areaIndex (1,3,5),false,(932483439449/1000000000000)⟩, ⟨areaIndex (0,4,7),false,(233757455817/500000000000)⟩,
   ⟨areaIndex (0,3,4),false,(397192373249/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(497166503289/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(594601334173/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(833697/1000000)⟩, ⟨areaIndex (0,2,3),false,(390889601103/500000000000)⟩, ⟨areaIndex (0,1,8),false,(512885857953/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(275581303137/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(372020214393/500000000000)⟩, ⟨areaIndex (0,1,3),false,(376373095437/500000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(152664916761/1000000000000)⟩,
   ⟨areaIndex (2,7,9),true,(6829831941/62500000000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(117789/500000)⟩, ⟨areaIndex (2,4,5),true,(755307/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(232492191453/1000000000000)⟩, ⟨areaIndex (2,3,7),true,(115514131477/500000000000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(166303/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(13887838503/31250000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(176809929759/250000000000)⟩, ⟨areaIndex (1,3,4),true,(113463279941/500000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(17522108811/125000000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(10836575523/62500000000)⟩, ⟨areaIndex (1,2,4),true,(27693/125000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(60568973409/125000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(200643653813/1000000000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(755307/1000000)⟩, ⟨areaIndex (0,2,3),true,(602807626751/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(13395131793/125000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (244693/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (833697/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (847335083239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (244693/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) true false
      [((1),[4, 9]), ((-1),[1, 9]), ((-1),[8]), ((1),[1])] (174873103157/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (833697/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,7) true false
      [((1),[9]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[1, 3])] (19813906691/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (932483439449/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (233757455817/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (397192373249/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (497166503289/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (594601334173/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (833697/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (390889601103/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (512885857953/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (275581303137/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (372020214393/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (376373095437/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,5) true true
      [((-1),[4, 5]), ((1),[3, 4]), ((1),[5]), ((-1),[])] (152664916761/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false true
      [((1),[8, 13]), ((-1),[2, 13]), ((-1),[9, 12]), ((1),[2, 9])] (6829831941/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,7) true true
      [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2])] (117789/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (755307/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (232492191453/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true true
      [((-1),[9]), ((1),[2, 9]), ((1),[3, 8]), ((-1),[2, 3])] (115514131477/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (166303/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (13887838503/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (176809929759/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (113463279941/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (17522108811/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (10836575523/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (27693/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (60568973409/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,9) false true
      [((1),[13]), ((-1),[0]), ((-1),[3, 12]), ((1),[0, 12])] (200643653813/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (755307/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (602807626751/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (13395131793/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨0,1,3,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨1,0,4,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨4,0,1,7,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 1 2 4 5 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 2 1 4 7 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 0 3 1 2 7 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 4 1 2 5 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 7 2 3 4 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 8 2 3 4 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 0 9 2 4 5 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 0 9 2 5 7 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 4 0 2 5 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 4 0 3 7 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 1 7 0 3 5 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 5 0 1 4 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 5 1 3 4 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 5 1 3 7 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 5 1 4 7 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 9 0 1 4 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 3 5 1 4 7 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 3 9 0 1 4 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 7 8 0 1 2 4

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,1,4,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,1,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,2,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,2,7,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,3,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,4,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (2,5,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (3,5,8,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[53, 44, 24],⟨areaIndex (0,2,9),true,(295277/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 32, 27],⟨areaIndex (3,5,7),false,(523307/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 32, 22],⟨areaIndex (2,5,8),false,(521843/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 30, 29],⟨areaIndex (4,5,7),false,(505119/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 56, 61, 59, 16],⟨areaIndex (0,1,3),true,(537661/1000000)⟩⟩, .regular ⟨.polynomial 5,[63, 56, 61, 60, 22],⟨areaIndex (0,2,5),true,(114193/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[64, 54, 63, 59, 18],⟨areaIndex (0,1,7),true,(56639/500000)⟩⟩, .regular ⟨.polynomial 7,[64, 58, 22, 16, 24],⟨areaIndex (0,4,5),true,(111813/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 55, 65, 58, 17],⟨areaIndex (0,1,8),true,(57677/200000)⟩⟩, .regular ⟨.polynomial 9,[64, 56, 63, 59, 18],⟨areaIndex (0,2,8),true,(317993/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[65, 54, 63, 59, 20],⟨areaIndex (0,3,7),true,(150293/1000000)⟩⟩, .regular ⟨.polynomial 11,[68, 45, 4, 47, 25],⟨areaIndex (1,4,7),true,(146381/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(146381/1000000)⟩, ⟨areaIndex (0,3,7),true,(150293/1000000)⟩, ⟨areaIndex (0,2,8),true,(317993/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(57677/200000)⟩, ⟨areaIndex (0,4,5),true,(111813/1000000)⟩, ⟨areaIndex (0,1,7),true,(56639/500000)⟩,
   ⟨areaIndex (0,2,5),true,(114193/1000000)⟩, ⟨areaIndex (0,1,3),true,(537661/1000000)⟩, ⟨areaIndex (4,5,7),false,(505119/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(521843/1000000)⟩, ⟨areaIndex (3,5,7),false,(523307/1000000)⟩, ⟨areaIndex (0,2,9),true,(295277/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[66, 41, 11, 45, 25],⟨areaIndex (2,4,9),true,(152663/1000000)⟩⟩, .regular ⟨.polynomial 13,[67, 39, 7, 40, 14],⟨areaIndex (0,2,7),true,(116523/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 43, 53, 47, 14],⟨areaIndex (1,2,3),true,(9213/62500)⟩⟩, .regular ⟨.polynomial 15,[70, 36, 67, 44, 18],⟨areaIndex (0,3,9),true,(167573/500000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 37, 54, 45, 19],⟨areaIndex (1,3,9),true,(2223/15625)⟩⟩, .regular ⟨.polynomial 17,[49, 38, 46, 40, 20],⟨areaIndex (3,5,9),true,(32179/100000)⟩⟩,
   .regular ⟨.polynomial 18,[75, 37, 65, 6, 26],⟨areaIndex (1,4,8),true,(41793/250000)⟩⟩, .regular ⟨.polynomial 19,[11, 46, 67, 47, 31],⟨areaIndex (4,5,7),true,(284361/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[76, 52, 71, 62, 27],⟨areaIndex (0,2,5),true,(30273/250000)⟩⟩, .regular ⟨.polynomial 21,[77, 3, 72, 56, 28],⟨areaIndex (0,5,9),true,(165061/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 41, 70, 56, 26],⟨areaIndex (0,7,8),true,(104309/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 81, 49, 80, 50, 79, 24],⟨areaIndex (0,1,7),true,(70123/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(70123/500000)⟩, ⟨areaIndex (0,7,8),true,(104309/1000000)⟩, ⟨areaIndex (0,5,9),true,(165061/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(30273/250000)⟩, ⟨areaIndex (4,5,7),true,(284361/1000000)⟩, ⟨areaIndex (1,4,8),true,(41793/250000)⟩,
   ⟨areaIndex (3,5,9),true,(32179/100000)⟩, ⟨areaIndex (1,3,9),true,(2223/15625)⟩, ⟨areaIndex (0,3,9),true,(167573/500000)⟩,
   ⟨areaIndex (1,2,3),true,(9213/62500)⟩, ⟨areaIndex (0,2,7),true,(116523/1000000)⟩, ⟨areaIndex (2,4,9),true,(152663/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[43, 82, 58, 78, 5, 10, 35],⟨areaIndex (1,4,7),true,(20957/125000)⟩⟩, .regular ⟨.polynomial 25,[66, 75, 59, 80, 65, 14, 42],⟨areaIndex (2,7,8),true,(113953/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[68, 74, 52, 83, 67, 18, 38],⟨areaIndex (1,5,7),true,(147913/1000000)⟩⟩, .regular ⟨.polynomial 27,[60, 71, 48, 13, 56, 75, 27],⟨areaIndex (0,3,7),true,(53383/250000)⟩⟩,
   .regular ⟨.polynomial 28,[49, 18, 15, 78, 57, 75, 31],⟨areaIndex (0,8,9),true,(214227/1000000)⟩⟩, .regular ⟨.polynomial 29,[57, 73, 55, 75, 56, 7, 25],⟨areaIndex (0,2,9),true,(305257/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[56, 1, 4, 8, 55, 74, 40],⟨areaIndex (5,7,8),true,(26019/200000)⟩⟩, .regular ⟨.polynomial 31,[10, 6, 57, 88, 76, 74, 36],⟨areaIndex (0,2,7),true,(126481/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 13, 9, 70, 82, 7, 48],⟨areaIndex (3,7,8),true,(20149/200000)⟩⟩, .regular ⟨.polynomial 33,[84, 67, 53, 9, 83, 6, 39],⟨areaIndex (0,5,8),true,(66551/500000)⟩⟩,
   .regular ⟨.polynomial 34,[91, 60, 9, 13, 82, 76, 35],⟨areaIndex (0,1,7),true,(9987/62500)⟩⟩, .regular ⟨.polynomial 35,[73, 60, 57, 77, 16, 67, 36],⟨areaIndex (1,3,8),true,(234443/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(234443/1000000)⟩, ⟨areaIndex (0,1,7),true,(9987/62500)⟩, ⟨areaIndex (0,5,8),true,(66551/500000)⟩,
   ⟨areaIndex (3,7,8),true,(20149/200000)⟩, ⟨areaIndex (0,2,7),true,(126481/1000000)⟩, ⟨areaIndex (5,7,8),true,(26019/200000)⟩,
   ⟨areaIndex (0,2,9),true,(305257/1000000)⟩, ⟨areaIndex (0,8,9),true,(214227/1000000)⟩, ⟨areaIndex (0,3,7),true,(53383/250000)⟩,
   ⟨areaIndex (1,5,7),true,(147913/1000000)⟩, ⟨areaIndex (2,7,8),true,(113953/1000000)⟩, ⟨areaIndex (1,4,7),true,(20957/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[3, 78, 70, 68, 0, 62, 33],⟨areaIndex (1,3,7),true,(39787/200000)⟩⟩, .regular ⟨.polynomial 37,[56, 79, 71, 65, 18, 63, 34],⟨areaIndex (1,4,7),true,(97649/500000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 8, 86, 77, 3, 25, 54],⟨areaIndex (2,7,9),true,(18473/125000)⟩⟩, .regular ⟨.polynomial 39,[1, 59, 58, 76, 73, 62, 37],⟨areaIndex (1,4,8),true,(93763/500000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 24, 87, 23, 31, 61, 56],⟨areaIndex (3,8,9),true,(69149/500000)⟩⟩, .regular ⟨.polynomial 41,[99, 60, 84, 18, 95, 75, 57],⟨areaIndex (2,7,8),true,(138861/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[58, 89, 2],⟨areaIndex (0,1,8),false,(92703/200000)⟩⟩, .regular ⟨.polynomial 43,[8, 20, 77],⟨areaIndex (0,1,8),true,(357101/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 21, 2],⟨areaIndex (0,2,8),true,(369651/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 89, 6],⟨areaIndex (0,2,9),true,(73453/200000)⟩⟩,
   .regular ⟨.polynomial 46,[96, 12, 66],⟨areaIndex (0,3,5),true,(159551/500000)⟩⟩, .regular ⟨.polynomial 47,[94, 24, 66],⟨areaIndex (0,4,7),true,(290309/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(290309/1000000)⟩, ⟨areaIndex (0,3,5),true,(159551/500000)⟩, ⟨areaIndex (0,2,9),true,(73453/200000)⟩,
   ⟨areaIndex (0,2,8),true,(369651/1000000)⟩, ⟨areaIndex (0,1,8),true,(357101/1000000)⟩, ⟨areaIndex (0,1,8),false,(92703/200000)⟩,
   ⟨areaIndex (2,7,8),true,(138861/1000000)⟩, ⟨areaIndex (3,8,9),true,(69149/500000)⟩, ⟨areaIndex (1,4,8),true,(93763/500000)⟩,
   ⟨areaIndex (2,7,9),true,(18473/125000)⟩, ⟨areaIndex (1,4,7),true,(97649/500000)⟩, ⟨areaIndex (1,3,7),true,(39787/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[74, 6, 17],⟨areaIndex (2,5,8),true,(90489/250000)⟩⟩, .regular ⟨.polynomial 49,[69, 8, 67],⟨areaIndex (3,5,9),true,(162149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,8, true⟩,[67, 13, 22, 15, 6, 100],⟨areaIndex (0,7,8),true,(1513/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[67, 11, 98, 7, 107, 56],⟨areaIndex (1,5,8),false,(495929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[68, 12, 99, 8, 107, 37, 85],⟨areaIndex (2,3,8),true,(135627/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[69, 13, 100, 9, 107, 96],⟨areaIndex (2,4,8),true,(218057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[70, 14, 101, 10, 8, 93, 41],⟨areaIndex (2,8,9),true,(4769/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[12, 89, 4, 20, 111, 3],⟨areaIndex (1,5,7),false,(124131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[13, 90, 5, 21, 111, 41, 3],⟨areaIndex (2,3,7),true,(140737/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[14, 91, 6, 22, 111, 100, 3],⟨areaIndex (2,4,7),true,(326761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[15, 92, 7, 23, 12, 97, 3],⟨areaIndex (2,7,9),true,(18173/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[71, 1, 11, 27, 71],⟨areaIndex (0,4,7),false,(76091/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(76091/200000)⟩, ⟨areaIndex (2,7,9),true,(18173/100000)⟩, ⟨areaIndex (2,4,7),true,(326761/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(140737/500000)⟩, ⟨areaIndex (1,5,7),false,(124131/500000)⟩, ⟨areaIndex (2,8,9),true,(4769/25000)⟩,
   ⟨areaIndex (2,4,8),true,(218057/1000000)⟩, ⟨areaIndex (2,3,8),true,(135627/500000)⟩, ⟨areaIndex (1,5,8),false,(495929/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(1513/12500)⟩, ⟨areaIndex (3,5,9),true,(162149/500000)⟩, ⟨areaIndex (2,5,8),true,(90489/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,0,8, true⟩,[70, 1, 104, 28, 15, 31],⟨areaIndex (0,7,8),true,(123647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[71, 2, 105, 29, 14, 93, 11],⟨areaIndex (3,5,7),true,(48819/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[72, 3, 106, 30, 28, 13, 80],⟨areaIndex (5,7,8),true,(157969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,5, false⟩,[3, 82, 2, 110, 119, 68, 7],⟨areaIndex (1,5,8),false,(232033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[4, 83, 3, 111, 119, 97, 7],⟨areaIndex (2,3,8),true,(75289/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[5, 84, 4, 112, 119, 7],⟨areaIndex (2,4,8),true,(52901/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[2, 3, 100, 39, 51, 98, 1],⟨areaIndex (2,3,7),true,(6119/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[3, 4, 101, 40, 110, 95, 1],⟨areaIndex (2,4,7),true,(85551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[70, 6, 94, 1, 101, 69],⟨areaIndex (2,4,7),false,(84919/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(84919/250000)⟩, ⟨areaIndex (2,4,7),true,(85551/250000)⟩, ⟨areaIndex (2,3,7),true,(6119/20000)⟩,
   ⟨areaIndex (2,4,8),true,(52901/200000)⟩, ⟨areaIndex (2,3,8),true,(75289/250000)⟩, ⟨areaIndex (1,5,8),false,(232033/500000)⟩,
   ⟨areaIndex (5,7,8),true,(157969/1000000)⟩, ⟨areaIndex (3,5,7),true,(48819/125000)⟩, ⟨areaIndex (0,7,8),true,(123647/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  have hb6 := replay_sound hs hx hr hb5 steps5_checked
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (2,4,7)) (low := (85551/250000))
    (high := (84919/250000)) hb6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmppStage1
