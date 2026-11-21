module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmppmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((125013/1000000),(568147/1000000)), ((106287/1000000),(523981/1000000)), ((385287/1000000),(424807/500000)), ((219941/500000),(907/1000)), ((143421/1000000),(523981/1000000)), ((355957/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((50983/250000),(694489/1000000)), ((125113/1000000),(589209/1000000)), ((105207/250000),(212337/250000)), ((5101/12500),(801369/1000000)), ((837597/1000000),(1)), ((57937/200000),(373617/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (3,5,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(451306273079/500000000000)⟩, ⟨areaIndex (2,4,5),false,(308895654219/500000000000)⟩, ⟨areaIndex (2,3,5),false,(964168309/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(486567130079/500000000000)⟩, ⟨areaIndex (1,4,9),false,(88295583721/100000000000)⟩, ⟨areaIndex (1,3,5),false,(990115309/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(219344605453/250000000000)⟩, ⟨areaIndex (0,5,9),false,(874987/1000000)⟩, ⟨areaIndex (0,4,9),false,(6651324821/7812500000)⟩,
   ⟨areaIndex (0,3,5),false,(874987/1000000)⟩, ⟨areaIndex (0,3,4),false,(829828173151/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,8),false,(170205267027/250000000000)⟩, ⟨areaIndex (0,1,9),false,(661985185347/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(458476563247/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(523981/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(33180803619/250000000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(55464616371/500000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (451306273079/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (308895654219/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (964168309/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (486567130079/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (88295583721/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990115309/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (219344605453/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (874987/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (6651324821/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (874987/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (829828173151/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (170205267027/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (661985185347/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (458476563247/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (523981/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (33180803619/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (55464616371/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,5,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,2,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 3 1 4 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 8 1 3 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 9 1 4 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 9 1 5 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 9 2 4 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 4 0 3 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 4 0 3 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 4 0 5 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 4 3 5 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 5 1 3 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 5 1 7 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 3 4 1 5 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 3 5 0 1 4 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 9 0 1 3 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 9 0 2 3 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 1 3 4 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,1,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,2,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,3,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,4,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,5,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,4,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (4,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,1,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,1,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,1,9) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,2,3) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,3,4) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,3,5) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,5,9) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,5,8) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (1,5,9) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (2,4,5) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (3,4,7) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 0 4 2 3 5 9

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 0 7 1 3 4 5

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 0 7 1 3 4 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 0 9 1 2 5 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 4 7 0 1 3 5

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 5 9 2 3 7 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 8 9 1 3 4 5

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,4,8,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,5,8,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (1,3,4,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (2,3,4,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (5,7,8,9)

def clause70 : Clause := [(relation70.index facts false).getD []]

def terms71 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation72 : Relation := .fan (1,4,9) 8

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .fan (3,5,7) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (4,7,9) 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (5,7,9) 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 1 8 2 3 5 7

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 1 8 2 5 7 9

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 2 7 0 1 5 9

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 4 7 0 1 5 9

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 5 9 0 1 4 8

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 7 8 1 2 5 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (1,4,8,9)

def clause83 : Clause := [(relation83.index facts true).getD []]

def terms84 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause84 : Clause := [(terms84.index facts).getD []]

theorem clause84_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause84).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms84 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms84,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation85 : Relation := .affine (0,2,3,7)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 0 9 1 2 7 8

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .affine (0,3,4,7)

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .affine (2,3,5,7)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 8 9 3 4 5 7

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (1,2,3,7)

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨7,1,4,8,9⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 3 8 2 4 5 7

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .fan (2,3,5) 7

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .six 3 7 1 4 8 9

def clause97 : Clause := [(relation97.index facts true).getD []]

def terms98 : SignedPoly := [((-1),[(4,5,7),(1,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(1,4,5)])]

def clause98 : Clause := [(terms98.index facts).getD []]

theorem clause98_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause98).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms98 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms98,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation99 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .affine (1,2,4,7)

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .affine (1,3,4,7)

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .affine (1,5,8,9)

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .affine (2,5,7,8)

def clause104 : Clause := [(relation104.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   clause71_holds S hs,
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   clause84_holds S hs,
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   clause98_holds S hs,
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 42, 26],⟨areaIndex (1,3,8),false,(505379/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 29, 18],⟨areaIndex (2,5,8),false,(716613/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[70, 41, 67, 50, 15],⟨areaIndex (1,2,5),true,(55281/500000)⟩⟩, .regular ⟨.polynomial 3,[53, 48, 51, 50, 7],⟨areaIndex (1,2,3),true,(25621/250000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 34, 36, 35, 5],⟨areaIndex (2,7,9),true,(146471/1000000)⟩⟩, .regular ⟨.polynomial 5,[72, 31, 62, 52, 15],⟨areaIndex (1,3,8),true,(21809/200000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 25, 48, 31, 10],⟨areaIndex (3,4,8),true,(25621/250000)⟩⟩, .regular ⟨.polynomial 7,[4, 25, 46, 38, 7],⟨areaIndex (1,5,7),true,(1321/12500)⟩⟩,
   .regular ⟨.polynomial 8,[43, 32, 38, 35, 10],⟨areaIndex (4,5,9),true,(93851/1000000)⟩⟩, .regular ⟨.polynomial 9,[72, 2, 66, 51, 8],⟨areaIndex (0,4,8),true,(107919/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 66, 29, 77, 51, 67, 20],⟨areaIndex (1,8,9),true,(140313/1000000)⟩⟩, .regular ⟨.polynomial 11,[36, 74, 52, 68, 56, 1, 17],⟨areaIndex (0,8,9),true,(57287/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(57287/500000)⟩, ⟨areaIndex (1,8,9),true,(140313/1000000)⟩, ⟨areaIndex (0,4,8),true,(107919/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(93851/1000000)⟩, ⟨areaIndex (1,5,7),true,(1321/12500)⟩, ⟨areaIndex (3,4,8),true,(25621/250000)⟩,
   ⟨areaIndex (1,3,8),true,(21809/200000)⟩, ⟨areaIndex (2,7,9),true,(146471/1000000)⟩, ⟨areaIndex (1,2,3),true,(25621/250000)⟩,
   ⟨areaIndex (1,2,5),true,(55281/500000)⟩, ⟨areaIndex (2,5,8),false,(716613/1000000)⟩, ⟨areaIndex (1,3,8),false,(505379/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[55, 0, 50, 66, 54, 63, 25],⟨areaIndex (4,7,8),true,(94487/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 1, 51, 66, 53, 64, 26],⟨areaIndex (5,7,8),true,(48341/500000)⟩⟩,
   .regular ⟨.polynomial 14,[49, 65, 45, 68, 48, 67, 25],⟨areaIndex (4,5,7),true,(56081/500000)⟩⟩, .regular ⟨.polynomial 15,[37, 81, 66, 62, 71, 58, 19],⟨areaIndex (0,3,7),true,(94577/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[73, 57, 37, 82, 72, 58, 22],⟨areaIndex (0,8,9),true,(114893/1000000)⟩⟩, .regular ⟨.polynomial 17,[34, 83, 0, 61, 70, 59, 21],⟨areaIndex (0,5,8),true,(117113/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[35, 65, 39, 62, 42, 60, 22],⟨areaIndex (3,5,8),true,(116463/1000000)⟩⟩, .regular ⟨.polynomial 19,[42, 16, 57, 56, 13, 50, 17],⟨areaIndex (1,3,7),true,(23713/200000)⟩⟩,
   .regular ⟨.polynomial 20,[58, 50, 36, 17, 9, 51, 18],⟨areaIndex (1,7,9),true,(122623/1000000)⟩⟩, .regular ⟨.polynomial 21,[61, 46, 38, 68, 10, 48, 24],⟨areaIndex (3,4,8),true,(26599/250000)⟩⟩,
   .regular ⟨.polynomial 22,[88, 3, 64, 80, 85, 49, 27],⟨areaIndex (0,4,8),true,(7367/62500)⟩⟩, .regular ⟨.polynomial 23,[90, 42, 80, 64, 86, 48, 31],⟨areaIndex (1,3,8),true,(136763/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(136763/1000000)⟩, ⟨areaIndex (0,4,8),true,(7367/62500)⟩, ⟨areaIndex (3,4,8),true,(26599/250000)⟩,
   ⟨areaIndex (1,7,9),true,(122623/1000000)⟩, ⟨areaIndex (1,3,7),true,(23713/200000)⟩, ⟨areaIndex (3,5,8),true,(116463/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(117113/1000000)⟩, ⟨areaIndex (0,8,9),true,(114893/1000000)⟩, ⟨areaIndex (0,3,7),true,(94577/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(56081/500000)⟩, ⟨areaIndex (5,7,8),true,(48341/500000)⟩, ⟨areaIndex (4,7,8),true,(94487/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[86, 41, 81, 54, 83, 48, 31],⟨areaIndex (2,3,8),true,(133071/1000000)⟩⟩, .regular ⟨.polynomial 25,[50, 63, 66, 48, 70, 12, 31],⟨areaIndex (7,8,9),true,(18687/200000)⟩⟩,
   .regular ⟨.polynomial 26,[90, 77, 5],⟨areaIndex (0,1,9),true,(308623/1000000)⟩⟩, .regular ⟨.polynomial 27,[87, 78, 22],⟨areaIndex (0,2,9),true,(332471/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[85, 5, 6],⟨areaIndex (0,3,4),true,(79317/250000)⟩⟩, .regular ⟨.polynomial 29,[86, 11, 10],⟨areaIndex (0,3,5),true,(20411/62500)⟩⟩,
   .regular ⟨.polynomial 30,[73, 68, 17],⟨areaIndex (1,4,8),true,(280487/1000000)⟩⟩, .regular ⟨.polynomial 31,[23, 69, 17],⟨areaIndex (1,5,8),true,(147681/500000)⟩⟩,
   .regular ⟨.polynomial 32,[66, 63, 17],⟨areaIndex (2,4,5),true,(149081/500000)⟩⟩, .regular ⟨.polynomial 33,[11, 56, 20],⟨areaIndex (3,4,7),true,(293883/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 57, 20],⟨areaIndex (3,5,7),true,(61229/200000)⟩⟩, .regular ⟨.polynomial 35,[22, 54, 9],⟨areaIndex (4,7,9),true,(140461/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(140461/500000)⟩, ⟨areaIndex (3,5,7),true,(61229/200000)⟩, ⟨areaIndex (3,4,7),true,(293883/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(149081/500000)⟩, ⟨areaIndex (1,5,8),true,(147681/500000)⟩, ⟨areaIndex (1,4,8),true,(280487/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(20411/62500)⟩, ⟨areaIndex (0,3,4),true,(79317/250000)⟩, ⟨areaIndex (0,2,9),true,(332471/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(308623/1000000)⟩, ⟨areaIndex (7,8,9),true,(18687/200000)⟩, ⟨areaIndex (2,3,8),true,(133071/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[63],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 36,[74],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 37,[5],⟨areaIndex (2,3,4),false,(350919/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[52, 18, 90, 103, 96, 15, 60],⟨areaIndex (3,7,8),true,(24787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[52, 69, 92, 100, 95, 7, 60],⟨areaIndex (4,5,7),true,(4841/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[51, 19, 18, 98, 14, 86, 82],⟨areaIndex (1,8,9),true,(47/250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[52, 20, 19, 99, 93, 64, 6],⟨areaIndex (7,8,9),true,(5703/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[52, 24, 25, 100, 15, 79, 73],⟨areaIndex (2,8,9),true,(11797/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[51, 61, 27, 26, 109, 47],⟨areaIndex (1,5,8),false,(366019/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[52, 62, 28, 27, 16, 72, 70],⟨areaIndex (3,4,8),true,(29209/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[52, 12, 89, 26, 111, 16, 101],⟨areaIndex (0,5,7),true,(58879/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[53, 1, 16, 23, 112, 17, 102],⟨areaIndex (0,5,8),true,(167671/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(167671/1000000)⟩, ⟨areaIndex (0,5,7),true,(58879/500000)⟩, ⟨areaIndex (3,4,8),true,(29209/250000)⟩,
   ⟨areaIndex (1,5,8),false,(366019/500000)⟩, ⟨areaIndex (2,8,9),true,(11797/62500)⟩, ⟨areaIndex (7,8,9),true,(5703/50000)⟩,
   ⟨areaIndex (1,8,9),true,(47/250)⟩, ⟨areaIndex (4,5,7),true,(4841/40000)⟩, ⟨areaIndex (3,7,8),true,(24787/250000)⟩,
   ⟨areaIndex (2,3,4),false,(350919/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[54, 2, 17, 24, 54],⟨areaIndex (1,4,8),false,(31189/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[0, 36, 87, 92, 96, 25],⟨areaIndex (1,3,7),true,(123859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[1, 37, 88, 93, 91, 8],⟨areaIndex (1,7,9),true,(65749/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[6, 37, 89, 43, 47, 88, 26],⟨areaIndex (2,3,7),true,(182047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[7, 38, 90, 44, 100, 82, 8],⟨areaIndex (2,7,9),true,(7327/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,0,1, true⟩,[56, 70, 11, 21, 67, 66],⟨areaIndex (0,1,8),false,(279703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[57, 71, 12, 22, 51, 54],⟨areaIndex (2,5,8),false,(631411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[58, 72, 13, 23, 102, 82, 80],⟨areaIndex (3,4,8),true,(37609/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[19, 21, 87, 4, 53, 102],⟨areaIndex (1,5,7),true,(54239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[58, 16, 88, 91, 18, 19],⟨areaIndex (3,4,7),false,(268299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[59, 17, 89, 92, 21, 85],⟨areaIndex (3,5,7),false,(77491/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[60, 18, 90, 93, 59, 50],⟨areaIndex (5,7,9),false,(616733/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(616733/1000000)⟩, ⟨areaIndex (3,5,7),false,(77491/125000)⟩, ⟨areaIndex (3,4,7),false,(268299/500000)⟩,
   ⟨areaIndex (1,5,7),true,(54239/500000)⟩, ⟨areaIndex (3,4,8),true,(37609/250000)⟩, ⟨areaIndex (2,5,8),false,(631411/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(279703/500000)⟩, ⟨areaIndex (2,7,9),true,(7327/40000)⟩, ⟨areaIndex (2,3,7),true,(182047/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(65749/500000)⟩, ⟨areaIndex (1,3,7),true,(123859/1000000)⟩, ⟨areaIndex (1,4,8),false,(31189/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 46, 89, 91, 128, 125, 123],⟨areaIndex (0,1,7),true,(24079/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 48, 21, 5, 108, 11],⟨areaIndex (1,3,8),true,(32591/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[4, 49, 22, 6, 107, 103, 11],⟨areaIndex (1,8,9),true,(5371/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 49, 23, 44, 99, 93, 10],⟨areaIndex (2,8,9),true,(206061/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[102, 24],⟨areaIndex (1,3,4),true,(349499/500000)⟩⟩, .regular ⟨.polynomial 39,[103, 22],⟨areaIndex (1,4,9),true,(71391/100000)⟩⟩,
   .regular ⟨.polynomial 40,[104, 23],⟨areaIndex (1,5,9),true,(71391/100000)⟩⟩, .regular ⟨.polynomial 41,[96, 27],⟨areaIndex (2,3,5),true,(349499/500000)⟩⟩,
   .regular ⟨.polynomial 42,[97, 25],⟨areaIndex (2,5,9),true,(71391/100000)⟩⟩, .regular ⟨.polynomial 43,[8, 53, 19],⟨areaIndex (0,1,3),true,(338831/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 122, 108],⟨areaIndex (0,1,8),true,(61279/200000)⟩⟩, .regular ⟨.polynomial 45,[10, 122, 20],⟨areaIndex (0,1,9),true,(344893/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(344893/1000000)⟩, ⟨areaIndex (0,1,8),true,(61279/200000)⟩, ⟨areaIndex (0,1,3),true,(338831/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(71391/100000)⟩, ⟨areaIndex (2,3,5),true,(349499/500000)⟩, ⟨areaIndex (1,5,9),true,(71391/100000)⟩,
   ⟨areaIndex (1,4,9),true,(71391/100000)⟩, ⟨areaIndex (1,3,4),true,(349499/500000)⟩, ⟨areaIndex (2,8,9),true,(206061/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(5371/25000)⟩, ⟨areaIndex (1,3,8),true,(32591/200000)⟩, ⟨areaIndex (0,1,7),true,(24079/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[132, 56, 20],⟨areaIndex (0,2,3),true,(46203/125000)⟩⟩, .regular ⟨.polynomial 47,[130, 50, 17],⟨areaIndex (0,3,4),true,(90327/250000)⟩⟩,
   .regular ⟨.polynomial 47,[84, 131, 18],⟨areaIndex (0,4,8),false,(586393/1000000)⟩⟩, .regular ⟨.polynomial 48,[132, 27, 56],⟨areaIndex (0,3,5),true,(188567/500000)⟩⟩,
   .regular ⟨.polynomial 49,[28, 59, 93],⟨areaIndex (0,5,9),true,(93891/250000)⟩⟩, .regular ⟨.polynomial 0,[83, 46, 21],⟨areaIndex (1,3,8),false,(55807/125000)⟩⟩,
   .regular ⟨.polynomial 0,[84, 16, 22],⟨areaIndex (1,4,8),false,(140997/250000)⟩⟩, .regular ⟨.polynomial 50,[22, 117, 65],⟨areaIndex (1,5,8),true,(3727/12500)⟩⟩,
   .regular ⟨.polynomial 51,[83, 17, 97],⟨areaIndex (1,5,8),false,(133059/200000)⟩⟩, .regular ⟨.polynomial 52,[115, 112, 40],⟨areaIndex (2,4,5),true,(12281/40000)⟩⟩,
   .regular ⟨.polynomial 1,[82, 18, 99],⟨areaIndex (2,5,8),false,(18861/31250)⟩⟩, .regular ⟨.polynomial 53,[27, 43, 70],⟨areaIndex (3,4,7),true,(344071/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(344071/1000000)⟩, ⟨areaIndex (2,5,8),false,(18861/31250)⟩, ⟨areaIndex (2,4,5),true,(12281/40000)⟩,
   ⟨areaIndex (1,5,8),false,(133059/200000)⟩, ⟨areaIndex (1,5,8),true,(3727/12500)⟩, ⟨areaIndex (1,4,8),false,(140997/250000)⟩,
   ⟨areaIndex (1,3,8),false,(55807/125000)⟩, ⟨areaIndex (0,5,9),true,(93891/250000)⟩, ⟨areaIndex (0,3,5),true,(188567/500000)⟩,
   ⟨areaIndex (0,4,8),false,(586393/1000000)⟩, ⟨areaIndex (0,3,4),true,(90327/250000)⟩, ⟨areaIndex (0,2,3),true,(46203/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 2,[152, 17, 149, 132, 97],⟨areaIndex (1,2,5),true,(113359/1000000)⟩⟩, .regular ⟨.polynomial 3,[135, 130, 133, 20, 89],⟨areaIndex (1,2,3),true,(10301/100000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 124, 24, 129, 7],⟨areaIndex (1,3,7),true,(142133/1000000)⟩⟩, .regular ⟨.polynomial 55,[14, 112, 13, 123, 48],⟨areaIndex (0,3,9),true,(19371/200000)⟩⟩,
   .regular ⟨.polynomial 56,[2, 113, 23, 124, 49],⟨areaIndex (1,3,9),true,(106273/1000000)⟩⟩, .regular ⟨.polynomial 57,[24, 49, 2, 33, 31],⟨areaIndex (1,3,8),true,(84501/500000)⟩⟩,
   .regular ⟨.polynomial 58,[22, 115, 126, 117, 51],⟨areaIndex (3,5,9),true,(104947/1000000)⟩⟩, .regular ⟨.polynomial 9,[20, 35, 148, 60, 13],⟨areaIndex (0,4,8),true,(161669/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[1, 153, 23, 18, 128, 147, 55],⟨areaIndex (0,4,9),true,(326207/1000000)⟩⟩, .regular ⟨.polynomial 60,[28, 46, 120, 32, 137, 77, 98],⟨areaIndex (0,4,7),true,(1339/12500)⟩⟩,
   .regular ⟨.polynomial 61,[29, 145, 119, 33, 5, 0, 98],⟨areaIndex (0,3,7),true,(49599/500000)⟩⟩, .regular ⟨.polynomial 11,[120, 24, 29, 152, 6, 3, 101],⟨areaIndex (0,8,9),true,(31933/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(31933/250000)⟩, ⟨areaIndex (0,3,7),true,(49599/500000)⟩, ⟨areaIndex (0,4,7),true,(1339/12500)⟩,
   ⟨areaIndex (0,4,9),true,(326207/1000000)⟩, ⟨areaIndex (0,4,8),true,(161669/1000000)⟩, ⟨areaIndex (3,5,9),true,(104947/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(84501/500000)⟩, ⟨areaIndex (1,3,9),true,(106273/1000000)⟩, ⟨areaIndex (0,3,9),true,(19371/200000)⟩,
   ⟨areaIndex (1,3,7),true,(142133/1000000)⟩, ⟨areaIndex (1,2,3),true,(10301/100000)⟩, ⟨areaIndex (1,2,5),true,(113359/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 62,[11, 147, 127, 24, 145, 19, 107],⟨areaIndex (1,5,7),true,(13967/125000)⟩⟩, .regular ⟨.polynomial 12,[140, 1, 135, 4, 66, 148, 110],⟨areaIndex (4,7,8),true,(12897/125000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 2, 136, 21, 18, 149, 111],⟨areaIndex (5,7,8),true,(7263/62500)⟩⟩, .regular ⟨.polynomial 14,[17, 150, 130, 6, 133, 22, 110],⟨areaIndex (4,5,7),true,(8449/62500)⟩⟩,
   .regular ⟨.polynomial 18,[117, 35, 121, 144, 9, 69, 104],⟨areaIndex (3,5,8),true,(120941/1000000)⟩⟩, .regular ⟨.polynomial 19,[61, 16, 139, 33, 11, 132, 18],⟨areaIndex (1,3,7),true,(15237/100000)⟩⟩,
   .regular ⟨.polynomial 20,[140, 33, 59, 17, 39, 133, 19],⟨areaIndex (1,7,9),true,(164531/1000000)⟩⟩, .regular ⟨.polynomial 63,[33, 3, 27, 146, 168, 19, 108],⟨areaIndex (0,4,7),true,(114003/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[52, 121, 64, 35, 133, 13, 44],⟨areaIndex (2,3,8),true,(158047/1000000)⟩⟩, .regular ⟨.polynomial 65,[40, 122, 132, 42, 149, 126, 110],⟨areaIndex (4,8,9),true,(98301/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[45, 157, 3],⟨areaIndex (0,1,9),true,(188963/500000)⟩⟩, .regular ⟨.polynomial 66,[15, 11, 1],⟨areaIndex (0,4,9),true,(193851/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(193851/500000)⟩, ⟨areaIndex (0,1,9),true,(188963/500000)⟩, ⟨areaIndex (4,8,9),true,(98301/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(158047/1000000)⟩, ⟨areaIndex (0,4,7),true,(114003/1000000)⟩, ⟨areaIndex (1,7,9),true,(164531/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(15237/100000)⟩, ⟨areaIndex (3,5,8),true,(120941/1000000)⟩, ⟨areaIndex (4,5,7),true,(8449/62500)⟩,
   ⟨areaIndex (5,7,8),true,(7263/62500)⟩, ⟨areaIndex (4,7,8),true,(12897/125000)⟩, ⟨areaIndex (1,5,7),true,(13967/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 67,[60, 12, 125],⟨areaIndex (0,5,9),true,(388403/1000000)⟩⟩, .regular ⟨.polynomial 68,[115, 19, 53],⟨areaIndex (1,4,8),false,(557941/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[153, 148, 12],⟨areaIndex (1,4,8),true,(36147/125000)⟩⟩, .regular ⟨.polynomial 31,[14, 149, 12],⟨areaIndex (1,5,8),true,(20059/62500)⟩⟩,
   .regular ⟨.polynomial 69,[7, 145, 56],⟨areaIndex (2,3,4),true,(401483/1000000)⟩⟩, .regular ⟨.polynomial 32,[147, 144, 13],⟨areaIndex (2,4,5),true,(10037/31250)⟩⟩,
   .regular ⟨.polynomial 34,[13, 74, 15],⟨areaIndex (3,5,7),true,(336297/1000000)⟩⟩, .regular ⟨.polynomial 35,[17, 9, 72],⟨areaIndex (4,7,9),true,(315537/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[17, 133, 73],⟨areaIndex (5,7,9),true,(80817/250000)⟩⟩, .support 71 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [46, 7] ⟨areaIndex (0,1,4),true,(17411/125000)⟩,
   .regular ⟨.polynomial 36,[50],⟨areaIndex (3,4,5),false,(150501/500000)⟩⟩, .regular ⟨.polynomial 37,[6],⟨areaIndex (2,4,5),false,(598517/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(598517/1000000)⟩, ⟨areaIndex (3,4,5),false,(150501/500000)⟩, ⟨areaIndex (0,1,4),true,(17411/125000)⟩,
   ⟨areaIndex (5,7,9),true,(80817/250000)⟩, ⟨areaIndex (4,7,9),true,(315537/1000000)⟩, ⟨areaIndex (3,5,7),true,(336297/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(10037/31250)⟩, ⟨areaIndex (2,3,4),true,(401483/1000000)⟩, ⟨areaIndex (1,5,8),true,(20059/62500)⟩,
   ⟨areaIndex (1,4,8),true,(36147/125000)⟩, ⟨areaIndex (1,4,8),false,(557941/1000000)⟩, ⟨areaIndex (0,5,9),true,(388403/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 37,[6],⟨areaIndex (2,3,4),false,(21213/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[67, 159, 173, 60, 33, 32, 142],⟨areaIndex (3,7,9),true,(95847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[135, 19, 173, 61, 179, 32, 143],⟨areaIndex (3,7,8),true,(103677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[133, 67, 31, 180, 16, 34, 57],⟨areaIndex (1,8,9),true,(111809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[134, 68, 32, 181, 175, 2, 8],⟨areaIndex (7,8,9),true,(59247/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[15, 27, 163, 168, 140, 50],⟨areaIndex (0,4,7),false,(47711/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[130, 20, 2, 15, 191, 181, 17],⟨areaIndex (0,5,8),true,(189747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[46, 28, 165, 30, 41, 59, 22],⟨areaIndex (2,3,7),true,(39113/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[47, 29, 166, 31, 176, 59, 64],⟨areaIndex (2,7,9),true,(3106/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,0,1, true⟩,[132, 146, 5, 17, 143, 142],⟨areaIndex (0,1,8),false,(551957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[133, 147, 6, 18, 45, 130],⟨areaIndex (2,5,8),false,(299053/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[134, 148, 7, 19, 66, 158, 156],⟨areaIndex (3,4,8),true,(150913/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(150913/1000000)⟩, ⟨areaIndex (2,5,8),false,(299053/500000)⟩, ⟨areaIndex (0,1,8),false,(551957/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(3106/15625)⟩, ⟨areaIndex (2,3,7),true,(39113/200000)⟩, ⟨areaIndex (0,5,8),true,(189747/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(47711/100000)⟩, ⟨areaIndex (7,8,9),true,(59247/500000)⟩, ⟨areaIndex (1,8,9),true,(111809/500000)⟩,
   ⟨areaIndex (3,7,8),true,(103677/1000000)⟩, ⟨areaIndex (3,7,9),true,(95847/1000000)⟩, ⟨areaIndex (2,3,4),false,(21213/31250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[95, 17, 163, 4, 132, 41],⟨areaIndex (5,7,9),false,(604683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 33, 164, 167, 12, 14],⟨areaIndex (3,4,7),false,(514633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 34, 165, 168, 97, 161],⟨areaIndex (3,5,7),false,(610683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 36, 164, 166, 203, 200, 64],⟨areaIndex (0,1,7),true,(6309/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,1,5, true⟩,[136, 19, 7, 167, 51, 69],⟨areaIndex (1,5,7),true,(28539/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[3, 39, 14, 5, 147, 11],⟨areaIndex (0,4,8),false,(559221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[4, 40, 15, 6, 52, 188, 187],⟨areaIndex (1,2,8),true,(66239/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[5, 41, 16, 7, 74, 37],⟨areaIndex (1,3,8),true,(371/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[6, 42, 17, 8, 51, 74, 37],⟨areaIndex (1,8,9),true,(24577/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[7, 43, 18, 9, 7],⟨areaIndex (4,7,8),false,(260043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 43, 19, 41, 178, 73, 13],⟨areaIndex (2,8,9),true,(109681/500000)⟩⟩, .regular ⟨.polynomial 38,[181, 20],⟨areaIndex (1,3,4),true,(703527/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(703527/1000000)⟩, ⟨areaIndex (2,8,9),true,(109681/500000)⟩, ⟨areaIndex (4,7,8),false,(260043/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(24577/100000)⟩, ⟨areaIndex (1,3,8),true,(371/2000)⟩, ⟨areaIndex (1,2,8),true,(66239/500000)⟩,
   ⟨areaIndex (0,4,8),false,(559221/1000000)⟩, ⟨areaIndex (1,5,7),true,(28539/250000)⟩, ⟨areaIndex (0,1,7),true,(6309/50000)⟩,
   ⟨areaIndex (3,5,7),false,(610683/1000000)⟩, ⟨areaIndex (3,4,7),false,(514633/1000000)⟩, ⟨areaIndex (5,7,9),false,(604683/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 39,[182, 19],⟨areaIndex (1,4,9),true,(89793/125000)⟩⟩, .regular ⟨.polynomial 40,[183, 20],⟨areaIndex (1,5,9),true,(89793/125000)⟩⟩,
   .regular ⟨.polynomial 41,[175, 23],⟨areaIndex (2,3,5),true,(703527/1000000)⟩⟩, .regular ⟨.polynomial 42,[176, 22],⟨areaIndex (2,5,9),true,(89793/125000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 200, 186],⟨areaIndex (0,1,8),true,(15609/50000)⟩⟩, .regular ⟨.polynomial 45,[13, 200, 46],⟨areaIndex (0,1,9),true,(383711/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[210, 55, 22],⟨areaIndex (0,2,3),true,(387763/1000000)⟩⟩, .regular ⟨.polynomial 47,[208, 59, 19],⟨areaIndex (0,3,4),true,(202791/500000)⟩⟩,
   .regular ⟨.polynomial 49,[25, 56, 169],⟨areaIndex (0,5,9),true,(410479/1000000)⟩⟩, .regular ⟨.polynomial 0,[159, 42, 21],⟨areaIndex (1,3,8),false,(43729/100000)⟩⟩,
   .regular ⟨.polynomial 72,[158, 13, 48],⟨areaIndex (1,4,8),false,(107777/200000)⟩⟩, .regular ⟨.polynomial 50,[18, 193, 56],⟨areaIndex (1,5,8),true,(80841/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(80841/250000)⟩, ⟨areaIndex (1,4,8),false,(107777/200000)⟩, ⟨areaIndex (1,3,8),false,(43729/100000)⟩,
   ⟨areaIndex (0,5,9),true,(410479/1000000)⟩, ⟨areaIndex (0,3,4),true,(202791/500000)⟩, ⟨areaIndex (0,2,3),true,(387763/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(383711/1000000)⟩, ⟨areaIndex (0,1,8),true,(15609/50000)⟩, ⟨areaIndex (2,5,9),true,(89793/125000)⟩,
   ⟨areaIndex (2,3,5),true,(703527/1000000)⟩, ⟨areaIndex (1,5,9),true,(89793/125000)⟩, ⟨areaIndex (1,4,9),true,(89793/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 51,[159, 15, 173],⟨areaIndex (1,5,8),false,(126873/200000)⟩⟩, .regular ⟨.polynomial 1,[157, 14, 174],⟨areaIndex (2,5,8),false,(590251/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[26, 35, 60],⟨areaIndex (3,4,7),true,(178883/500000)⟩⟩, .regular ⟨.polynomial 73,[58, 36, 60],⟨areaIndex (3,5,7),true,(170413/500000)⟩⟩,
   .regular ⟨.polynomial 74,[62, 54, 35],⟨areaIndex (4,7,9),true,(319971/1000000)⟩⟩, .regular ⟨.polynomial 75,[62, 178, 36],⟨areaIndex (5,7,9),true,(163851/500000)⟩⟩,
   .regular ⟨.polynomial 2,[230, 16, 227, 210, 175],⟨areaIndex (1,2,5),true,(56991/500000)⟩⟩, .regular ⟨.polynomial 3,[213, 74, 211, 19, 167],⟨areaIndex (1,2,3),true,(107681/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[20, 202, 24, 207, 9],⟨areaIndex (1,3,7),true,(153427/1000000)⟩⟩, .regular ⟨.polynomial 55,[14, 190, 13, 201, 44],⟨areaIndex (0,3,9),true,(10869/100000)⟩⟩,
   .regular ⟨.polynomial 56,[2, 191, 22, 202, 45],⟨areaIndex (1,3,9),true,(55569/500000)⟩⟩, .regular ⟨.polynomial 57,[23, 44, 2, 35, 33],⟨areaIndex (1,3,8),true,(93361/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(93361/500000)⟩, ⟨areaIndex (1,3,9),true,(55569/500000)⟩, ⟨areaIndex (0,3,9),true,(10869/100000)⟩,
   ⟨areaIndex (1,3,7),true,(153427/1000000)⟩, ⟨areaIndex (1,2,3),true,(107681/1000000)⟩, ⟨areaIndex (1,2,5),true,(56991/500000)⟩,
   ⟨areaIndex (5,7,9),true,(163851/500000)⟩, ⟨areaIndex (4,7,9),true,(319971/1000000)⟩, ⟨areaIndex (3,5,7),true,(170413/500000)⟩,
   ⟨areaIndex (3,4,7),true,(178883/500000)⟩, ⟨areaIndex (2,5,8),false,(590251/1000000)⟩, ⟨areaIndex (1,5,8),false,(126873/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 58,[21, 193, 204, 195, 47],⟨areaIndex (3,5,9),true,(54563/500000)⟩⟩, .regular ⟨.polynomial 8,[55, 0, 21, 196, 132],⟨areaIndex (4,5,9),true,(112299/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[213, 47, 208, 11, 28],⟨areaIndex (1,3,7),true,(165027/1000000)⟩⟩, .regular ⟨.polynomial 9,[22, 39, 228, 60, 17],⟨areaIndex (0,4,8),true,(42309/250000)⟩⟩,
   .regular ⟨.polynomial 61,[28, 223, 197, 36, 5, 68, 176],⟨areaIndex (0,3,7),true,(101741/1000000)⟩⟩, .regular ⟨.polynomial 11,[198, 24, 28, 230, 6, 1, 179],⟨areaIndex (0,8,9),true,(13067/100000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 225, 205, 24, 223, 21, 185],⟨areaIndex (1,5,7),true,(1217/10000)⟩⟩, .regular ⟨.polynomial 12,[218, 1, 213, 67, 64, 226, 188],⟨areaIndex (4,7,8),true,(113449/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 2, 214, 23, 20, 227, 189],⟨areaIndex (5,7,8),true,(127117/1000000)⟩⟩, .regular ⟨.polynomial 14,[63, 228, 208, 69, 211, 24, 188],⟨areaIndex (4,5,7),true,(150001/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[195, 34, 199, 222, 9, 67, 182],⟨areaIndex (3,5,8),true,(6191/50000)⟩⟩, .regular ⟨.polynomial 77,[32, 217, 19, 40, 210, 11, 22],⟨areaIndex (2,3,7),true,(20169/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(20169/100000)⟩, ⟨areaIndex (3,5,8),true,(6191/50000)⟩, ⟨areaIndex (4,5,7),true,(150001/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(127117/1000000)⟩, ⟨areaIndex (4,7,8),true,(113449/1000000)⟩, ⟨areaIndex (1,5,7),true,(1217/10000)⟩,
   ⟨areaIndex (0,8,9),true,(13067/100000)⟩, ⟨areaIndex (0,3,7),true,(101741/1000000)⟩, ⟨areaIndex (0,4,8),true,(42309/250000)⟩,
   ⟨areaIndex (1,3,7),true,(165027/1000000)⟩, ⟨areaIndex (4,5,9),true,(112299/1000000)⟩, ⟨areaIndex (3,5,9),true,(54563/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 78,[211, 39, 18, 41, 32, 218, 23],⟨areaIndex (2,7,9),true,(104889/500000)⟩⟩, .regular ⟨.polynomial 20,[219, 33, 56, 18, 40, 212, 23],⟨areaIndex (1,7,9),true,(174787/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[247, 1, 29, 231, 32, 213, 185],⟨areaIndex (0,2,7),true,(47973/500000)⟩⟩, .regular ⟨.polynomial 80,[248, 22, 30, 226, 33, 5, 186],⟨areaIndex (0,4,7),true,(128953/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[66, 201, 73, 31, 35, 14, 187],⟨areaIndex (0,4,8),true,(85657/500000)⟩⟩, .regular ⟨.polynomial 64,[5, 202, 62, 37, 214, 16, 52],⟨areaIndex (2,3,8),true,(21371/125000)⟩⟩,
   .regular ⟨.polynomial 82,[23, 61, 38, 224, 234, 9, 189],⟨areaIndex (2,7,8),true,(94677/1000000)⟩⟩, .regular ⟨.polynomial 65,[43, 204, 214, 46, 231, 208, 192],⟨areaIndex (4,8,9),true,(1588/15625)⟩⟩,
   .regular ⟨.polynomial 66,[3, 14, 0],⟨areaIndex (0,4,9),true,(12613/31250)⟩⟩, .regular ⟨.polynomial 67,[62, 15, 206],⟨areaIndex (0,5,9),true,(413417/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[233, 228, 14],⟨areaIndex (1,4,8),true,(299449/1000000)⟩⟩, .regular ⟨.polynomial 83,[195, 50, 3],⟨areaIndex (1,4,8),false,(267777/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(267777/500000)⟩, ⟨areaIndex (1,4,8),true,(299449/1000000)⟩, ⟨areaIndex (0,5,9),true,(413417/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(12613/31250)⟩, ⟨areaIndex (4,8,9),true,(1588/15625)⟩, ⟨areaIndex (2,7,8),true,(94677/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(21371/125000)⟩, ⟨areaIndex (0,4,8),true,(85657/500000)⟩, ⟨areaIndex (0,4,7),true,(128953/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(47973/500000)⟩, ⟨areaIndex (1,7,9),true,(174787/1000000)⟩, ⟨areaIndex (2,7,9),true,(104889/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 31,[17, 230, 15],⟨areaIndex (1,5,8),true,(341817/1000000)⟩⟩, .regular ⟨.polynomial 69,[7, 226, 61],⟨areaIndex (2,3,4),true,(414881/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[228, 225, 16],⟨areaIndex (2,4,5),true,(336001/1000000)⟩⟩, .regular ⟨.polynomial 34,[16, 72, 18],⟨areaIndex (3,5,7),true,(177307/500000)⟩⟩,
   .regular ⟨.polynomial 35,[20, 8, 71],⟨areaIndex (4,7,9),true,(13343/40000)⟩⟩, .support 84 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [247, 77] ⟨areaIndex (1,2,5),true,(14471/125000)⟩,
   .support 71 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [49, 6] ⟨areaIndex (0,1,4),true,(148749/1000000)⟩, .regular ⟨.polynomial 36,[52],⟨areaIndex (3,4,5),false,(296473/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6],⟨areaIndex (2,4,5),false,(585119/1000000)⟩⟩, .regular ⟨.polynomial 37,[6],⟨areaIndex (2,3,4),false,(663999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[72, 240, 254, 66, 36, 35, 223],⟨areaIndex (3,7,9),true,(98699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[216, 21, 254, 67, 260, 35, 224],⟨areaIndex (3,7,8),true,(53083/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(53083/500000)⟩, ⟨areaIndex (3,7,9),true,(98699/1000000)⟩, ⟨areaIndex (2,3,4),false,(663999/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(585119/1000000)⟩, ⟨areaIndex (3,4,5),false,(296473/1000000)⟩, ⟨areaIndex (0,1,4),true,(148749/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(14471/125000)⟩, ⟨areaIndex (4,7,9),true,(13343/40000)⟩, ⟨areaIndex (3,5,7),true,(177307/500000)⟩,
   ⟨areaIndex (2,4,5),true,(336001/1000000)⟩, ⟨areaIndex (2,3,4),true,(414881/1000000)⟩, ⟨areaIndex (1,5,8),true,(341817/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[214, 72, 19, 261, 255, 1, 7],⟨areaIndex (7,8,9),true,(60569/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[13, 29, 243, 248, 220, 67],⟨areaIndex (0,4,7),false,(454647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[210, 18, 65, 15, 271, 261, 16],⟨areaIndex (0,5,8),true,(201667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[50, 30, 245, 32, 43, 60, 21],⟨areaIndex (2,3,7),true,(8287/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,0,1, true⟩,[211, 225, 67, 15, 222, 221],⟨areaIndex (0,1,8),false,(136831/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[212, 226, 68, 16, 11, 209],⟨areaIndex (2,5,8),false,(57733/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[213, 227, 69, 17, 66, 237, 235],⟨areaIndex (3,4,8),true,(75673/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[174, 15, 242, 3, 211, 42],⟨areaIndex (5,7,9),false,(592701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 34, 243, 246, 10, 12],⟨areaIndex (3,4,7),false,(500047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 36, 26, 244, 281, 278, 64],⟨areaIndex (0,1,7),true,(64153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 38, 10, 3, 224, 8],⟨areaIndex (0,4,8),false,(135023/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[2, 39, 11, 4, 51, 265, 264],⟨areaIndex (1,2,8),true,(6791/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(6791/50000)⟩, ⟨areaIndex (0,4,8),false,(135023/250000)⟩, ⟨areaIndex (0,1,7),true,(64153/500000)⟩,
   ⟨areaIndex (3,4,7),false,(500047/1000000)⟩, ⟨areaIndex (5,7,9),false,(592701/1000000)⟩, ⟨areaIndex (3,4,8),true,(75673/500000)⟩,
   ⟨areaIndex (2,5,8),false,(57733/100000)⟩, ⟨areaIndex (0,1,8),false,(136831/250000)⟩, ⟨areaIndex (2,3,7),true,(8287/40000)⟩,
   ⟨areaIndex (0,5,8),true,(201667/1000000)⟩, ⟨areaIndex (0,4,7),false,(454647/1000000)⟩, ⟨areaIndex (7,8,9),true,(60569/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[3, 40, 12, 5, 49, 71, 34],⟨areaIndex (1,8,9),true,(259319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[4, 41, 13, 6, 4],⟨areaIndex (4,7,8),false,(48507/200000)⟩⟩,
   .regular ⟨.polynomial 38,[256, 14],⟨areaIndex (1,3,4),true,(22063/31250)⟩⟩, .regular ⟨.polynomial 39,[257, 14],⟨areaIndex (1,4,9),true,(180247/250000)⟩⟩,
   .regular ⟨.polynomial 41,[33, 16],⟨areaIndex (2,3,5),true,(707693/1000000)⟩⟩, .regular ⟨.polynomial 42,[34, 16],⟨areaIndex (2,5,9),true,(144533/200000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 49, 51],⟨areaIndex (0,1,3),true,(197537/500000)⟩⟩, .regular ⟨.polynomial 44,[9, 275, 261],⟨areaIndex (0,1,8),true,(157153/500000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 275, 42],⟨areaIndex (0,1,9),true,(396093/1000000)⟩⟩, .regular ⟨.polynomial 46,[42, 52, 17],⟨areaIndex (0,2,3),true,(202431/500000)⟩⟩,
   .regular ⟨.polynomial 47,[283, 41, 15],⟨areaIndex (0,3,4),true,(20783/50000)⟩⟩, .regular ⟨.polynomial 48,[284, 20, 48],⟨areaIndex (0,3,5),true,(418487/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(418487/1000000)⟩, ⟨areaIndex (0,3,4),true,(20783/50000)⟩, ⟨areaIndex (0,2,3),true,(202431/500000)⟩,
   ⟨areaIndex (0,1,9),true,(396093/1000000)⟩, ⟨areaIndex (0,1,8),true,(157153/500000)⟩, ⟨areaIndex (0,1,3),true,(197537/500000)⟩,
   ⟨areaIndex (2,5,9),true,(144533/200000)⟩, ⟨areaIndex (2,3,5),true,(707693/1000000)⟩, ⟨areaIndex (1,4,9),true,(180247/250000)⟩,
   ⟨areaIndex (1,3,4),true,(22063/31250)⟩, ⟨areaIndex (4,7,8),false,(48507/200000)⟩, ⟨areaIndex (1,8,9),true,(259319/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 49,[21, 54, 245],⟨areaIndex (0,5,9),true,(425337/1000000)⟩⟩, .regular ⟨.polynomial 0,[235, 38, 18],⟨areaIndex (1,3,8),false,(53323/125000)⟩⟩,
   .regular ⟨.polynomial 51,[233, 13, 247],⟨areaIndex (1,5,8),false,(38801/62500)⟩⟩, .regular ⟨.polynomial 53,[20, 27, 55],⟨areaIndex (3,4,7),true,(370961/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[53, 28, 55],⟨areaIndex (3,5,7),true,(357103/1000000)⟩⟩, .regular ⟨.polynomial 75,[56, 250, 28],⟨areaIndex (5,7,9),true,(68251/200000)⟩⟩,
   .regular ⟨.polynomial 3,[284, 67, 282, 15, 238],⟨areaIndex (1,2,3),true,(109481/1000000)⟩⟩, .regular ⟨.polynomial 55,[9, 260, 8, 271, 33],⟨areaIndex (0,3,9),true,(57461/500000)⟩⟩,
   .regular ⟨.polynomial 56,[1, 261, 17, 272, 34],⟨areaIndex (1,3,9),true,(57109/500000)⟩⟩, .regular ⟨.polynomial 57,[18, 33, 66, 26, 24],⟨areaIndex (1,3,8),true,(199843/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 263, 274, 265, 36],⟨areaIndex (3,5,9),true,(22429/200000)⟩⟩, .regular ⟨.polynomial 8,[44, 0, 17, 266, 202],⟨areaIndex (4,5,9),true,(115643/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(115643/1000000)⟩, ⟨areaIndex (3,5,9),true,(22429/200000)⟩, ⟨areaIndex (1,3,8),true,(199843/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(57109/500000)⟩, ⟨areaIndex (0,3,9),true,(57461/500000)⟩, ⟨areaIndex (1,2,3),true,(109481/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(68251/200000)⟩, ⟨areaIndex (3,5,7),true,(357103/1000000)⟩, ⟨areaIndex (3,4,7),true,(370961/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(38801/62500)⟩, ⟨areaIndex (1,3,8),false,(53323/125000)⟩, ⟨areaIndex (0,5,9),true,(425337/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 76,[283, 36, 278, 8, 22],⟨areaIndex (1,3,7),true,(91477/500000)⟩⟩, .regular ⟨.polynomial 9,[17, 30, 298, 50, 11],⟨areaIndex (0,4,8),true,(88397/500000)⟩⟩,
   .regular ⟨.polynomial 61,[23, 293, 267, 28, 5, 58, 246],⟨areaIndex (0,3,7),true,(52279/500000)⟩⟩, .regular ⟨.polynomial 11,[268, 19, 23, 300, 6, 1, 249],⟨areaIndex (0,8,9),true,(132753/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[46, 295, 275, 19, 293, 15, 255],⟨areaIndex (1,5,7),true,(125589/1000000)⟩⟩, .regular ⟨.polynomial 12,[288, 1, 283, 56, 54, 296, 258],⟨areaIndex (4,7,8),true,(117421/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 2, 284, 17, 53, 297, 259],⟨areaIndex (5,7,8),true,(831/6250)⟩⟩, .regular ⟨.polynomial 14,[52, 298, 278, 58, 281, 18, 258],⟨areaIndex (4,5,7),true,(15611/100000)⟩⟩,
   .regular ⟨.polynomial 18,[265, 29, 269, 292, 9, 57, 252],⟨areaIndex (3,5,8),true,(15797/125000)⟩⟩, .regular ⟨.polynomial 77,[28, 287, 16, 33, 280, 11, 18],⟨areaIndex (2,3,7),true,(214077/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[281, 33, 16, 34, 28, 288, 19],⟨areaIndex (2,7,9),true,(110881/500000)⟩⟩, .regular ⟨.polynomial 20,[289, 29, 46, 53, 34, 282, 41],⟨areaIndex (1,7,9),true,(7299/40000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(7299/40000)⟩, ⟨areaIndex (2,7,9),true,(110881/500000)⟩, ⟨areaIndex (2,3,7),true,(214077/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(15797/125000)⟩, ⟨areaIndex (4,5,7),true,(15611/100000)⟩, ⟨areaIndex (5,7,8),true,(831/6250)⟩,
   ⟨areaIndex (4,7,8),true,(117421/1000000)⟩, ⟨areaIndex (1,5,7),true,(125589/1000000)⟩, ⟨areaIndex (0,8,9),true,(132753/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(52279/500000)⟩, ⟨areaIndex (0,4,8),true,(88397/500000)⟩, ⟨areaIndex (1,3,7),true,(91477/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 79,[317, 1, 23, 301, 27, 283, 255],⟨areaIndex (0,2,7),true,(19939/200000)⟩⟩, .regular ⟨.polynomial 63,[30, 5, 25, 296, 318, 21, 258],⟨areaIndex (0,4,7),true,(68221/500000)⟩⟩,
   .regular ⟨.polynomial 81,[55, 271, 63, 25, 30, 14, 257],⟨areaIndex (0,4,8),true,(182449/1000000)⟩⟩, .regular ⟨.polynomial 64,[5, 272, 51, 33, 68, 16, 43],⟨areaIndex (2,3,8),true,(180949/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[58, 51, 34, 294, 304, 9, 259],⟨areaIndex (2,7,8),true,(96181/1000000)⟩⟩, .regular ⟨.polynomial 65,[38, 274, 284, 40, 301, 278, 262],⟨areaIndex (4,8,9),true,(51569/500000)⟩⟩,
   .regular ⟨.polynomial 85,[5, 15, 8],⟨areaIndex (0,2,3),true,(41833/100000)⟩⟩, .regular ⟨.polynomial 27,[6, 310, 8],⟨areaIndex (0,2,9),true,(414457/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[5, 16, 2],⟨areaIndex (0,4,9),true,(20917/50000)⟩⟩, .regular ⟨.polynomial 67,[54, 17, 278],⟨areaIndex (0,5,9),true,(21371/50000)⟩⟩,
   .regular ⟨.polynomial 30,[305, 300, 16],⟨areaIndex (1,4,8),true,(303421/1000000)⟩⟩, .regular ⟨.polynomial 83,[267, 46, 5],⟨areaIndex (1,4,8),false,(520499/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(520499/1000000)⟩, ⟨areaIndex (1,4,8),true,(303421/1000000)⟩, ⟨areaIndex (0,5,9),true,(21371/50000)⟩,
   ⟨areaIndex (0,4,9),true,(20917/50000)⟩, ⟨areaIndex (0,2,9),true,(414457/1000000)⟩, ⟨areaIndex (0,2,3),true,(41833/100000)⟩,
   ⟨areaIndex (4,8,9),true,(51569/500000)⟩, ⟨areaIndex (2,7,8),true,(96181/1000000)⟩, ⟨areaIndex (2,3,8),true,(180949/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(182449/1000000)⟩, ⟨areaIndex (0,4,7),true,(68221/500000)⟩, ⟨areaIndex (0,2,7),true,(19939/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[19, 302, 17],⟨areaIndex (1,5,8),true,(351549/1000000)⟩⟩, .regular ⟨.polynomial 69,[9, 298, 54],⟨areaIndex (2,3,4),true,(85059/200000)⟩⟩,
   .regular ⟨.polynomial 32,[300, 297, 18],⟨areaIndex (2,4,5),true,(34211/100000)⟩⟩, .regular ⟨.polynomial 34,[18, 63, 20],⟨areaIndex (3,5,7),true,(182751/500000)⟩⟩,
   .regular ⟨.polynomial 35,[22, 10, 63],⟨areaIndex (4,7,9),true,(341697/1000000)⟩⟩, .support 84 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [319, 68] ⟨areaIndex (1,2,5),true,(59711/500000)⟩,
   .support 71 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [46, 6] ⟨areaIndex (0,1,4),true,(38597/250000)⟩, .regular ⟨.polynomial 36,[50],⟨areaIndex (3,4,5),false,(292307/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6],⟨areaIndex (2,4,5),false,(114941/200000)⟩⟩, .regular ⟨.polynomial 37,[6],⟨areaIndex (2,3,4),false,(65789/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[65, 312, 326, 60, 38, 37, 295],⟨areaIndex (3,7,9),true,(10033/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[288, 23, 326, 61, 332, 37, 296],⟨areaIndex (3,7,8),true,(10801/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(10801/100000)⟩, ⟨areaIndex (3,7,9),true,(10033/100000)⟩, ⟨areaIndex (2,3,4),false,(65789/100000)⟩,
   ⟨areaIndex (2,4,5),false,(114941/200000)⟩, ⟨areaIndex (3,4,5),false,(292307/1000000)⟩, ⟨areaIndex (0,1,4),true,(38597/250000)⟩,
   ⟨areaIndex (1,2,5),true,(59711/500000)⟩, ⟨areaIndex (4,7,9),true,(341697/1000000)⟩, ⟨areaIndex (3,5,7),true,(182751/500000)⟩,
   ⟨areaIndex (2,4,5),true,(34211/100000)⟩, ⟨areaIndex (2,3,4),true,(85059/200000)⟩, ⟨areaIndex (1,5,8),true,(351549/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[286, 65, 21, 333, 327, 1, 7],⟨areaIndex (7,8,9),true,(122483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[13, 31, 315, 320, 292, 62],⟨areaIndex (0,4,7),false,(439957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,4, false⟩,[14, 32, 316, 321, 14],⟨areaIndex (1,4,7),false,(155039/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[283, 21, 62, 16, 294, 292],⟨areaIndex (0,1,8),false,(8502/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[284, 22, 63, 17, 345, 335, 18],⟨areaIndex (0,5,8),true,(2599/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[284, 298, 64, 16, 11, 281],⟨areaIndex (2,5,8),false,(564413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[285, 299, 65, 17, 63, 309, 307],⟨areaIndex (3,4,8),true,(4737/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[246, 15, 314, 33, 283, 44],⟨areaIndex (5,7,9),false,(585523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 36, 315, 318, 10, 12],⟨areaIndex (3,4,7),false,(49227/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 38, 28, 316, 353, 350, 61],⟨areaIndex (0,1,7),true,(25893/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 40, 10, 3, 296, 8],⟨areaIndex (0,4,8),false,(263851/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[2, 41, 11, 4, 52, 337, 336],⟨areaIndex (1,2,8),true,(137741/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(137741/1000000)⟩, ⟨areaIndex (0,4,8),false,(263851/500000)⟩, ⟨areaIndex (0,1,7),true,(25893/200000)⟩,
   ⟨areaIndex (3,4,7),false,(49227/100000)⟩, ⟨areaIndex (5,7,9),false,(585523/1000000)⟩, ⟨areaIndex (3,4,8),true,(4737/31250)⟩,
   ⟨areaIndex (2,5,8),false,(564413/1000000)⟩, ⟨areaIndex (0,5,8),true,(2599/12500)⟩, ⟨areaIndex (0,1,8),false,(8502/15625)⟩,
   ⟨areaIndex (1,4,7),false,(155039/500000)⟩, ⟨areaIndex (0,4,7),false,(439957/1000000)⟩, ⟨areaIndex (7,8,9),true,(122483/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,4, false⟩,[3, 42, 12, 5, 294, 9],⟨areaIndex (1,4,8),false,(510183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[4, 43, 13, 6, 52, 69, 37],⟨areaIndex (1,8,9),true,(16773/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[5, 44, 14, 7, 5],⟨areaIndex (4,7,8),false,(58169/250000)⟩⟩, .regular ⟨.polynomial 38,[329, 15],⟨areaIndex (1,3,4),true,(35393/50000)⟩⟩,
   .regular ⟨.polynomial 39,[330, 15],⟨areaIndex (1,4,9),true,(722333/1000000)⟩⟩, .regular ⟨.polynomial 41,[36, 17],⟨areaIndex (2,3,5),true,(711041/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[37, 17],⟨areaIndex (2,5,9),true,(362757/500000)⟩⟩, .regular ⟨.polynomial 43,[9, 52, 54],⟨areaIndex (0,1,3),true,(416977/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 348, 334],⟨areaIndex (0,1,8),true,(63093/200000)⟩⟩, .regular ⟨.polynomial 45,[11, 348, 45],⟨areaIndex (0,1,9),true,(20247/50000)⟩⟩,
   .regular ⟨.polynomial 47,[355, 43, 15],⟨areaIndex (0,3,4),true,(427033/1000000)⟩⟩, .regular ⟨.polynomial 48,[356, 18, 50],⟨areaIndex (0,3,5),true,(13353/31250)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(13353/31250)⟩, ⟨areaIndex (0,3,4),true,(427033/1000000)⟩, ⟨areaIndex (0,1,9),true,(20247/50000)⟩,
   ⟨areaIndex (0,1,8),true,(63093/200000)⟩, ⟨areaIndex (0,1,3),true,(416977/1000000)⟩, ⟨areaIndex (2,5,9),true,(362757/500000)⟩,
   ⟨areaIndex (2,3,5),true,(711041/1000000)⟩, ⟨areaIndex (1,4,9),true,(722333/1000000)⟩, ⟨areaIndex (1,3,4),true,(35393/50000)⟩,
   ⟨areaIndex (4,7,8),false,(58169/250000)⟩, ⟨areaIndex (1,8,9),true,(16773/62500)⟩, ⟨areaIndex (1,4,8),false,(510183/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 49,[19, 56, 317],⟨areaIndex (0,5,9),true,(433673/1000000)⟩⟩, .regular ⟨.polynomial 51,[304, 11, 318],⟨areaIndex (1,5,8),false,(611767/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[19, 26, 56],⟨areaIndex (3,4,7),true,(75403/200000)⟩⟩, .regular ⟨.polynomial 73,[54, 27, 56],⟨areaIndex (3,5,7),true,(183673/500000)⟩⟩,
   .regular ⟨.polynomial 75,[57, 321, 27],⟨areaIndex (5,7,9),true,(348443/1000000)⟩⟩, .regular ⟨.polynomial 3,[355, 68, 353, 13, 309],⟨areaIndex (1,2,3),true,(13831/125000)⟩⟩,
   .regular ⟨.polynomial 55,[47, 331, 7, 342, 32],⟨areaIndex (0,3,9),true,(119501/1000000)⟩⟩, .regular ⟨.polynomial 56,[1, 332, 15, 343, 33],⟨areaIndex (1,3,9),true,(23141/200000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 32, 67, 25, 23],⟨areaIndex (1,3,8),true,(211649/1000000)⟩⟩, .regular ⟨.polynomial 58,[15, 334, 345, 336, 35],⟨areaIndex (3,5,9),true,(5683/50000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 0, 15, 337, 273],⟨areaIndex (4,5,9),true,(58631/500000)⟩⟩, .regular ⟨.polynomial 76,[354, 35, 349, 8, 20],⟨areaIndex (1,3,7),true,(193863/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(193863/1000000)⟩, ⟨areaIndex (4,5,9),true,(58631/500000)⟩, ⟨areaIndex (3,5,9),true,(5683/50000)⟩,
   ⟨areaIndex (1,3,8),true,(211649/1000000)⟩, ⟨areaIndex (1,3,9),true,(23141/200000)⟩, ⟨areaIndex (0,3,9),true,(119501/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(13831/125000)⟩, ⟨areaIndex (5,7,9),true,(348443/1000000)⟩, ⟨areaIndex (3,5,7),true,(183673/500000)⟩,
   ⟨areaIndex (3,4,7),true,(75403/200000)⟩, ⟨areaIndex (1,5,8),false,(611767/1000000)⟩, ⟨areaIndex (0,5,9),true,(433673/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 61,[20, 363, 337, 26, 4, 58, 316],⟨areaIndex (0,3,7),true,(106073/1000000)⟩⟩, .regular ⟨.polynomial 11,[338, 16, 20, 370, 5, 58, 319],⟨areaIndex (0,8,9),true,(8379/62500)⟩⟩,
   .regular ⟨.polynomial 62,[44, 365, 345, 16, 363, 13, 325],⟨areaIndex (1,5,7),true,(64191/500000)⟩⟩, .regular ⟨.polynomial 86,[364, 1, 353, 55, 27, 366, 328],⟨areaIndex (2,7,8),true,(9641/100000)⟩⟩,
   .regular ⟨.polynomial 12,[359, 2, 354, 55, 53, 367, 329],⟨areaIndex (4,7,8),true,(120231/1000000)⟩⟩, .regular ⟨.polynomial 13,[2, 3, 355, 16, 52, 368, 330],⟨areaIndex (5,7,8),true,(17039/125000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 369, 349, 57, 352, 17, 329],⟨areaIndex (4,5,7),true,(160019/1000000)⟩⟩, .regular ⟨.polynomial 16,[376, 26, 340, 48, 12, 56, 325],⟨areaIndex (0,8,9),true,(8391/62500)⟩⟩,
   .regular ⟨.polynomial 18,[337, 28, 341, 364, 10, 57, 324],⟨areaIndex (3,5,8),true,(25519/200000)⟩⟩, .regular ⟨.polynomial 77,[27, 359, 17, 33, 352, 12, 19],⟨areaIndex (2,3,7),true,(8919/40000)⟩⟩,
   .regular ⟨.polynomial 78,[353, 32, 17, 34, 27, 360, 20],⟨areaIndex (2,7,9),true,(229541/1000000)⟩⟩, .regular ⟨.polynomial 20,[361, 28, 46, 53, 33, 354, 41],⟨areaIndex (1,7,9),true,(2371/12500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(2371/12500)⟩, ⟨areaIndex (2,7,9),true,(229541/1000000)⟩, ⟨areaIndex (2,3,7),true,(8919/40000)⟩,
   ⟨areaIndex (3,5,8),true,(25519/200000)⟩, ⟨areaIndex (0,8,9),true,(8391/62500)⟩, ⟨areaIndex (4,5,7),true,(160019/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(17039/125000)⟩, ⟨areaIndex (4,7,8),true,(120231/1000000)⟩, ⟨areaIndex (2,7,8),true,(9641/100000)⟩,
   ⟨areaIndex (1,5,7),true,(64191/500000)⟩, ⟨areaIndex (0,8,9),true,(8379/62500)⟩, ⟨areaIndex (0,3,7),true,(106073/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 79,[389, 1, 23, 373, 26, 355, 327],⟨areaIndex (0,2,7),true,(319/3125)⟩⟩, .regular ⟨.polynomial 63,[29, 6, 25, 368, 390, 22, 330],⟨areaIndex (0,4,7),true,(71469/500000)⟩⟩,
   .regular ⟨.polynomial 81,[55, 343, 63, 25, 29, 15, 329],⟨areaIndex (0,4,8),true,(93993/500000)⟩⟩, .regular ⟨.polynomial 64,[5, 344, 51, 32, 11, 17, 43],⟨areaIndex (2,3,8),true,(46991/250000)⟩⟩,
   .regular ⟨.polynomial 82,[58, 51, 33, 366, 376, 10, 331],⟨areaIndex (2,7,8),true,(97393/1000000)⟩⟩, .regular ⟨.polynomial 65,[37, 346, 356, 39, 373, 350, 334],⟨areaIndex (4,8,9),true,(52081/500000)⟩⟩,
   .regular ⟨.polynomial 85,[5, 17, 8],⟨areaIndex (0,2,3),true,(53891/125000)⟩⟩, .regular ⟨.polynomial 27,[6, 382, 8],⟨areaIndex (0,2,9),true,(424621/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[19, 54, 47],⟨areaIndex (0,3,4),false,(413077/500000)⟩⟩, .regular ⟨.polynomial 66,[6, 13, 3],⟨areaIndex (0,4,9),true,(106601/250000)⟩⟩,
   .regular ⟨.polynomial 67,[53, 14, 351],⟨areaIndex (0,5,9),true,(54397/125000)⟩⟩, .regular ⟨.polynomial 30,[46, 373, 18],⟨areaIndex (1,4,7),false,(37119/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(37119/125000)⟩, ⟨areaIndex (0,5,9),true,(54397/125000)⟩, ⟨areaIndex (0,4,9),true,(106601/250000)⟩,
   ⟨areaIndex (0,3,4),false,(413077/500000)⟩, ⟨areaIndex (0,2,9),true,(424621/1000000)⟩, ⟨areaIndex (0,2,3),true,(53891/125000)⟩,
   ⟨areaIndex (4,8,9),true,(52081/500000)⟩, ⟨areaIndex (2,7,8),true,(97393/1000000)⟩, ⟨areaIndex (2,3,8),true,(46991/250000)⟩,
   ⟨areaIndex (0,4,8),true,(93993/500000)⟩, ⟨areaIndex (0,4,7),true,(71469/500000)⟩, ⟨areaIndex (0,2,7),true,(319/3125)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 30,[379, 374, 19],⟨areaIndex (1,4,8),true,(306231/1000000)⟩⟩, .regular ⟨.polynomial 31,[35, 375, 19],⟨areaIndex (1,5,7),false,(76491/200000)⟩⟩,
   .regular ⟨.polynomial 31,[23, 376, 20],⟨areaIndex (1,5,8),true,(178847/500000)⟩⟩, .regular ⟨.polynomial 69,[11, 372, 56],⟨areaIndex (2,3,4),true,(108137/250000)⟩⟩,
   .regular ⟨.polynomial 88,[303, 18, 371],⟨areaIndex (3,5,7),false,(23641/40000)⟩⟩, .regular ⟨.polynomial 32,[375, 372, 22],⟨areaIndex (2,4,5),true,(346019/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 66, 24],⟨areaIndex (3,5,7),true,(371917/1000000)⟩⟩, .regular ⟨.polynomial 35,[26, 13, 66],⟨areaIndex (4,7,9),true,(86719/250000)⟩⟩,
   .support 84 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [394, 71] ⟨areaIndex (1,2,5),true,(61131/500000)⟩, .support 71 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [48, 56] ⟨areaIndex (0,1,4),true,(79069/500000)⟩,
   .regular ⟨.polynomial 36,[52],⟨areaIndex (3,4,5),false,(288959/1000000)⟩⟩, .regular ⟨.polynomial 37,[7],⟨areaIndex (2,4,5),false,(141863/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(141863/250000)⟩, ⟨areaIndex (3,4,5),false,(288959/1000000)⟩, ⟨areaIndex (0,1,4),true,(79069/500000)⟩,
   ⟨areaIndex (1,2,5),true,(61131/500000)⟩, ⟨areaIndex (4,7,9),true,(86719/250000)⟩, ⟨areaIndex (3,5,7),true,(371917/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(346019/1000000)⟩, ⟨areaIndex (3,5,7),false,(23641/40000)⟩, ⟨areaIndex (2,3,4),true,(108137/250000)⟩,
   ⟨areaIndex (1,5,8),true,(178847/500000)⟩, ⟨areaIndex (1,5,7),false,(76491/200000)⟩, ⟨areaIndex (1,4,8),true,(306231/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 37,[6],⟨areaIndex (2,3,4),false,(653981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[69, 387, 401, 63, 42, 41, 370],⟨areaIndex (3,7,9),true,(10141/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[363, 26, 401, 64, 407, 41, 371],⟨areaIndex (3,7,8),true,(27417/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[18, 68, 24, 408, 402, 1, 7],⟨areaIndex (7,8,9),true,(30873/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[63, 35, 390, 395, 367, 65],⟨areaIndex (0,4,7),false,(53829/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[357, 23, 63, 16, 368, 366],⟨areaIndex (0,1,8),false,(270973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[358, 24, 64, 17, 419, 409, 19],⟨areaIndex (0,5,8),true,(8467/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[358, 372, 65, 16, 10, 355],⟨areaIndex (2,5,8),false,(555749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[359, 373, 66, 17, 64, 383, 381],⟨areaIndex (3,4,8),true,(1897/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[320, 14, 388, 35, 320],⟨areaIndex (2,3,7),false,(442083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[321, 15, 389, 36, 358, 48],⟨areaIndex (5,7,9),false,(9008/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 40, 390, 393, 10, 12],⟨areaIndex (3,4,7),false,(486977/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(486977/1000000)⟩, ⟨areaIndex (5,7,9),false,(9008/15625)⟩, ⟨areaIndex (2,3,7),false,(442083/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(1897/12500)⟩, ⟨areaIndex (2,5,8),false,(555749/1000000)⟩, ⟨areaIndex (0,5,8),true,(8467/40000)⟩,
   ⟨areaIndex (0,1,8),false,(270973/500000)⟩, ⟨areaIndex (0,4,7),false,(53829/125000)⟩, ⟨areaIndex (7,8,9),true,(30873/250000)⟩,
   ⟨areaIndex (3,7,8),true,(27417/250000)⟩, ⟨areaIndex (3,7,9),true,(10141/100000)⟩, ⟨areaIndex (2,3,4),false,(653981/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 42, 31, 391, 428, 425, 63],⟨areaIndex (0,1,7),true,(130227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 44, 10, 4, 28, 8],⟨areaIndex (0,4,8),false,(129211/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[2, 45, 11, 5, 56, 412, 411],⟨areaIndex (1,2,8),true,(34811/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, false⟩,[3, 46, 12, 6, 369, 27],⟨areaIndex (1,4,8),false,(49891/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[4, 47, 13, 7, 56, 71, 40],⟨areaIndex (1,8,9),true,(275371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[5, 48, 14, 8, 5],⟨areaIndex (4,7,8),false,(225549/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[404, 15],⟨areaIndex (1,3,4),true,(354759/500000)⟩⟩, .regular ⟨.polynomial 39,[405, 15],⟨areaIndex (1,4,9),true,(361671/500000)⟩⟩,
   .regular ⟨.polynomial 41,[39, 17],⟨areaIndex (2,3,5),true,(713911/1000000)⟩⟩, .regular ⟨.polynomial 42,[40, 17],⟨areaIndex (2,5,9),true,(145547/200000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 57, 58],⟨areaIndex (0,1,3),true,(430163/1000000)⟩⟩, .regular ⟨.polynomial 44,[10, 423, 409],⟨areaIndex (0,1,8),true,(316227/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(316227/1000000)⟩, ⟨areaIndex (0,1,3),true,(430163/1000000)⟩, ⟨areaIndex (2,5,9),true,(145547/200000)⟩,
   ⟨areaIndex (2,3,5),true,(713911/1000000)⟩, ⟨areaIndex (1,4,9),true,(361671/500000)⟩, ⟨areaIndex (1,3,4),true,(354759/500000)⟩,
   ⟨areaIndex (4,7,8),false,(225549/1000000)⟩, ⟨areaIndex (1,8,9),true,(275371/1000000)⟩, ⟨areaIndex (1,4,8),false,(49891/100000)⟩,
   ⟨areaIndex (1,2,8),true,(34811/250000)⟩, ⟨areaIndex (0,4,8),false,(129211/250000)⟩, ⟨areaIndex (0,1,7),true,(130227/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 45,[11, 423, 48],⟨areaIndex (0,1,9),true,(412907/1000000)⟩⟩, .regular ⟨.polynomial 47,[430, 46, 16],⟨areaIndex (0,3,4),true,(216373/500000)⟩⟩,
   .regular ⟨.polynomial 48,[431, 19, 53],⟨areaIndex (0,3,5),true,(43227/100000)⟩⟩, .regular ⟨.polynomial 49,[20, 55, 392],⟨areaIndex (0,5,9),true,(438931/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[379, 11, 393],⟨areaIndex (1,5,8),false,(151191/250000)⟩⟩, .regular ⟨.polynomial 53,[20, 26, 60],⟨areaIndex (3,4,7),true,(381659/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[57, 27, 60],⟨areaIndex (3,5,7),true,(14943/40000)⟩⟩, .regular ⟨.polynomial 75,[61, 396, 27],⟨areaIndex (5,7,9),true,(88201/250000)⟩⟩,
   .regular ⟨.polynomial 3,[430, 72, 428, 13, 384],⟨areaIndex (1,2,3),true,(111293/1000000)⟩⟩, .regular ⟨.polynomial 55,[50, 406, 7, 417, 32],⟨areaIndex (0,3,9),true,(3839/31250)⟩⟩,
   .regular ⟨.polynomial 56,[1, 407, 15, 418, 33],⟨areaIndex (1,3,9),true,(29181/250000)⟩⟩, .regular ⟨.polynomial 57,[16, 32, 71, 26, 23],⟨areaIndex (1,3,8),true,(220199/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(220199/1000000)⟩, ⟨areaIndex (1,3,9),true,(29181/250000)⟩, ⟨areaIndex (0,3,9),true,(3839/31250)⟩,
   ⟨areaIndex (1,2,3),true,(111293/1000000)⟩, ⟨areaIndex (5,7,9),true,(88201/250000)⟩, ⟨areaIndex (3,5,7),true,(14943/40000)⟩,
   ⟨areaIndex (3,4,7),true,(381659/1000000)⟩, ⟨areaIndex (1,5,8),false,(151191/250000)⟩, ⟨areaIndex (0,5,9),true,(438931/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(43227/100000)⟩, ⟨areaIndex (0,3,4),true,(216373/500000)⟩, ⟨areaIndex (0,1,9),true,(412907/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 58,[15, 409, 420, 411, 35],⟨areaIndex (3,5,9),true,(114747/1000000)⟩⟩, .regular ⟨.polynomial 8,[43, 0, 15, 412, 348],⟨areaIndex (4,5,9),true,(59197/500000)⟩⟩,
   .regular ⟨.polynomial 89,[48, 28, 74, 417, 7],⟨areaIndex (1,2,7),false,(404331/1000000)⟩⟩, .regular ⟨.polynomial 90,[75, 68, 430, 8, 27],⟨areaIndex (1,5,7),true,(27009/200000)⟩⟩,
   .regular ⟨.polynomial 76,[431, 37, 426, 10, 22],⟨areaIndex (1,3,7),true,(202587/1000000)⟩⟩, .regular ⟨.polynomial 61,[22, 440, 414, 28, 6, 63, 393],⟨areaIndex (0,3,7),true,(6709/62500)⟩⟩,
   .regular ⟨.polynomial 11,[415, 18, 22, 447, 7, 63, 396],⟨areaIndex (0,8,9),true,(169/1250)⟩⟩, .regular ⟨.polynomial 86,[440, 0, 429, 59, 28, 442, 404],⟨areaIndex (2,7,8),true,(98209/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[435, 1, 430, 58, 55, 443, 405],⟨areaIndex (4,7,8),true,(121919/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 2, 431, 17, 54, 444, 406],⟨areaIndex (5,7,8),true,(27899/200000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 445, 425, 60, 428, 18, 405],⟨areaIndex (4,5,7),true,(20291/125000)⟩⟩, .regular ⟨.polynomial 16,[452, 27, 416, 49, 13, 58, 401],⟨areaIndex (0,8,9),true,(17039/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(17039/125000)⟩, ⟨areaIndex (4,5,7),true,(20291/125000)⟩, ⟨areaIndex (5,7,8),true,(27899/200000)⟩,
   ⟨areaIndex (4,7,8),true,(121919/1000000)⟩, ⟨areaIndex (2,7,8),true,(98209/1000000)⟩, ⟨areaIndex (0,8,9),true,(169/1250)⟩,
   ⟨areaIndex (0,3,7),true,(6709/62500)⟩, ⟨areaIndex (1,3,7),true,(202587/1000000)⟩, ⟨areaIndex (1,5,7),true,(27009/200000)⟩,
   ⟨areaIndex (1,2,7),false,(404331/1000000)⟩, ⟨areaIndex (4,5,9),true,(59197/500000)⟩, ⟨areaIndex (3,5,9),true,(114747/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 18,[413, 29, 417, 440, 11, 59, 400],⟨areaIndex (3,5,8),true,(32127/250000)⟩⟩, .regular ⟨.polynomial 77,[28, 435, 18, 34, 428, 13, 20],⟨areaIndex (2,3,7),true,(11483/50000)⟩⟩,
   .regular ⟨.polynomial 78,[429, 33, 18, 35, 28, 436, 21],⟨areaIndex (2,7,9),true,(7359/31250)⟩⟩, .regular ⟨.polynomial 20,[437, 29, 47, 54, 34, 430, 43],⟨areaIndex (1,7,9),true,(195029/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[465, 1, 24, 449, 27, 431, 403],⟨areaIndex (0,2,7),true,(103913/1000000)⟩⟩, .regular ⟨.polynomial 63,[30, 6, 26, 444, 466, 23, 406],⟨areaIndex (0,4,7),true,(5879/40000)⟩⟩,
   .regular ⟨.polynomial 81,[56, 419, 65, 26, 30, 16, 405],⟨areaIndex (0,4,8),true,(19171/100000)⟩⟩, .regular ⟨.polynomial 64,[5, 420, 52, 33, 11, 18, 44],⟨areaIndex (2,3,8),true,(195029/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[59, 52, 34, 442, 452, 10, 407],⟨areaIndex (2,7,8),true,(49197/500000)⟩⟩, .regular ⟨.polynomial 91,[432, 53, 10, 426, 27, 422, 64],⟨areaIndex (4,8,9),true,(10503/100000)⟩⟩,
   .regular ⟨.polynomial 85,[5, 16, 8],⟨areaIndex (0,2,3),true,(440917/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 458, 8],⟨areaIndex (0,2,9),true,(432401/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(432401/1000000)⟩, ⟨areaIndex (0,2,3),true,(440917/1000000)⟩, ⟨areaIndex (4,8,9),true,(10503/100000)⟩,
   ⟨areaIndex (2,7,8),true,(49197/500000)⟩, ⟨areaIndex (2,3,8),true,(195029/1000000)⟩, ⟨areaIndex (0,4,8),true,(19171/100000)⟩,
   ⟨areaIndex (0,4,7),true,(5879/40000)⟩, ⟨areaIndex (0,2,7),true,(103913/1000000)⟩, ⟨areaIndex (1,7,9),true,(195029/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(7359/31250)⟩, ⟨areaIndex (2,3,7),true,(11483/50000)⟩, ⟨areaIndex (3,5,8),true,(32127/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 87,[18, 55, 48],⟨areaIndex (0,3,4),false,(162053/200000)⟩⟩, .regular ⟨.polynomial 66,[6, 13, 3],⟨areaIndex (0,4,9),true,(108263/250000)⟩⟩,
   .regular ⟨.polynomial 67,[55, 14, 427],⟨areaIndex (0,5,9),true,(440987/1000000)⟩⟩, .regular ⟨.polynomial 92,[24, 22, 53],⟨areaIndex (1,2,3),false,(643827/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[48, 450, 19],⟨areaIndex (1,4,7),false,(283991/1000000)⟩⟩, .regular ⟨.polynomial 30,[456, 451, 20],⟨areaIndex (1,4,8),true,(307919/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[37, 452, 20],⟨areaIndex (1,5,7),false,(372269/1000000)⟩⟩, .regular ⟨.polynomial 31,[27, 453, 21],⟨areaIndex (1,5,8),true,(18377/50000)⟩⟩,
   .regular ⟨.polynomial 69,[12, 449, 59],⟨areaIndex (2,3,4),true,(439789/1000000)⟩⟩, .regular ⟨.polynomial 88,[380, 19, 448],⟨areaIndex (3,5,7),false,(29217/50000)⟩⟩,
   .regular ⟨.polynomial 32,[452, 449, 23],⟨areaIndex (2,4,5),true,(43541/125000)⟩⟩, .regular ⟨.polynomial 34,[22, 68, 25],⟨areaIndex (3,5,7),true,(377671/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(377671/1000000)⟩, ⟨areaIndex (2,4,5),true,(43541/125000)⟩, ⟨areaIndex (3,5,7),false,(29217/50000)⟩,
   ⟨areaIndex (2,3,4),true,(439789/1000000)⟩, ⟨areaIndex (1,5,8),true,(18377/50000)⟩, ⟨areaIndex (1,5,7),false,(372269/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(307919/1000000)⟩, ⟨areaIndex (1,4,7),false,(283991/1000000)⟩, ⟨areaIndex (1,2,3),false,(643827/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(440987/1000000)⟩, ⟨areaIndex (0,4,9),true,(108263/250000)⟩, ⟨areaIndex (0,3,4),false,(162053/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 35,[27, 14, 68],⟨areaIndex (4,7,9),true,(350441/1000000)⟩⟩, .support 84 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [471, 73] ⟨areaIndex (1,2,5),true,(1553/12500)⟩,
   .support 71 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [50, 58] ⟨areaIndex (0,1,4),true,(32401/200000)⟩, .regular ⟨.polynomial 36,[54],⟨areaIndex (3,4,5),false,(286089/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7],⟨areaIndex (2,4,5),false,(560211/1000000)⟩⟩, .regular ⟨.polynomial 37,[6],⟨areaIndex (2,3,4),false,(81459/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[72, 464, 478, 65, 44, 43, 447],⟨areaIndex (3,7,9),true,(102193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[440, 27, 478, 66, 484, 43, 448],⟨areaIndex (3,7,8),true,(110869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[19, 71, 25, 485, 479, 1, 7],⟨areaIndex (7,8,9),true,(124723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[65, 36, 467, 472, 444, 67],⟨areaIndex (0,4,7),false,(212489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[434, 24, 65, 16, 445, 443],⟨areaIndex (0,1,8),false,(540201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[435, 25, 66, 17, 496, 486, 20],⟨areaIndex (0,5,8),true,(42871/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(42871/200000)⟩, ⟨areaIndex (0,1,8),false,(540201/1000000)⟩, ⟨areaIndex (0,4,7),false,(212489/500000)⟩,
   ⟨areaIndex (7,8,9),true,(124723/1000000)⟩, ⟨areaIndex (3,7,8),true,(110869/1000000)⟩, ⟨areaIndex (3,7,9),true,(102193/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(81459/125000)⟩, ⟨areaIndex (2,4,5),false,(560211/1000000)⟩, ⟨areaIndex (3,4,5),false,(286089/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(32401/200000)⟩, ⟨areaIndex (1,2,5),true,(1553/12500)⟩, ⟨areaIndex (4,7,9),true,(350441/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[436, 26, 67, 18, 20, 6, 468],⟨areaIndex (2,3,8),false,(78209/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[436, 450, 68, 17, 11, 433],⟨areaIndex (2,5,8),false,(68633/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[437, 451, 69, 18, 67, 461, 459],⟨areaIndex (3,4,8),true,(151919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[398, 15, 466, 37, 398],⟨areaIndex (2,3,7),false,(436329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[399, 16, 467, 38, 436, 51],⟨areaIndex (5,7,9),false,(142437/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 42, 468, 471, 11, 13],⟨areaIndex (3,4,7),false,(482799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 44, 33, 469, 506, 503, 66],⟨areaIndex (0,1,7),true,(13081/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 46, 11, 4, 30, 9],⟨areaIndex (0,4,8),false,(251481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[2, 47, 12, 5, 59, 490, 489],⟨areaIndex (1,2,8),true,(35083/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, false⟩,[3, 48, 13, 6, 447, 28],⟨areaIndex (1,4,8),false,(244591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[4, 49, 14, 7, 59, 74, 42],⟨areaIndex (1,8,9),true,(140333/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[5, 50, 15, 8, 5],⟨areaIndex (4,7,8),false,(220011/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(220011/1000000)⟩, ⟨areaIndex (1,8,9),true,(140333/500000)⟩, ⟨areaIndex (1,4,8),false,(244591/500000)⟩,
   ⟨areaIndex (1,2,8),true,(35083/250000)⟩, ⟨areaIndex (0,4,8),false,(251481/500000)⟩, ⟨areaIndex (0,1,7),true,(13081/100000)⟩,
   ⟨areaIndex (3,4,7),false,(482799/1000000)⟩, ⟨areaIndex (5,7,9),false,(142437/250000)⟩, ⟨areaIndex (2,3,7),false,(436329/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(151919/1000000)⟩, ⟨areaIndex (2,5,8),false,(68633/125000)⟩, ⟨areaIndex (2,3,8),false,(78209/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 38,[482, 16],⟨areaIndex (1,3,4),true,(710719/1000000)⟩⟩, .regular ⟨.polynomial 39,[483, 16],⟨areaIndex (1,4,9),true,(724573/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[41, 18],⟨areaIndex (2,3,5),true,(716113/1000000)⟩⟩, .regular ⟨.polynomial 42,[42, 18],⟨areaIndex (2,5,9),true,(729967/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 58, 59],⟨areaIndex (0,1,3),true,(440741/1000000)⟩⟩, .regular ⟨.polynomial 44,[10, 501, 487],⟨areaIndex (0,1,8),true,(31681/100000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 501, 50],⟨areaIndex (0,1,9),true,(418839/1000000)⟩⟩, .regular ⟨.polynomial 48,[508, 19, 54],⟨areaIndex (0,3,5),true,(435863/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[20, 56, 469],⟨areaIndex (0,5,9),true,(443667/1000000)⟩⟩, .regular ⟨.polynomial 51,[456, 10, 470],⟨areaIndex (1,5,8),false,(599469/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[19, 26, 61],⟨areaIndex (3,4,7),true,(384707/1000000)⟩⟩, .regular ⟨.polynomial 73,[58, 27, 61],⟨areaIndex (3,5,7),true,(47359/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(47359/125000)⟩, ⟨areaIndex (3,4,7),true,(384707/1000000)⟩, ⟨areaIndex (1,5,8),false,(599469/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(443667/1000000)⟩, ⟨areaIndex (0,3,5),true,(435863/1000000)⟩, ⟨areaIndex (0,1,9),true,(418839/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(31681/100000)⟩, ⟨areaIndex (0,1,3),true,(440741/1000000)⟩, ⟨areaIndex (2,5,9),true,(729967/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(716113/1000000)⟩, ⟨areaIndex (1,4,9),true,(724573/1000000)⟩, ⟨areaIndex (1,3,4),true,(710719/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 74,[63, 50, 27],⟨areaIndex (4,7,9),true,(43959/125000)⟩⟩, .regular ⟨.polynomial 75,[63, 474, 28],⟨areaIndex (5,7,9),true,(178609/500000)⟩⟩,
   .regular ⟨.polynomial 3,[508, 75, 506, 13, 462],⟨areaIndex (1,2,3),true,(111741/1000000)⟩⟩, .regular ⟨.polynomial 93,[52, 480, 516, 495, 26],⟨areaIndex (0,3,9),true,(63489/500000)⟩⟩,
   .regular ⟨.polynomial 56,[1, 485, 15, 496, 34],⟨areaIndex (1,3,9),true,(117373/1000000)⟩⟩, .regular ⟨.polynomial 57,[16, 33, 72, 26, 23],⟨areaIndex (1,3,8),true,(113477/500000)⟩⟩,
   .regular ⟨.polynomial 58,[15, 487, 498, 489, 36],⟨areaIndex (3,5,9),true,(28867/250000)⟩⟩, .regular ⟨.polynomial 8,[44, 0, 15, 490, 426],⟨areaIndex (4,5,9),true,(14899/125000)⟩⟩,
   .regular ⟨.polynomial 89,[49, 28, 75, 495, 8],⟨areaIndex (1,2,7),false,(378997/1000000)⟩⟩, .regular ⟨.polynomial 90,[76, 70, 508, 9, 27],⟨areaIndex (1,5,7),true,(28219/200000)⟩⟩,
   .regular ⟨.polynomial 76,[509, 38, 504, 11, 22],⟨areaIndex (1,3,7),true,(209483/1000000)⟩⟩, .regular ⟨.polynomial 94,[510, 38, 505, 10, 23],⟨areaIndex (1,7,9),true,(1611/8000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(1611/8000)⟩, ⟨areaIndex (1,3,7),true,(209483/1000000)⟩, ⟨areaIndex (1,5,7),true,(28219/200000)⟩,
   ⟨areaIndex (1,2,7),false,(378997/1000000)⟩, ⟨areaIndex (4,5,9),true,(14899/125000)⟩, ⟨areaIndex (3,5,9),true,(28867/250000)⟩,
   ⟨areaIndex (1,3,8),true,(113477/500000)⟩, ⟨areaIndex (1,3,9),true,(117373/1000000)⟩, ⟨areaIndex (0,3,9),true,(63489/500000)⟩,
   ⟨areaIndex (1,2,3),true,(111741/1000000)⟩, ⟨areaIndex (5,7,9),true,(178609/500000)⟩, ⟨areaIndex (4,7,9),true,(43959/125000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 61,[23, 519, 493, 29, 7, 66, 472],⟨areaIndex (0,3,7),true,(54087/500000)⟩⟩, .regular ⟨.polynomial 86,[518, 73, 507, 61, 28, 520, 482],⟨areaIndex (2,7,8),true,(99611/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[513, 74, 508, 60, 56, 521, 483],⟨areaIndex (4,7,8),true,(61623/500000)⟩⟩, .regular ⟨.polynomial 13,[5, 75, 509, 18, 55, 522, 484],⟨areaIndex (5,7,8),true,(143017/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[529, 26, 493, 49, 12, 58, 478],⟨areaIndex (0,8,9),true,(69269/500000)⟩⟩, .regular ⟨.polynomial 18,[490, 28, 494, 517, 10, 59, 477],⟨areaIndex (3,5,8),true,(64553/500000)⟩⟩,
   .regular ⟨.polynomial 77,[27, 512, 18, 33, 505, 12, 20],⟨areaIndex (2,3,7),true,(58749/250000)⟩⟩, .regular ⟨.polynomial 78,[506, 32, 17, 34, 27, 513, 21],⟨areaIndex (2,7,9),true,(240409/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[541, 0, 23, 525, 25, 507, 479],⟨areaIndex (0,2,7),true,(52701/500000)⟩⟩, .regular ⟨.polynomial 95,[58, 49, 508, 42, 511, 3, 44],⟨areaIndex (4,5,7),true,(20699/125000)⟩⟩,
   .regular ⟨.polynomial 63,[29, 0, 26, 521, 543, 23, 483],⟨areaIndex (0,4,7),true,(75393/500000)⟩⟩, .regular ⟨.polynomial 81,[56, 496, 65, 26, 29, 15, 482],⟨areaIndex (0,4,8),true,(194671/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(194671/1000000)⟩, ⟨areaIndex (0,4,7),true,(75393/500000)⟩, ⟨areaIndex (4,5,7),true,(20699/125000)⟩,
   ⟨areaIndex (0,2,7),true,(52701/500000)⟩, ⟨areaIndex (2,7,9),true,(240409/1000000)⟩, ⟨areaIndex (2,3,7),true,(58749/250000)⟩,
   ⟨areaIndex (3,5,8),true,(64553/500000)⟩, ⟨areaIndex (0,8,9),true,(69269/500000)⟩, ⟨areaIndex (5,7,8),true,(143017/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(61623/500000)⟩, ⟨areaIndex (2,7,8),true,(99611/1000000)⟩, ⟨areaIndex (0,3,7),true,(54087/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 64,[5, 497, 52, 32, 10, 17, 43],⟨areaIndex (2,3,8),true,(12537/62500)⟩⟩, .regular ⟨.polynomial 91,[508, 52, 3, 502, 26, 498, 63],⟨areaIndex (4,8,9),true,(13429/125000)⟩⟩,
   .regular ⟨.polynomial 85,[5, 13, 7],⟨areaIndex (0,2,3),true,(112143/250000)⟩⟩, .regular ⟨.polynomial 27,[6, 534, 7],⟨areaIndex (0,2,9),true,(438811/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[15, 54, 46],⟨areaIndex (0,3,4),false,(799603/1000000)⟩⟩, .regular ⟨.polynomial 66,[5, 12, 3],⟨areaIndex (0,4,9),true,(440641/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[54, 13, 503],⟨areaIndex (0,5,9),true,(445893/1000000)⟩⟩, .regular ⟨.polynomial 92,[22, 20, 51],⟨areaIndex (1,2,3),false,(605843/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[46, 526, 17],⟨areaIndex (1,4,7),false,(34117/125000)⟩⟩, .regular ⟨.polynomial 30,[532, 527, 18],⟨areaIndex (1,4,8),true,(154623/500000)⟩⟩,
   .regular ⟨.polynomial 31,[36, 528, 18],⟨areaIndex (1,5,7),false,(90863/250000)⟩⟩, .regular ⟨.polynomial 31,[25, 529, 19],⟨areaIndex (1,5,8),true,(47139/125000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(47139/125000)⟩, ⟨areaIndex (1,5,7),false,(90863/250000)⟩, ⟨areaIndex (1,4,8),true,(154623/500000)⟩,
   ⟨areaIndex (1,4,7),false,(34117/125000)⟩, ⟨areaIndex (1,2,3),false,(605843/1000000)⟩, ⟨areaIndex (0,5,9),true,(445893/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(440641/1000000)⟩, ⟨areaIndex (0,3,4),false,(799603/1000000)⟩, ⟨areaIndex (0,2,9),true,(438811/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(112143/250000)⟩, ⟨areaIndex (4,8,9),true,(13429/125000)⟩, ⟨areaIndex (2,3,8),true,(12537/62500)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 69,[11, 525, 57],⟨areaIndex (2,3,4),true,(445511/1000000)⟩⟩, .regular ⟨.polynomial 88,[456, 18, 524],⟨areaIndex (3,5,7),false,(144751/250000)⟩⟩,
   .regular ⟨.polynomial 32,[528, 525, 16],⟨areaIndex (2,4,5),true,(43949/125000)⟩⟩, .regular ⟨.polynomial 34,[21, 67, 23],⟨areaIndex (3,5,7),true,(23937/62500)⟩⟩,
   .regular ⟨.polynomial 35,[25, 14, 67],⟨areaIndex (4,7,9),true,(355401/1000000)⟩⟩, .support 84 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [547, 72] ⟨areaIndex (1,2,5),true,(25243/200000)⟩,
   .support 71 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [48, 56] ⟨areaIndex (0,1,4),true,(41329/250000)⟩, .regular ⟨.polynomial 36,[52],⟨areaIndex (3,4,5),false,(283887/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7],⟨areaIndex (2,4,5),false,(554489/1000000)⟩⟩, .regular ⟨.polynomial 37,[6],⟨areaIndex (2,3,4),false,(81051/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[71, 540, 554, 63, 42, 41, 523],⟨areaIndex (3,7,9),true,(20609/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[516, 35, 554, 64, 560, 41, 524],⟨areaIndex (3,7,8),true,(55909/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(55909/500000)⟩, ⟨areaIndex (3,7,9),true,(20609/200000)⟩, ⟨areaIndex (2,3,4),false,(81051/125000)⟩,
   ⟨areaIndex (2,4,5),false,(554489/1000000)⟩, ⟨areaIndex (3,4,5),false,(283887/1000000)⟩, ⟨areaIndex (0,1,4),true,(41329/250000)⟩,
   ⟨areaIndex (1,2,5),true,(25243/200000)⟩, ⟨areaIndex (4,7,9),true,(355401/1000000)⟩, ⟨areaIndex (3,5,7),true,(23937/62500)⟩,
   ⟨areaIndex (2,4,5),true,(43949/125000)⟩, ⟨areaIndex (3,5,7),false,(144751/250000)⟩, ⟨areaIndex (2,3,4),true,(445511/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[19, 69, 24, 561, 555, 1, 7],⟨areaIndex (7,8,9),true,(31491/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[63, 34, 543, 548, 520, 65],⟨areaIndex (0,4,7),false,(42037/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[510, 24, 63, 16, 521, 519],⟨areaIndex (0,1,8),false,(134393/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[511, 25, 64, 17, 572, 562, 20],⟨areaIndex (0,5,8),true,(216597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[512, 26, 65, 18, 20, 6, 544],⟨areaIndex (2,3,8),false,(383559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[512, 526, 66, 17, 11, 509],⟨areaIndex (2,5,8),false,(135991/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[513, 527, 67, 18, 65, 537, 535],⟨areaIndex (3,4,8),true,(152033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[474, 15, 542, 36, 474],⟨areaIndex (2,3,7),false,(13469/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[475, 16, 543, 37, 512, 49],⟨areaIndex (5,7,9),false,(141091/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 35, 544, 547, 11, 13],⟨areaIndex (3,4,7),false,(239259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 42, 44, 545, 582, 579, 64],⟨areaIndex (0,1,7),true,(2051/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 44, 11, 4, 30, 9],⟨areaIndex (0,4,8),false,(492267/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(492267/1000000)⟩, ⟨areaIndex (0,1,7),true,(2051/15625)⟩, ⟨areaIndex (3,4,7),false,(239259/500000)⟩,
   ⟨areaIndex (5,7,9),false,(141091/250000)⟩, ⟨areaIndex (2,3,7),false,(13469/31250)⟩, ⟨areaIndex (3,4,8),true,(152033/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(135991/250000)⟩, ⟨areaIndex (2,3,8),false,(383559/1000000)⟩, ⟨areaIndex (0,5,8),true,(216597/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(134393/250000)⟩, ⟨areaIndex (0,4,7),false,(42037/100000)⟩, ⟨areaIndex (7,8,9),true,(31491/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[2, 45, 12, 5, 57, 566, 565],⟨areaIndex (1,2,8),true,(14129/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, false⟩,[3, 46, 13, 6, 523, 28],⟨areaIndex (1,4,8),false,(120079/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[4, 47, 14, 7, 57, 72, 50],⟨areaIndex (1,8,9),true,(285949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[5, 48, 15, 8, 5],⟨areaIndex (4,7,8),false,(214667/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[558, 16],⟨areaIndex (1,3,4),true,(177917/250000)⟩⟩, .regular ⟨.polynomial 39,[559, 16],⟨areaIndex (1,4,9),true,(362907/500000)⟩⟩,
   .regular ⟨.polynomial 41,[52, 18],⟨areaIndex (2,3,5),true,(718279/1000000)⟩⟩, .regular ⟨.polynomial 42,[53, 18],⟨areaIndex (2,5,9),true,(29297/40000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 55, 57],⟨areaIndex (0,1,3),true,(448921/1000000)⟩⟩, .regular ⟨.polynomial 44,[10, 577, 563],⟨areaIndex (0,1,8),true,(19829/62500)⟩⟩,
   .regular ⟨.polynomial 45,[11, 577, 58],⟨areaIndex (0,1,9),true,(425639/1000000)⟩⟩, .regular ⟨.polynomial 48,[584, 19, 53],⟨areaIndex (0,3,5),true,(438703/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(438703/1000000)⟩, ⟨areaIndex (0,1,9),true,(425639/1000000)⟩, ⟨areaIndex (0,1,8),true,(19829/62500)⟩,
   ⟨areaIndex (0,1,3),true,(448921/1000000)⟩, ⟨areaIndex (2,5,9),true,(29297/40000)⟩, ⟨areaIndex (2,3,5),true,(718279/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(362907/500000)⟩, ⟨areaIndex (1,3,4),true,(177917/250000)⟩, ⟨areaIndex (4,7,8),false,(214667/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(285949/1000000)⟩, ⟨areaIndex (1,4,8),false,(120079/250000)⟩, ⟨areaIndex (1,2,8),true,(14129/100000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 49,[20, 55, 545],⟨areaIndex (0,5,9),true,(89627/200000)⟩⟩, .regular ⟨.polynomial 51,[532, 10, 546],⟨areaIndex (1,5,8),false,(297093/500000)⟩⟩,
   .regular ⟨.polynomial 53,[19, 26, 59],⟨areaIndex (3,4,7),true,(387097/1000000)⟩⟩, .regular ⟨.polynomial 73,[57, 27, 59],⟨areaIndex (3,5,7),true,(383941/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[61, 50, 27],⟨areaIndex (4,7,9),true,(178321/500000)⟩⟩, .regular ⟨.polynomial 75,[61, 550, 28],⟨areaIndex (5,7,9),true,(361981/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[584, 73, 582, 13, 538],⟨areaIndex (1,2,3),true,(56023/500000)⟩⟩, .regular ⟨.polynomial 93,[52, 556, 592, 571, 26],⟨areaIndex (0,3,9),true,(8207/62500)⟩⟩,
   .regular ⟨.polynomial 56,[1, 561, 15, 572, 34],⟨areaIndex (1,3,9),true,(118143/1000000)⟩⟩, .regular ⟨.polynomial 57,[16, 33, 70, 26, 23],⟨areaIndex (1,3,8),true,(46571/200000)⟩⟩,
   .regular ⟨.polynomial 58,[15, 563, 574, 565, 36],⟨areaIndex (3,5,9),true,(2909/25000)⟩⟩, .regular ⟨.polynomial 8,[44, 0, 15, 566, 502],⟨areaIndex (4,5,9),true,(24041/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(24041/200000)⟩, ⟨areaIndex (3,5,9),true,(2909/25000)⟩, ⟨areaIndex (1,3,8),true,(46571/200000)⟩,
   ⟨areaIndex (1,3,9),true,(118143/1000000)⟩, ⟨areaIndex (0,3,9),true,(8207/62500)⟩, ⟨areaIndex (1,2,3),true,(56023/500000)⟩,
   ⟨areaIndex (5,7,9),true,(361981/1000000)⟩, ⟨areaIndex (4,7,9),true,(178321/500000)⟩, ⟨areaIndex (3,5,7),true,(383941/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(387097/1000000)⟩, ⟨areaIndex (1,5,8),false,(297093/500000)⟩, ⟨areaIndex (0,5,9),true,(89627/200000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 89,[49, 28, 73, 571, 8],⟨areaIndex (1,2,7),false,(178633/500000)⟩⟩, .regular ⟨.polynomial 90,[74, 63, 584, 9, 27],⟨areaIndex (1,5,7),true,(14711/100000)⟩⟩,
   .regular ⟨.polynomial 76,[585, 38, 580, 11, 22],⟨areaIndex (1,3,7),true,(13509/62500)⟩⟩, .regular ⟨.polynomial 94,[586, 38, 581, 10, 23],⟨areaIndex (1,7,9),true,(104539/500000)⟩⟩,
   .regular ⟨.polynomial 61,[23, 595, 569, 29, 7, 65, 548],⟨areaIndex (0,3,7),true,(681/6250)⟩⟩, .regular ⟨.polynomial 86,[594, 72, 583, 61, 28, 596, 558],⟨areaIndex (2,7,8),true,(100959/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[589, 73, 584, 60, 56, 597, 559],⟨areaIndex (4,7,8),true,(124811/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 74, 585, 18, 55, 598, 560],⟨areaIndex (5,7,8),true,(73361/500000)⟩⟩,
   .regular ⟨.polynomial 16,[605, 26, 569, 49, 12, 58, 554],⟨areaIndex (0,8,9),true,(7037/50000)⟩⟩, .regular ⟨.polynomial 18,[566, 28, 570, 593, 10, 59, 553],⟨areaIndex (3,5,8),true,(129691/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[27, 588, 18, 33, 581, 12, 20],⟨areaIndex (2,3,7),true,(60041/250000)⟩⟩, .regular ⟨.polynomial 78,[582, 32, 17, 34, 27, 589, 21],⟨areaIndex (2,7,9),true,(245467/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(245467/1000000)⟩, ⟨areaIndex (2,3,7),true,(60041/250000)⟩, ⟨areaIndex (3,5,8),true,(129691/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(7037/50000)⟩, ⟨areaIndex (5,7,8),true,(73361/500000)⟩, ⟨areaIndex (4,7,8),true,(124811/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(100959/1000000)⟩, ⟨areaIndex (0,3,7),true,(681/6250)⟩, ⟨areaIndex (1,7,9),true,(104539/500000)⟩,
   ⟨areaIndex (1,3,7),true,(13509/62500)⟩, ⟨areaIndex (1,5,7),true,(14711/100000)⟩, ⟨areaIndex (1,2,7),false,(178633/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 79,[617, 0, 23, 601, 25, 583, 555],⟨areaIndex (0,2,7),true,(106963/1000000)⟩⟩, .regular ⟨.polynomial 95,[58, 49, 584, 42, 587, 3, 44],⟨areaIndex (4,5,7),true,(170807/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[29, 0, 26, 597, 619, 23, 559],⟨areaIndex (0,4,7),true,(15501/100000)⟩⟩, .regular ⟨.polynomial 81,[56, 572, 65, 26, 29, 15, 558],⟨areaIndex (0,4,8),true,(98699/500000)⟩⟩,
   .regular ⟨.polynomial 64,[5, 573, 52, 32, 10, 17, 43],⟨areaIndex (2,3,8),true,(205507/1000000)⟩⟩, .regular ⟨.polynomial 91,[584, 52, 3, 578, 26, 574, 63],⟨areaIndex (4,8,9),true,(109843/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[5, 13, 7],⟨areaIndex (0,2,3),true,(456087/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 610, 7],⟨areaIndex (0,2,9),true,(44543/100000)⟩⟩,
   .regular ⟨.polynomial 87,[15, 54, 46],⟨areaIndex (0,3,4),false,(98741/125000)⟩⟩, .regular ⟨.polynomial 66,[5, 12, 3],⟨areaIndex (0,4,9),true,(447981/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[54, 13, 579],⟨areaIndex (0,5,9),true,(450337/1000000)⟩⟩, .regular ⟨.polynomial 92,[22, 20, 51],⟨areaIndex (1,2,3),false,(57213/100000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(57213/100000)⟩, ⟨areaIndex (0,5,9),true,(450337/1000000)⟩, ⟨areaIndex (0,4,9),true,(447981/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(98741/125000)⟩, ⟨areaIndex (0,2,9),true,(44543/100000)⟩, ⟨areaIndex (0,2,3),true,(456087/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(109843/1000000)⟩, ⟨areaIndex (2,3,8),true,(205507/1000000)⟩, ⟨areaIndex (0,4,8),true,(98699/500000)⟩,
   ⟨areaIndex (0,4,7),true,(15501/100000)⟩, ⟨areaIndex (4,5,7),true,(170807/1000000)⟩, ⟨areaIndex (0,2,7),true,(106963/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 30,[46, 602, 17],⟨areaIndex (1,4,7),false,(52501/200000)⟩⟩, .regular ⟨.polynomial 30,[608, 603, 18],⟨areaIndex (1,4,8),true,(310811/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[36, 604, 18],⟨areaIndex (1,5,7),false,(11077/31250)⟩⟩, .regular ⟨.polynomial 31,[25, 605, 19],⟨areaIndex (1,5,8),true,(24177/62500)⟩⟩,
   .regular ⟨.polynomial 69,[11, 601, 57],⟨areaIndex (2,3,4),true,(22527/50000)⟩⟩, .regular ⟨.polynomial 88,[532, 18, 600],⟨areaIndex (3,5,7),false,(143459/250000)⟩⟩,
   .regular ⟨.polynomial 32,[604, 601, 16],⟨areaIndex (2,4,5),true,(356807/1000000)⟩⟩, .regular ⟨.polynomial 34,[21, 67, 23],⟨areaIndex (3,5,7),true,(388231/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 14, 67],⟨areaIndex (4,7,9),true,(180309/500000)⟩⟩, .support 84 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [623, 72] ⟨areaIndex (1,2,5),true,(5111/40000)⟩,
   .support 71 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [48, 56] ⟨areaIndex (0,1,4),true,(168303/1000000)⟩, .regular ⟨.polynomial 36,[52],⟨areaIndex (3,4,5),false,(281721/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(281721/1000000)⟩, ⟨areaIndex (0,1,4),true,(168303/1000000)⟩, ⟨areaIndex (1,2,5),true,(5111/40000)⟩,
   ⟨areaIndex (4,7,9),true,(180309/500000)⟩, ⟨areaIndex (3,5,7),true,(388231/1000000)⟩, ⟨areaIndex (2,4,5),true,(356807/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(143459/250000)⟩, ⟨areaIndex (2,3,4),true,(22527/50000)⟩, ⟨areaIndex (1,5,8),true,(24177/62500)⟩,
   ⟨areaIndex (1,5,7),false,(11077/31250)⟩, ⟨areaIndex (1,4,8),true,(310811/1000000)⟩, ⟨areaIndex (1,4,7),false,(52501/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 37,[7],⟨areaIndex (2,4,5),false,(27473/50000)⟩⟩, .regular ⟨.polynomial 37,[6],⟨areaIndex (2,3,4),false,(643193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[71, 616, 630, 63, 42, 41, 599],⟨areaIndex (3,7,9),true,(103977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[592, 35, 630, 64, 636, 41, 600],⟨areaIndex (3,7,8),true,(112647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[19, 69, 24, 637, 631, 1, 7],⟨areaIndex (7,8,9),true,(509/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[63, 34, 619, 624, 596, 65],⟨areaIndex (0,4,7),false,(208193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[586, 24, 63, 16, 597, 595],⟨areaIndex (0,1,8),false,(534939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[587, 25, 64, 17, 648, 638, 20],⟨areaIndex (0,5,8),true,(109393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[588, 26, 65, 18, 20, 6, 620],⟨areaIndex (2,3,8),false,(93801/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[588, 602, 66, 17, 11, 585],⟨areaIndex (2,5,8),false,(107783/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[589, 603, 67, 18, 65, 613, 611],⟨areaIndex (3,4,8),true,(38031/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[550, 15, 618, 36, 550],⟨areaIndex (2,3,7),false,(425769/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(425769/1000000)⟩, ⟨areaIndex (3,4,8),true,(38031/250000)⟩, ⟨areaIndex (2,5,8),false,(107783/200000)⟩,
   ⟨areaIndex (2,3,8),false,(93801/250000)⟩, ⟨areaIndex (0,5,8),true,(109393/500000)⟩, ⟨areaIndex (0,1,8),false,(534939/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(208193/500000)⟩, ⟨areaIndex (7,8,9),true,(509/4000)⟩, ⟨areaIndex (3,7,8),true,(112647/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(103977/1000000)⟩, ⟨areaIndex (2,3,4),false,(643193/1000000)⟩, ⟨areaIndex (2,4,5),false,(27473/50000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[551, 16, 619, 37, 588, 49],⟨areaIndex (5,7,9),false,(55913/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 35, 620, 623, 11, 13],⟨areaIndex (3,4,7),false,(473147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 42, 44, 621, 658, 655, 64],⟨areaIndex (0,1,7),true,(131701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 44, 11, 4, 30, 9],⟨areaIndex (0,4,8),false,(481763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[2, 45, 12, 5, 57, 642, 641],⟨areaIndex (1,2,8),true,(142307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, false⟩,[3, 46, 13, 6, 599, 28],⟨areaIndex (1,4,8),false,(470801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[4, 47, 14, 7, 57, 72, 50],⟨areaIndex (1,8,9),true,(146027/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[5, 48, 15, 8, 5],⟨areaIndex (4,7,8),false,(26047/125000)⟩⟩,
   .regular ⟨.polynomial 38,[634, 16],⟨areaIndex (1,3,4),true,(712497/1000000)⟩⟩, .regular ⟨.polynomial 39,[635, 16],⟨areaIndex (1,4,9),true,(7271/10000)⟩⟩,
   .regular ⟨.polynomial 42,[52, 17],⟨areaIndex (2,5,9),true,(735059/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 54, 56],⟨areaIndex (0,1,3),true,(91361/200000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(91361/200000)⟩, ⟨areaIndex (2,5,9),true,(735059/1000000)⟩, ⟨areaIndex (1,4,9),true,(7271/10000)⟩,
   ⟨areaIndex (1,3,4),true,(712497/1000000)⟩, ⟨areaIndex (4,7,8),false,(26047/125000)⟩, ⟨areaIndex (1,8,9),true,(146027/500000)⟩,
   ⟨areaIndex (1,4,8),false,(470801/1000000)⟩, ⟨areaIndex (1,2,8),true,(142307/1000000)⟩, ⟨areaIndex (0,4,8),false,(481763/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(131701/1000000)⟩, ⟨areaIndex (3,4,7),false,(473147/1000000)⟩, ⟨areaIndex (5,7,9),false,(55913/100000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 44,[9, 652, 638],⟨areaIndex (0,1,8),true,(317701/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 652, 57],⟨areaIndex (0,1,9),true,(433779/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[659, 18, 52],⟨areaIndex (0,3,5),true,(441477/1000000)⟩⟩, .regular ⟨.polynomial 49,[19, 54, 620],⟨areaIndex (0,5,9),true,(226263/500000)⟩⟩,
   .regular ⟨.polynomial 51,[607, 9, 621],⟨areaIndex (1,5,8),false,(588081/1000000)⟩⟩, .regular ⟨.polynomial 96,[54, 636, 33],⟨areaIndex (2,3,5),true,(144279/200000)⟩⟩,
   .regular ⟨.polynomial 53,[19, 26, 59],⟨areaIndex (3,4,7),true,(194791/500000)⟩⟩, .regular ⟨.polynomial 73,[57, 27, 59],⟨areaIndex (3,5,7),true,(19453/50000)⟩⟩,
   .regular ⟨.polynomial 74,[61, 50, 27],⟨areaIndex (4,7,9),true,(22619/62500)⟩⟩, .regular ⟨.polynomial 75,[61, 626, 28],⟨areaIndex (5,7,9),true,(91743/250000)⟩⟩,
   .regular ⟨.polynomial 3,[660, 73, 658, 13, 614],⟨areaIndex (1,2,3),true,(112377/1000000)⟩⟩, .regular ⟨.polynomial 93,[52, 632, 668, 647, 26],⟨areaIndex (0,3,9),true,(136099/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(136099/1000000)⟩, ⟨areaIndex (1,2,3),true,(112377/1000000)⟩, ⟨areaIndex (5,7,9),true,(91743/250000)⟩,
   ⟨areaIndex (4,7,9),true,(22619/62500)⟩, ⟨areaIndex (3,5,7),true,(19453/50000)⟩, ⟨areaIndex (3,4,7),true,(194791/500000)⟩,
   ⟨areaIndex (2,3,5),true,(144279/200000)⟩, ⟨areaIndex (1,5,8),false,(588081/1000000)⟩, ⟨areaIndex (0,5,9),true,(226263/500000)⟩,
   ⟨areaIndex (0,3,5),true,(441477/1000000)⟩, ⟨areaIndex (0,1,9),true,(433779/1000000)⟩, ⟨areaIndex (0,1,8),true,(317701/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 56,[1, 637, 15, 648, 34],⟨areaIndex (1,3,9),true,(119269/1000000)⟩⟩, .regular ⟨.polynomial 57,[16, 33, 70, 26, 23],⟨areaIndex (1,3,8),true,(1913/8000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 639, 650, 641, 36],⟨areaIndex (3,5,9),true,(58877/500000)⟩⟩, .regular ⟨.polynomial 8,[44, 0, 16, 642, 578],⟨areaIndex (4,5,9),true,(121693/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[49, 28, 73, 647, 8],⟨areaIndex (1,2,7),false,(336243/1000000)⟩⟩, .regular ⟨.polynomial 90,[74, 63, 660, 9, 27],⟨areaIndex (1,5,7),true,(309/2000)⟩⟩,
   .regular ⟨.polynomial 76,[661, 38, 656, 11, 22],⟨areaIndex (1,3,7),true,(224149/1000000)⟩⟩, .regular ⟨.polynomial 94,[662, 38, 657, 10, 23],⟨areaIndex (1,7,9),true,(218313/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[23, 671, 645, 29, 7, 65, 624],⟨areaIndex (0,3,7),true,(3433/31250)⟩⟩, .regular ⟨.polynomial 86,[670, 72, 659, 61, 28, 672, 634],⟨areaIndex (2,7,8),true,(102341/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[665, 73, 660, 60, 56, 673, 635],⟨areaIndex (4,7,8),true,(31593/250000)⟩⟩, .regular ⟨.polynomial 13,[5, 74, 661, 19, 55, 674, 636],⟨areaIndex (5,7,8),true,(30153/200000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(30153/200000)⟩, ⟨areaIndex (4,7,8),true,(31593/250000)⟩, ⟨areaIndex (2,7,8),true,(102341/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(3433/31250)⟩, ⟨areaIndex (1,7,9),true,(218313/1000000)⟩, ⟨areaIndex (1,3,7),true,(224149/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(309/2000)⟩, ⟨areaIndex (1,2,7),false,(336243/1000000)⟩, ⟨areaIndex (4,5,9),true,(121693/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(58877/500000)⟩, ⟨areaIndex (1,3,8),true,(1913/8000)⟩, ⟨areaIndex (1,3,9),true,(119269/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 16,[681, 26, 645, 49, 12, 58, 630],⟨areaIndex (0,8,9),true,(143123/1000000)⟩⟩, .regular ⟨.polynomial 18,[642, 28, 646, 669, 10, 59, 629],⟨areaIndex (3,5,8),true,(32619/250000)⟩⟩,
   .regular ⟨.polynomial 77,[20, 664, 18, 33, 657, 12, 21],⟨areaIndex (2,3,7),true,(61511/250000)⟩⟩, .regular ⟨.polynomial 78,[658, 32, 17, 34, 28, 665, 22],⟨areaIndex (2,7,9),true,(251231/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[693, 0, 24, 677, 26, 659, 631],⟨areaIndex (0,2,7),true,(108711/1000000)⟩⟩, .regular ⟨.polynomial 97,[63, 50, 71, 10, 31, 49, 39],⟨areaIndex (1,8,9),true,(293447/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[59, 50, 661, 43, 664, 4, 45],⟨areaIndex (4,5,7),true,(17717/100000)⟩⟩, .regular ⟨.polynomial 63,[31, 0, 28, 674, 696, 24, 636],⟨areaIndex (0,4,7),true,(799/5000)⟩⟩,
   .regular ⟨.polynomial 81,[57, 649, 66, 28, 31, 16, 635],⟨areaIndex (0,4,8),true,(100173/500000)⟩⟩, .regular ⟨.polynomial 64,[6, 650, 53, 34, 11, 18, 44],⟨areaIndex (2,3,8),true,(26321/125000)⟩⟩,
   .regular ⟨.polynomial 91,[661, 53, 3, 655, 27, 651, 64],⟨areaIndex (4,8,9),true,(56237/500000)⟩⟩, .regular ⟨.polynomial 85,[6, 14, 8],⟨areaIndex (0,2,3),true,(464611/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(464611/1000000)⟩, ⟨areaIndex (4,8,9),true,(56237/500000)⟩, ⟨areaIndex (2,3,8),true,(26321/125000)⟩,
   ⟨areaIndex (0,4,8),true,(100173/500000)⟩, ⟨areaIndex (0,4,7),true,(799/5000)⟩, ⟨areaIndex (4,5,7),true,(17717/100000)⟩,
   ⟨areaIndex (1,8,9),true,(293447/1000000)⟩, ⟨areaIndex (0,2,7),true,(108711/1000000)⟩, ⟨areaIndex (2,7,9),true,(251231/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(61511/250000)⟩, ⟨areaIndex (3,5,8),true,(32619/250000)⟩, ⟨areaIndex (0,8,9),true,(143123/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 27,[7, 687, 8],⟨areaIndex (0,2,9),true,(226471/500000)⟩⟩, .regular ⟨.polynomial 87,[16, 55, 47],⟨areaIndex (0,3,4),false,(779677/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[5, 13, 3],⟨areaIndex (0,4,9),true,(455943/1000000)⟩⟩, .regular ⟨.polynomial 67,[55, 14, 656],⟨areaIndex (0,5,9),true,(454909/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[23, 21, 52],⟨areaIndex (1,2,3),false,(537863/1000000)⟩⟩, .regular ⟨.polynomial 30,[47, 679, 18],⟨areaIndex (1,4,7),false,(251429/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[685, 680, 19],⟨areaIndex (1,4,8),true,(78093/250000)⟩⟩, .regular ⟨.polynomial 31,[25, 681, 19],⟨areaIndex (1,5,8),true,(79653/200000)⟩⟩,
   .regular ⟨.polynomial 69,[10, 677, 57],⟨areaIndex (2,3,4),true,(113923/250000)⟩⟩, .regular ⟨.polynomial 88,[18, 676, 37],⟨areaIndex (2,3,5),true,(91013/125000)⟩⟩,
   .regular ⟨.polynomial 88,[609, 19, 677],⟨areaIndex (3,5,7),false,(141989/250000)⟩⟩, .regular ⟨.polynomial 32,[681, 678, 16],⟨areaIndex (2,4,5),true,(36317/100000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(36317/100000)⟩, ⟨areaIndex (3,5,7),false,(141989/250000)⟩, ⟨areaIndex (2,3,5),true,(91013/125000)⟩,
   ⟨areaIndex (2,3,4),true,(113923/250000)⟩, ⟨areaIndex (1,5,8),true,(79653/200000)⟩, ⟨areaIndex (1,4,8),true,(78093/250000)⟩,
   ⟨areaIndex (1,4,7),false,(251429/1000000)⟩, ⟨areaIndex (1,2,3),false,(537863/1000000)⟩, ⟨areaIndex (0,5,9),true,(454909/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(455943/1000000)⟩, ⟨areaIndex (0,3,4),false,(779677/1000000)⟩, ⟨areaIndex (0,2,9),true,(226471/500000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 34,[22, 68, 24],⟨areaIndex (3,5,7),true,(12309/31250)⟩⟩, .regular ⟨.polynomial 35,[26, 14, 68],⟨areaIndex (4,7,9),true,(22881/62500)⟩⟩,
   .support 84 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [700, 73] ⟨areaIndex (1,2,5),true,(129147/1000000)⟩, .support 98 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [20, 9] ⟨areaIndex (1,4,5),true,(1069/8000)⟩,
   .support 71 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [51, 58] ⟨areaIndex (0,1,4),true,(171489/1000000)⟩, .regular ⟨.polynomial 36,[7],⟨areaIndex (3,4,5),false,(33987/125000)⟩⟩,
   .regular ⟨.polynomial 37,[9],⟨areaIndex (2,4,5),false,(136077/250000)⟩⟩, .regular ⟨.polynomial 37,[7],⟨areaIndex (2,3,4),false,(63683/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[73, 694, 708, 65, 44, 43, 677],⟨areaIndex (3,7,9),true,(105059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[670, 37, 708, 66, 714, 43, 678],⟨areaIndex (3,7,8),true,(14191/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[20, 71, 25, 715, 709, 1, 8],⟨areaIndex (7,8,9),true,(128673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[65, 36, 697, 702, 674, 67],⟨areaIndex (0,4,7),false,(412137/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(412137/1000000)⟩, ⟨areaIndex (7,8,9),true,(128673/1000000)⟩, ⟨areaIndex (3,7,8),true,(14191/125000)⟩,
   ⟨areaIndex (3,7,9),true,(105059/1000000)⟩, ⟨areaIndex (2,3,4),false,(63683/100000)⟩, ⟨areaIndex (2,4,5),false,(136077/250000)⟩,
   ⟨areaIndex (3,4,5),false,(33987/125000)⟩, ⟨areaIndex (0,1,4),true,(171489/1000000)⟩, ⟨areaIndex (1,4,5),true,(1069/8000)⟩,
   ⟨areaIndex (1,2,5),true,(129147/1000000)⟩, ⟨areaIndex (4,7,9),true,(22881/62500)⟩, ⟨areaIndex (3,5,7),true,(12309/31250)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[664, 25, 30, 17, 675, 673],⟨areaIndex (0,1,8),false,(106359/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[665, 26, 31, 18, 726, 716, 21],⟨areaIndex (0,5,8),true,(55259/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[666, 27, 32, 19, 21, 6, 698],⟨areaIndex (2,3,8),false,(14641/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[666, 680, 33, 19, 12, 663],⟨areaIndex (2,5,8),false,(531829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[667, 681, 34, 20, 67, 691, 689],⟨areaIndex (3,4,8),true,(152203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[628, 16, 696, 38, 665, 50],⟨areaIndex (5,7,9),false,(110627/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 35, 697, 700, 10, 12],⟨areaIndex (3,4,7),false,(46567/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 43, 45, 698, 735, 732, 66],⟨areaIndex (0,1,7),true,(132293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[1, 45, 10, 3, 57, 718, 717],⟨areaIndex (1,2,8),true,(35901/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 46, 11, 4, 56, 71, 49],⟨areaIndex (1,8,9),true,(299827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[3, 47, 12, 5, 3],⟨areaIndex (4,7,8),false,(199939/1000000)⟩⟩, .regular ⟨.polynomial 38,[709, 13],⟨areaIndex (1,3,4),true,(356689/500000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(356689/500000)⟩, ⟨areaIndex (4,7,8),false,(199939/1000000)⟩, ⟨areaIndex (1,8,9),true,(299827/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(35901/250000)⟩, ⟨areaIndex (0,1,7),true,(132293/1000000)⟩, ⟨areaIndex (3,4,7),false,(46567/100000)⟩,
   ⟨areaIndex (5,7,9),false,(110627/200000)⟩, ⟨areaIndex (3,4,8),true,(152203/1000000)⟩, ⟨areaIndex (2,5,8),false,(531829/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(14641/40000)⟩, ⟨areaIndex (0,5,8),true,(55259/250000)⟩, ⟨areaIndex (0,1,8),false,(106359/200000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 39,[710, 13],⟨areaIndex (1,4,9),true,(728523/1000000)⟩⟩, .regular ⟨.polynomial 42,[51, 14],⟨areaIndex (2,5,9),true,(92233/125000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 726, 712],⟨areaIndex (0,1,8),true,(318293/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 726, 55],⟨areaIndex (0,1,9),true,(221803/500000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 51, 693],⟨areaIndex (0,5,9),true,(457159/1000000)⟩⟩, .regular ⟨.polynomial 51,[680, 7, 694],⟨areaIndex (1,5,8),false,(145077/250000)⟩⟩,
   .regular ⟨.polynomial 96,[51, 709, 29],⟨areaIndex (2,3,5),true,(183233/250000)⟩⟩, .regular ⟨.polynomial 53,[14, 21, 56],⟨areaIndex (3,4,7),true,(392103/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[54, 22, 56],⟨areaIndex (3,5,7),true,(394769/1000000)⟩⟩, .regular ⟨.polynomial 74,[58, 46, 22],⟨areaIndex (4,7,9),true,(367519/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[58, 699, 23],⟨areaIndex (5,7,9),true,(186219/500000)⟩⟩, .regular ⟨.polynomial 3,[733, 70, 731, 11, 687],⟨areaIndex (1,2,3),true,(4513/40000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(4513/40000)⟩, ⟨areaIndex (5,7,9),true,(186219/500000)⟩, ⟨areaIndex (4,7,9),true,(367519/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(394769/1000000)⟩, ⟨areaIndex (3,4,7),true,(392103/1000000)⟩, ⟨areaIndex (2,3,5),true,(183233/250000)⟩,
   ⟨areaIndex (1,5,8),false,(145077/250000)⟩, ⟨areaIndex (0,5,9),true,(457159/1000000)⟩, ⟨areaIndex (0,1,9),true,(221803/500000)⟩,
   ⟨areaIndex (0,1,8),true,(318293/1000000)⟩, ⟨areaIndex (2,5,9),true,(92233/125000)⟩, ⟨areaIndex (1,4,9),true,(728523/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 93,[48, 705, 741, 720, 21],⟨areaIndex (0,3,9),true,(70839/500000)⟩⟩, .regular ⟨.polynomial 56,[1, 710, 13, 721, 29],⟨areaIndex (1,3,9),true,(24131/200000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 711, 722, 713, 30],⟨areaIndex (3,5,9),true,(24123/200000)⟩⟩, .regular ⟨.polynomial 8,[39, 0, 13, 714, 650],⟨areaIndex (4,5,9),true,(7747/62500)⟩⟩,
   .regular ⟨.polynomial 99,[69, 722, 731, 61, 21],⟨areaIndex (1,2,7),true,(93903/1000000)⟩⟩, .regular ⟨.polynomial 90,[70, 58, 732, 8, 22],⟨areaIndex (1,5,7),true,(4103/25000)⟩⟩,
   .regular ⟨.polynomial 76,[733, 32, 728, 10, 19],⟨areaIndex (1,3,7),true,(23519/100000)⟩⟩, .regular ⟨.polynomial 94,[734, 32, 729, 9, 20],⟨areaIndex (1,7,9),true,(230799/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[49, 34, 730, 27, 21],⟨areaIndex (1,3,8),true,(62041/250000)⟩⟩, .regular ⟨.polynomial 61,[21, 744, 718, 25, 7, 61, 697],⟨areaIndex (0,3,7),true,(110909/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[5, 69, 732, 57, 25, 745, 707],⟨areaIndex (2,7,8),true,(26027/250000)⟩⟩, .regular ⟨.polynomial 12,[738, 70, 733, 56, 52, 746, 708],⟨areaIndex (4,7,8),true,(32011/250000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(32011/250000)⟩, ⟨areaIndex (2,7,8),true,(26027/250000)⟩, ⟨areaIndex (0,3,7),true,(110909/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(62041/250000)⟩, ⟨areaIndex (1,7,9),true,(230799/1000000)⟩, ⟨areaIndex (1,3,7),true,(23519/100000)⟩,
   ⟨areaIndex (1,5,7),true,(4103/25000)⟩, ⟨areaIndex (1,2,7),true,(93903/1000000)⟩, ⟨areaIndex (4,5,9),true,(7747/62500)⟩,
   ⟨areaIndex (3,5,9),true,(24123/200000)⟩, ⟨areaIndex (1,3,9),true,(24131/200000)⟩, ⟨areaIndex (0,3,9),true,(70839/500000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 13,[6, 71, 734, 19, 52, 747, 709],⟨areaIndex (5,7,8),true,(77829/500000)⟩⟩, .regular ⟨.polynomial 16,[754, 24, 718, 44, 12, 54, 703],⟨areaIndex (0,8,9),true,(1823/12500)⟩⟩,
   .regular ⟨.polynomial 18,[715, 26, 719, 46, 11, 55, 702],⟨areaIndex (3,5,8),true,(32971/250000)⟩⟩, .regular ⟨.polynomial 77,[20, 737, 18, 30, 730, 6, 21],⟨areaIndex (2,3,7),true,(6373/25000)⟩⟩,
   .regular ⟨.polynomial 78,[731, 30, 17, 31, 26, 738, 22],⟨areaIndex (2,7,9),true,(8077/31250)⟩⟩, .regular ⟨.polynomial 79,[766, 0, 24, 12, 25, 732, 704],⟨areaIndex (0,2,7),true,(13901/125000)⟩⟩,
   .regular ⟨.polynomial 97,[59, 45, 67, 11, 29, 44, 35],⟨areaIndex (1,8,9),true,(304889/1000000)⟩⟩, .regular ⟨.polynomial 95,[55, 45, 734, 38, 737, 4, 40],⟨areaIndex (4,5,7),true,(184823/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[51, 721, 61, 27, 29, 16, 707],⟨areaIndex (0,4,8),true,(203677/1000000)⟩⟩, .regular ⟨.polynomial 64,[5, 722, 47, 31, 10, 18, 39],⟨areaIndex (2,3,8),true,(54251/250000)⟩⟩,
   .regular ⟨.polynomial 91,[733, 47, 2, 727, 26, 723, 59],⟨areaIndex (4,8,9),true,(57769/500000)⟩⟩, .regular ⟨.polynomial 26,[39, 758, 15],⟨areaIndex (0,1,9),true,(114023/250000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(114023/250000)⟩, ⟨areaIndex (4,8,9),true,(57769/500000)⟩, ⟨areaIndex (2,3,8),true,(54251/250000)⟩,
   ⟨areaIndex (0,4,8),true,(203677/1000000)⟩, ⟨areaIndex (4,5,7),true,(184823/1000000)⟩, ⟨areaIndex (1,8,9),true,(304889/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(13901/125000)⟩, ⟨areaIndex (2,7,9),true,(8077/31250)⟩, ⟨areaIndex (2,3,7),true,(6373/25000)⟩,
   ⟨areaIndex (3,5,8),true,(32971/250000)⟩, ⟨areaIndex (0,8,9),true,(1823/12500)⟩, ⟨areaIndex (5,7,8),true,(77829/500000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 27,[6, 759, 7],⟨areaIndex (0,2,9),true,(28917/62500)⟩⟩, .regular ⟨.polynomial 87,[15, 49, 42],⟨areaIndex (0,3,4),false,(383449/500000)⟩⟩,
   .regular ⟨.polynomial 67,[48, 12, 727],⟨areaIndex (0,5,9),true,(114969/250000)⟩⟩, .regular ⟨.polynomial 101,[22, 754, 745],⟨areaIndex (1,2,4),true,(279903/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[21, 755, 32],⟨areaIndex (1,3,4),true,(720293/1000000)⟩⟩, .regular ⟨.polynomial 30,[756, 751, 17],⟨areaIndex (1,4,8),true,(78511/250000)⟩⟩,
   .regular ⟨.polynomial 83,[0, 11, 7],⟨areaIndex (1,4,9),true,(734471/1000000)⟩⟩, .regular ⟨.polynomial 31,[25, 753, 18],⟨areaIndex (1,5,8),true,(206389/500000)⟩⟩,
   .regular ⟨.polynomial 103,[719, 13, 733],⟨areaIndex (1,5,8),false,(287623/500000)⟩⟩, .regular ⟨.polynomial 103,[1, 14, 734],⟨areaIndex (1,5,9),true,(810667/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[12, 751, 53],⟨areaIndex (2,3,4),true,(462207/1000000)⟩⟩, .regular ⟨.polynomial 88,[19, 750, 38],⟨areaIndex (2,3,5),true,(742689/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(742689/1000000)⟩, ⟨areaIndex (2,3,4),true,(462207/1000000)⟩, ⟨areaIndex (1,5,9),true,(810667/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(287623/500000)⟩, ⟨areaIndex (1,5,8),true,(206389/500000)⟩, ⟨areaIndex (1,4,9),true,(734471/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(78511/250000)⟩, ⟨areaIndex (1,3,4),true,(720293/1000000)⟩, ⟨areaIndex (1,2,4),true,(279903/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(114969/250000)⟩, ⟨areaIndex (0,3,4),false,(383449/500000)⟩, ⟨areaIndex (0,2,9),true,(28917/62500)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 32,[754, 751, 16],⟨areaIndex (2,4,5),true,(370823/1000000)⟩⟩, .regular ⟨.polynomial 104,[752, 26, 24],⟨areaIndex (2,5,8),true,(176383/500000)⟩⟩,
   .regular ⟨.polynomial 33,[57, 64, 26],⟨areaIndex (3,4,7),true,(15751/40000)⟩⟩, .regular ⟨.polynomial 35,[27, 16, 64],⟨areaIndex (4,7,9),true,(74451/200000)⟩⟩,
   .regular ⟨.polynomial 36,[4],⟨areaIndex (3,4,5),false,(257311/1000000)⟩⟩, .regular ⟨.polynomial 37,[6],⟨areaIndex (2,4,5),false,(537793/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5],⟨areaIndex (2,3,4),false,(629177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[66, 765, 779, 59, 42, 41, 748],⟨areaIndex (3,7,9),true,(106349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[741, 36, 779, 60, 785, 35, 749],⟨areaIndex (3,7,8),true,(57399/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[19, 64, 24, 786, 780, 1, 5],⟨areaIndex (7,8,9),true,(130409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[733, 747, 27, 14, 17, 757, 755],⟨areaIndex (3,4,8),true,(38237/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[5, 27, 762, 765, 4, 6],⟨areaIndex (3,4,7),false,(114017/250000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(114017/250000)⟩, ⟨areaIndex (3,4,8),true,(38237/250000)⟩, ⟨areaIndex (7,8,9),true,(130409/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(57399/500000)⟩, ⟨areaIndex (3,7,9),true,(106349/1000000)⟩, ⟨areaIndex (2,3,4),false,(629177/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(537793/1000000)⟩, ⟨areaIndex (3,4,5),false,(257311/1000000)⟩, ⟨areaIndex (4,7,9),true,(74451/200000)⟩,
   ⟨areaIndex (3,4,7),true,(15751/40000)⟩, ⟨areaIndex (2,5,8),true,(176383/500000)⟩, ⟨areaIndex (2,4,5),true,(370823/1000000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[0, 36, 3, 1, 19, 41],⟨areaIndex (1,3,8),true,(13009/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 37, 4, 2, 47, 18, 41],⟨areaIndex (1,8,9),true,(156049/500000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(156049/500000)⟩, ⟨areaIndex (1,3,8),true,(13009/50000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(318293/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(114023/250000)⟩, ⟨areaIndex (0,2,9),true,(28917/62500)⟩, ⟨areaIndex (0,3,9),true,(70839/500000)⟩,
   ⟨areaIndex (0,5,9),true,(114969/250000)⟩, ⟨areaIndex (1,2,4),true,(279903/1000000)⟩, ⟨areaIndex (1,2,7),true,(93903/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(720293/1000000)⟩, ⟨areaIndex (1,3,7),true,(23519/100000)⟩, ⟨areaIndex (1,3,8),true,(13009/50000)⟩,
   ⟨areaIndex (1,3,9),true,(24131/200000)⟩, ⟨areaIndex (1,4,8),true,(78511/250000)⟩, ⟨areaIndex (1,4,9),true,(734471/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(287623/500000)⟩, ⟨areaIndex (1,5,9),true,(810667/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,8,9),true,(156049/500000)⟩, ⟨areaIndex (2,3,7),true,(6373/25000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(370823/1000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(176383/500000)⟩,
   ⟨areaIndex (2,5,9),true,(92233/125000)⟩, ⟨areaIndex (2,7,9),true,(8077/31250)⟩, ⟨areaIndex (3,4,7),true,(15751/40000)⟩,
   ⟨areaIndex (3,4,8),true,(38237/250000)⟩, ⟨areaIndex (3,7,8),true,(57399/500000)⟩, ⟨areaIndex (3,7,9),true,(106349/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(57769/500000)⟩, ⟨areaIndex (7,8,9),true,(130409/1000000)⟩]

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
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hsub : exported.all (state61.contains) = true := by decide +kernel
  intro e he
  exact hb62 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmppStage1
