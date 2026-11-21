module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpppppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppppppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((145339/1000000),(16899/25000)), ((21763/200000),(299233/1000000)), ((93/250),(881789/1000000)), ((417421/1000000),(907/1000)), ((21763/200000),(299233/1000000)), ((621701/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((346177/1000000),(776551/1000000)), ((80337/500000),(153753/250000)), ((277817/1000000),(384987/500000)), ((211861/500000),(86909/100000)), ((71519/125000),(1)), ((60157/500000),(119149/157000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(96910607907/157000000000)⟩, ⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,9),false,(25990845913/31400000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(173341759/200000000)⟩, ⟨areaIndex (1,5,9),false,(30576248687/31400000000)⟩,
   ⟨areaIndex (1,4,9),false,(178237/200000)⟩, ⟨areaIndex (1,3,8),false,(21999218369/31250000000)⟩, ⟨areaIndex (1,3,4),false,(178237/200000)⟩,
   ⟨areaIndex (0,3,4),false,(82505439717/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,3),false,(1164210613/1562500000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(21763/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21763/200000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(700767/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(970487337/5000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21763/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (96910607907/157000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (25990845913/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173341759/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (30576248687/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178237/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (21999218369/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178237/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82505439717/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (1164210613/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (21763/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21763/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (970487337/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21763/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,2,7,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 2 4 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 2 4 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 4 2 7 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 7 2 3 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 9 2 4 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 9 2 5 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 3 4 5 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 4 0 3 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 0 3 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 4 1 3 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 4 7 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 8 1 4 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 9 1 3 4 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 3 4 2 5 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 3 7 1 2 4 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 4 7 1 5 8 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 7 2 5 8 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 5 8 2 3 4 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 5 9 1 4 7 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 8 1 2 4 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 8 2 4 5 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 8 9 2 3 4 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,1,3,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,2,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,2,7,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,5,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,7,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,3,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,4,8,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,7,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (3,4,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (4,7,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (0,1,3) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,3,4) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,3,5) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,5,9) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (1,3,4) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,3,4) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (2,4,9) 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (2,8,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (3,4,7) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 2 7 0 1 3 4

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 4 8 0 2 3 5

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 5 9 2 4 7 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (2,4,7,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (4,7,9) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (2,5,9) 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (2,5,8,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (1,4,9) 7

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .fan (2,3,4) 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 1 7 2 3 5 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (1,4,7,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (2,3,4,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨7,1,2,4,9⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 43, 15],⟨areaIndex (1,8,9),false,(141037/200000)⟩⟩, .regular ⟨.polynomial 1,[3, 35, 29],⟨areaIndex (4,7,9),false,(320867/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 33, 30],⟨areaIndex (5,7,9),false,(144863/200000)⟩⟩, .regular ⟨.polynomial 3,[70, 35, 66, 53, 13],⟨areaIndex (1,2,4),true,(11901/100000)⟩⟩,
   .regular ⟨.polynomial 4,[71, 34, 66, 54, 14],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 5,[38, 33, 37, 34, 5],⟨areaIndex (2,4,7),true,(118573/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 22, 48, 0, 8],⟨areaIndex (1,4,7),true,(139529/1000000)⟩⟩, .regular ⟨.polynomial 7,[0, 22, 49, 24, 5],⟨areaIndex (1,4,8),true,(60397/500000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 23, 40, 25, 6],⟨areaIndex (2,4,8),true,(117757/1000000)⟩⟩, .regular ⟨.polynomial 9,[74, 39, 64, 4, 14],⟨areaIndex (0,2,5),true,(96497/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 56, 29, 63, 1, 58, 18],⟨areaIndex (2,5,8),true,(135473/1000000)⟩⟩, .regular ⟨.polynomial 11,[28, 64, 40, 60, 2, 58, 18],⟨areaIndex (2,4,7),true,(60209/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(60209/500000)⟩, ⟨areaIndex (2,5,8),true,(135473/1000000)⟩, ⟨areaIndex (0,2,5),true,(96497/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(117757/1000000)⟩, ⟨areaIndex (1,4,8),true,(60397/500000)⟩, ⟨areaIndex (1,4,7),true,(139529/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(118573/1000000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (1,2,4),true,(11901/100000)⟩,
   ⟨areaIndex (5,7,9),false,(144863/200000)⟩, ⟨areaIndex (4,7,9),false,(320867/500000)⟩, ⟨areaIndex (1,8,9),false,(141037/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[0, 57, 28, 65, 44, 59, 20],⟨areaIndex (2,7,9),true,(14263/125000)⟩⟩, .regular ⟨.polynomial 13,[42, 55, 25, 9, 0, 5, 13],⟨areaIndex (1,4,7),true,(144821/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[38, 66, 46, 61, 50, 0, 18],⟨areaIndex (1,7,9),true,(49993/500000)⟩⟩, .regular ⟨.polynomial 15,[32, 65, 44, 57, 6, 0, 14],⟨areaIndex (2,4,7),true,(60243/500000)⟩⟩,
   .regular ⟨.polynomial 16,[30, 66, 45, 57, 5, 1, 15],⟨areaIndex (2,5,7),true,(61499/500000)⟩⟩, .regular ⟨.polynomial 17,[36, 53, 30, 55, 35, 54, 20],⟨areaIndex (4,8,9),true,(10269/100000)⟩⟩,
   .regular ⟨.polynomial 18,[40, 81, 72, 56, 77, 2, 20],⟨areaIndex (0,3,7),true,(113319/1000000)⟩⟩, .regular ⟨.polynomial 19,[79, 51, 40, 82, 78, 10, 23],⟨areaIndex (0,8,9),true,(10793/100000)⟩⟩,
   .regular ⟨.polynomial 20,[67, 52, 42, 16, 65, 4, 24],⟨areaIndex (1,7,9),true,(50083/500000)⟩⟩, .regular ⟨.polynomial 21,[38, 51, 33, 56, 3, 4, 19],⟨areaIndex (2,5,8),true,(5441/40000)⟩⟩,
   .regular ⟨.polynomial 22,[38, 73, 1, 13, 64, 51, 22],⟨areaIndex (1,4,7),true,(33141/200000)⟩⟩, .regular ⟨.polynomial 23,[48, 73, 0, 59, 70, 55, 31],⟨areaIndex (2,7,9),true,(11883/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(11883/100000)⟩, ⟨areaIndex (1,4,7),true,(33141/200000)⟩, ⟨areaIndex (2,5,8),true,(5441/40000)⟩,
   ⟨areaIndex (1,7,9),true,(50083/500000)⟩, ⟨areaIndex (0,8,9),true,(10793/100000)⟩, ⟨areaIndex (0,3,7),true,(113319/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(10269/100000)⟩, ⟨areaIndex (2,5,7),true,(61499/500000)⟩, ⟨areaIndex (2,4,7),true,(60243/500000)⟩,
   ⟨areaIndex (1,7,9),true,(49993/500000)⟩, ⟨areaIndex (1,4,7),true,(144821/1000000)⟩, ⟨areaIndex (2,7,9),true,(14263/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[2, 48, 37, 62, 51, 50, 25],⟨areaIndex (3,4,8),true,(1133/10000)⟩⟩, .regular ⟨.polynomial 25,[21, 47, 57, 72, 75, 50, 31],⟨areaIndex (2,3,7),true,(113957/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[39, 3, 65, 46, 67, 43, 24],⟨areaIndex (1,5,8),true,(8251/50000)⟩⟩, .regular ⟨.polynomial 27,[40, 11, 54, 47, 57, 44, 25],⟨areaIndex (2,5,8),true,(158467/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[66, 41, 52, 0, 64, 47, 30],⟨areaIndex (3,5,8),true,(106227/1000000)⟩⟩, .regular ⟨.polynomial 29,[6, 42, 46, 70, 69, 47, 26],⟨areaIndex (1,4,8),true,(30581/250000)⟩⟩,
   .regular ⟨.polynomial 30,[26, 42, 72, 59, 80, 47, 32],⟨areaIndex (1,7,8),true,(50897/500000)⟩⟩, .regular ⟨.polynomial 31,[66, 43, 49, 60, 61, 48, 33],⟨areaIndex (5,7,8),true,(100649/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[70, 45, 58, 59, 67, 53, 35],⟨areaIndex (4,8,9),true,(52107/500000)⟩⟩, .regular ⟨.polynomial 33,[97, 14, 80],⟨areaIndex (0,1,3),true,(299319/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[95, 15, 8],⟨areaIndex (0,2,3),true,(80069/250000)⟩⟩, .regular ⟨.polynomial 35,[96, 89, 11],⟨areaIndex (0,2,9),true,(30483/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(30483/100000)⟩, ⟨areaIndex (0,2,3),true,(80069/250000)⟩, ⟨areaIndex (0,1,3),true,(299319/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(52107/500000)⟩, ⟨areaIndex (5,7,8),true,(100649/1000000)⟩, ⟨areaIndex (1,7,8),true,(50897/500000)⟩,
   ⟨areaIndex (1,4,8),true,(30581/250000)⟩, ⟨areaIndex (3,5,8),true,(106227/1000000)⟩, ⟨areaIndex (2,5,8),true,(158467/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(8251/50000)⟩, ⟨areaIndex (2,3,7),true,(113957/1000000)⟩, ⟨areaIndex (3,4,8),true,(1133/10000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[92, 16, 49],⟨areaIndex (0,5,9),true,(29393/100000)⟩⟩, .regular ⟨.polynomial 37,[6, 16, 49],⟨areaIndex (1,8,9),true,(3687/12500)⟩⟩,
   .regular ⟨.polynomial 38,[12, 67, 61],⟨areaIndex (2,3,8),true,(299957/1000000)⟩⟩, .regular ⟨.polynomial 39,[30, 41, 6],⟨areaIndex (2,8,9),false,(605763/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[69, 16, 52],⟨areaIndex (2,8,9),true,(30483/100000)⟩⟩, .regular ⟨.polynomial 41,[16, 64, 58],⟨areaIndex (3,4,7),true,(2993/10000)⟩⟩,
   .regular ⟨.polynomial 42,[59, 9, 54],⟨areaIndex (4,7,9),true,(145107/500000)⟩⟩, .regular ⟨.polynomial 43,[69],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[55, 91, 25, 108, 8, 94, 80],⟨areaIndex (2,7,9),true,(119439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[55, 0, 99, 106, 105, 6, 66],⟨areaIndex (3,7,8),true,(120733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[55, 21, 103, 106, 100, 68, 3],⟨areaIndex (7,8,9),true,(115229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[55, 5, 24, 94, 97, 83, 79],⟨areaIndex (2,7,9),true,(155717/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(155717/1000000)⟩, ⟨areaIndex (7,8,9),true,(115229/1000000)⟩, ⟨areaIndex (3,7,8),true,(120733/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(119439/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,7,9),true,(145107/500000)⟩,
   ⟨areaIndex (3,4,7),true,(2993/10000)⟩, ⟨areaIndex (2,8,9),true,(30483/100000)⟩, ⟨areaIndex (2,8,9),false,(605763/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(299957/1000000)⟩, ⟨areaIndex (1,8,9),true,(3687/12500)⟩, ⟨areaIndex (0,5,9),true,(29393/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[53, 61, 10, 21, 97, 74, 72],⟨areaIndex (3,4,8),true,(30209/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[53, 0, 40, 10, 53],⟨areaIndex (2,3,8),false,(597907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[6, 21, 22, 11, 117, 16, 115],⟨areaIndex (0,1,8),true,(129047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 5, 80, 25, 118, 17, 0],⟨areaIndex (0,1,7),true,(131961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[2, 6, 81, 26, 48, 101, 22],⟨areaIndex (1,4,7),true,(210129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[3, 7, 82, 27, 91, 44],⟨areaIndex (2,4,7),true,(13039/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[56, 11, 6, 0, 56],⟨areaIndex (4,7,9),false,(541627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[57, 12, 7, 1, 56, 73],⟨areaIndex (5,7,9),false,(578169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[58, 23, 15, 47, 46, 114, 19],⟨areaIndex (0,5,8),true,(4881/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[59, 24, 16, 48, 52, 101, 98],⟨areaIndex (1,5,8),true,(23803/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[59, 71, 17, 30, 96, 84, 82],⟨areaIndex (3,4,8),true,(154399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[19, 12, 11, 88, 49, 2, 22],⟨areaIndex (0,5,7),true,(13337/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(13337/100000)⟩, ⟨areaIndex (3,4,8),true,(154399/1000000)⟩, ⟨areaIndex (1,5,8),true,(23803/125000)⟩,
   ⟨areaIndex (0,5,8),true,(4881/40000)⟩, ⟨areaIndex (5,7,9),false,(578169/1000000)⟩, ⟨areaIndex (4,7,9),false,(541627/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(13039/100000)⟩, ⟨areaIndex (1,4,7),true,(210129/1000000)⟩, ⟨areaIndex (0,1,7),true,(131961/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(129047/1000000)⟩, ⟨areaIndex (2,3,8),false,(597907/1000000)⟩, ⟨areaIndex (3,4,8),true,(30209/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[20, 13, 12, 89, 55, 2, 101],⟨areaIndex (1,5,7),true,(217657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[21, 14, 13, 90, 52, 93],⟨areaIndex (2,4,7),true,(136817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[22, 15, 14, 91, 34, 92],⟨areaIndex (2,5,7),true,(73641/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[8, 16, 30, 80, 121, 3, 26],⟨areaIndex (0,5,8),true,(33817/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[9, 17, 31, 81, 11, 106],⟨areaIndex (1,4,8),true,(159593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,5, true⟩,[10, 18, 32, 82, 109, 4, 106],⟨areaIndex (1,5,8),true,(57559/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[11, 19, 33, 83, 4, 98],⟨areaIndex (2,4,8),true,(9093/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[12, 20, 34, 84, 102, 4, 97],⟨areaIndex (2,5,8),true,(43339/200000)⟩⟩,
   .regular ⟨.polynomial 44,[37, 85],⟨areaIndex (1,3,4),true,(175411/250000)⟩⟩, .regular ⟨.polynomial 45,[38, 86],⟨areaIndex (1,4,9),true,(175411/250000)⟩⟩,
   .regular ⟨.polynomial 46,[39, 38],⟨areaIndex (1,5,9),true,(709293/1000000)⟩⟩, .regular ⟨.polynomial 47,[100, 39],⟨areaIndex (2,5,9),true,(700499/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(700499/1000000)⟩, ⟨areaIndex (1,5,9),true,(709293/1000000)⟩, ⟨areaIndex (1,4,9),true,(175411/250000)⟩,
   ⟨areaIndex (1,3,4),true,(175411/250000)⟩, ⟨areaIndex (2,5,8),true,(43339/200000)⟩, ⟨areaIndex (2,4,8),true,(9093/62500)⟩,
   ⟨areaIndex (1,5,8),true,(57559/250000)⟩, ⟨areaIndex (1,4,8),true,(159593/1000000)⟩, ⟨areaIndex (0,5,8),true,(33817/250000)⟩,
   ⟨areaIndex (2,5,7),true,(73641/500000)⟩, ⟨areaIndex (2,4,7),true,(136817/1000000)⟩, ⟨areaIndex (1,5,7),true,(217657/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[20, 53, 119],⟨areaIndex (0,1,3),true,(8457/25000)⟩⟩, .regular ⟨.polynomial 49,[133, 130, 14],⟨areaIndex (0,3,4),true,(340399/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[134, 10, 45],⟨areaIndex (0,3,5),true,(66899/200000)⟩⟩, .regular ⟨.polynomial 51,[11, 55, 88],⟨areaIndex (0,5,9),true,(168099/500000)⟩⟩,
   .regular ⟨.polynomial 52,[84, 123, 23],⟨areaIndex (3,4,7),false,(73507/125000)⟩⟩, .regular ⟨.polynomial 53,[85, 12, 18],⟨areaIndex (1,3,8),false,(577193/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[80, 16, 30],⟨areaIndex (4,7,9),false,(669/1250)⟩⟩, .regular ⟨.polynomial 54,[81, 12, 46],⟨areaIndex (2,8,9),false,(36127/62500)⟩⟩,
   .regular ⟨.polynomial 55,[109, 32, 33],⟨areaIndex (2,8,9),true,(181973/500000)⟩⟩, .regular ⟨.polynomial 56,[22, 35, 98],⟨areaIndex (3,4,7),true,(92033/250000)⟩⟩,
   .regular ⟨.polynomial 4,[149, 10, 72, 132, 92],⟨areaIndex (1,2,5),true,(53401/500000)⟩⟩, .regular ⟨.polynomial 5,[16, 35, 115, 112, 3],⟨areaIndex (2,4,7),true,(150851/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(150851/1000000)⟩, ⟨areaIndex (1,2,5),true,(53401/500000)⟩, ⟨areaIndex (3,4,7),true,(92033/250000)⟩,
   ⟨areaIndex (2,8,9),true,(181973/500000)⟩, ⟨areaIndex (2,8,9),false,(36127/62500)⟩, ⟨areaIndex (4,7,9),false,(669/1250)⟩,
   ⟨areaIndex (1,3,8),false,(577193/1000000)⟩, ⟨areaIndex (3,4,7),false,(73507/125000)⟩, ⟨areaIndex (0,5,9),true,(168099/500000)⟩,
   ⟨areaIndex (0,3,5),true,(66899/200000)⟩, ⟨areaIndex (0,3,4),true,(340399/1000000)⟩, ⟨areaIndex (0,1,3),true,(8457/25000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 57,[15, 101, 31, 25, 7],⟨areaIndex (1,4,8),true,(83067/500000)⟩⟩, .regular ⟨.polynomial 8,[1, 52, 117, 102, 6],⟨areaIndex (2,4,8),true,(149967/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[151, 14, 10, 3, 91],⟨areaIndex (0,2,5),true,(4151/40000)⟩⟩, .regular ⟨.polynomial 11,[104, 140, 116, 18, 1, 134, 9],⟨areaIndex (2,4,7),true,(761/5000)⟩⟩,
   .regular ⟨.polynomial 19,[148, 120, 109, 151, 147, 2, 92],⟨areaIndex (0,8,9),true,(55693/500000)⟩⟩, .regular ⟨.polynomial 58,[16, 1, 15, 141, 155, 63, 97],⟨areaIndex (0,2,7),true,(107209/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[86, 112, 122, 137, 140, 8, 96],⟨areaIndex (2,3,7),true,(61629/500000)⟩⟩, .regular ⟨.polynomial 59,[56, 110, 16, 5, 4, 32, 47],⟨areaIndex (0,4,8),true,(26453/250000)⟩⟩,
   .regular ⟨.polynomial 60,[4, 105, 109, 20, 121, 110, 36],⟨areaIndex (2,4,8),true,(76059/500000)⟩⟩, .regular ⟨.polynomial 30,[89, 46, 23, 122, 143, 110, 95],⟨areaIndex (1,7,8),true,(105849/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[129, 47, 112, 123, 22, 111, 96],⟨areaIndex (5,7,8),true,(104301/1000000)⟩⟩, .regular ⟨.polynomial 32,[133, 108, 121, 14, 130, 116, 51],⟨areaIndex (4,8,9),true,(59817/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(59817/500000)⟩, ⟨areaIndex (5,7,8),true,(104301/1000000)⟩, ⟨areaIndex (1,7,8),true,(105849/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(76059/500000)⟩, ⟨areaIndex (0,4,8),true,(26453/250000)⟩, ⟨areaIndex (2,3,7),true,(61629/500000)⟩,
   ⟨areaIndex (0,2,7),true,(107209/1000000)⟩, ⟨areaIndex (0,8,9),true,(55693/500000)⟩, ⟨areaIndex (2,4,7),true,(761/5000)⟩,
   ⟨areaIndex (0,2,5),true,(4151/40000)⟩, ⟨areaIndex (2,4,8),true,(149967/1000000)⟩, ⟨areaIndex (1,4,8),true,(83067/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 36,[32, 7, 109],⟨areaIndex (0,5,9),true,(169827/500000)⟩⟩, .regular ⟨.polynomial 38,[6, 126, 51],⟨areaIndex (2,3,8),true,(336991/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[10, 100, 50],⟨areaIndex (4,7,9),false,(519817/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 101, 3],⟨areaIndex (2,8,9),false,(277991/500000)⟩⟩,
   .regular ⟨.polynomial 42,[117, 4, 53],⟨areaIndex (4,7,9),true,(327863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[111, 53, 155, 11, 161, 3, 122],⟨areaIndex (3,7,8),true,(1964/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[111, 43, 10, 162, 156, 124, 1],⟨areaIndex (7,8,9),true,(119473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[105, 2, 55, 15, 105],⟨areaIndex (2,4,7),false,(172077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[106, 8, 23, 11, 17, 162, 7],⟨areaIndex (0,5,8),true,(69943/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[5, 2, 57, 134, 18, 0, 8],⟨areaIndex (0,5,7),true,(2396/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[6, 3, 58, 135, 102, 21, 36],⟨areaIndex (1,4,7),true,(114833/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[7, 4, 59, 136, 24, 41, 36],⟨areaIndex (1,5,7),true,(30269/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(30269/125000)⟩, ⟨areaIndex (1,4,7),true,(114833/500000)⟩, ⟨areaIndex (0,5,7),true,(2396/15625)⟩,
   ⟨areaIndex (0,5,8),true,(69943/500000)⟩, ⟨areaIndex (2,4,7),false,(172077/500000)⟩, ⟨areaIndex (7,8,9),true,(119473/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(1964/15625)⟩, ⟨areaIndex (4,7,9),true,(327863/1000000)⟩, ⟨areaIndex (2,8,9),false,(277991/500000)⟩,
   ⟨areaIndex (4,7,9),false,(519817/1000000)⟩, ⟨areaIndex (2,3,8),true,(336991/1000000)⟩, ⟨areaIndex (0,5,9),true,(169827/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[8, 5, 60, 137, 15, 140],⟨areaIndex (2,4,7),true,(158691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[9, 6, 61, 138, 41, 37],⟨areaIndex (2,5,7),true,(22233/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[11, 7, 14, 127, 168, 4, 13],⟨areaIndex (0,5,8),true,(18877/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,5, true⟩,[12, 8, 15, 128, 155, 3, 40],⟨areaIndex (1,5,8),true,(246933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[13, 9, 16, 129, 3, 144],⟨areaIndex (2,4,8),true,(32137/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[14, 10, 17, 130, 148, 3, 41],⟨areaIndex (2,5,8),true,(57641/250000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 131],⟨areaIndex (1,4,9),true,(705699/1000000)⟩⟩, .regular ⟨.polynomial 46,[21, 20],⟨areaIndex (1,5,9),true,(717/1000)⟩⟩,
   .regular ⟨.polynomial 47,[145, 21],⟨areaIndex (2,5,9),true,(704151/1000000)⟩⟩, .regular ⟨.polynomial 51,[6, 28, 130],⟨areaIndex (0,5,9),true,(177701/500000)⟩⟩,
   .regular ⟨.polynomial 1,[120, 9, 70],⟨areaIndex (4,7,9),false,(256663/500000)⟩⟩, .regular ⟨.polynomial 54,[121, 6, 23],⟨areaIndex (2,8,9),false,(109483/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(109483/200000)⟩, ⟨areaIndex (4,7,9),false,(256663/500000)⟩, ⟨areaIndex (0,5,9),true,(177701/500000)⟩,
   ⟨areaIndex (2,5,9),true,(704151/1000000)⟩, ⟨areaIndex (1,5,9),true,(717/1000)⟩, ⟨areaIndex (1,4,9),true,(705699/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(57641/250000)⟩, ⟨areaIndex (2,4,8),true,(32137/200000)⟩, ⟨areaIndex (1,5,8),true,(246933/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(18877/125000)⟩, ⟨areaIndex (2,5,7),true,(22233/125000)⟩, ⟨areaIndex (2,4,7),true,(158691/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 55,[149, 72, 17],⟨areaIndex (2,8,9),true,(36819/100000)⟩⟩, .regular ⟨.polynomial 56,[62, 19, 138],⟨areaIndex (3,4,7),true,(74619/200000)⟩⟩,
   .regular ⟨.polynomial 62,[139, 26, 19],⟨areaIndex (4,7,9),true,(332107/1000000)⟩⟩, .regular ⟨.polynomial 4,[190, 6, 36, 173, 133],⟨areaIndex (1,2,5),true,(54133/500000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 76, 156, 153, 4],⟨areaIndex (2,4,7),true,(163611/1000000)⟩⟩, .regular ⟨.polynomial 7,[18, 29, 10, 142, 6],⟨areaIndex (1,4,8),true,(181377/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 30, 158, 143, 7],⟨areaIndex (2,4,8),true,(163863/1000000)⟩⟩, .regular ⟨.polynomial 9,[192, 10, 9, 3, 132],⟨areaIndex (0,2,5),true,(26691/250000)⟩⟩,
   .regular ⟨.polynomial 63,[37, 145, 157, 6, 24],⟨areaIndex (3,7,8),true,(8383/62500)⟩⟩, .regular ⟨.polynomial 64,[158, 6, 81, 146, 25],⟨areaIndex (7,8,9),true,(131823/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[190, 162, 151, 193, 189, 3, 134],⟨areaIndex (0,8,9),true,(112877/1000000)⟩⟩, .regular ⟨.polynomial 25,[127, 153, 163, 178, 181, 9, 137],⟨areaIndex (2,3,7),true,(1934/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(1934/15625)⟩, ⟨areaIndex (0,8,9),true,(112877/1000000)⟩, ⟨areaIndex (7,8,9),true,(131823/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(8383/62500)⟩, ⟨areaIndex (0,2,5),true,(26691/250000)⟩, ⟨areaIndex (2,4,8),true,(163863/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(181377/1000000)⟩, ⟨areaIndex (2,4,7),true,(163611/1000000)⟩, ⟨areaIndex (1,2,5),true,(54133/500000)⟩,
   ⟨areaIndex (4,7,9),true,(332107/1000000)⟩, ⟨areaIndex (3,4,7),true,(74619/200000)⟩, ⟨areaIndex (2,8,9),true,(36819/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 30,[128, 2, 17, 161, 182, 149, 134],⟨areaIndex (1,7,8),true,(108691/1000000)⟩⟩, .regular ⟨.polynomial 31,[168, 3, 151, 162, 16, 150, 135],⟨areaIndex (5,7,8),true,(106893/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[172, 147, 160, 13, 169, 155, 90],⟨areaIndex (4,8,9),true,(120069/1000000)⟩⟩, .regular ⟨.polynomial 36,[24, 4, 148],⟨areaIndex (0,5,9),true,(356893/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 138, 88],⟨areaIndex (4,7,9),false,(254203/500000)⟩⟩, .regular ⟨.polynomial 39,[10, 139, 2],⟨areaIndex (2,8,9),false,(271901/500000)⟩⟩,
   .regular ⟨.polynomial 40,[167, 90, 8],⟨areaIndex (2,8,9),true,(19027/50000)⟩⟩, .regular ⟨.polynomial 41,[80, 10, 156],⟨areaIndex (3,4,7),true,(381527/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[157, 5, 10],⟨areaIndex (4,7,9),true,(86223/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[143, 0, 93, 16, 143],⟨areaIndex (2,4,7),false,(2617/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[4, 12, 94, 171, 14, 31, 6],⟨areaIndex (0,5,7),true,(40553/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[5, 13, 95, 172, 139, 17, 28],⟨areaIndex (1,4,7),true,(237203/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(237203/1000000)⟩, ⟨areaIndex (0,5,7),true,(40553/250000)⟩, ⟨areaIndex (2,4,7),false,(2617/8000)⟩,
   ⟨areaIndex (4,7,9),true,(86223/250000)⟩, ⟨areaIndex (3,4,7),true,(381527/1000000)⟩, ⟨areaIndex (2,8,9),true,(19027/50000)⟩,
   ⟨areaIndex (2,8,9),false,(271901/500000)⟩, ⟨areaIndex (4,7,9),false,(254203/500000)⟩, ⟨areaIndex (0,5,9),true,(356893/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(120069/1000000)⟩, ⟨areaIndex (5,7,8),true,(106893/1000000)⟩, ⟨areaIndex (1,7,8),true,(108691/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[6, 14, 96, 173, 20, 32, 28],⟨areaIndex (1,5,7),true,(252077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[7, 15, 97, 174, 18, 177],⟨areaIndex (2,4,7),true,(20701/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[8, 16, 98, 175, 32, 29],⟨areaIndex (2,5,7),true,(46611/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[10, 17, 12, 164, 205, 4, 11],⟨areaIndex (0,5,8),true,(78809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,5, true⟩,[11, 18, 13, 165, 192, 3, 32],⟨areaIndex (1,5,8),true,(2539/10000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[12, 19, 14, 166, 3, 181],⟨areaIndex (2,4,8),true,(8303/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[13, 20, 15, 167, 185, 3, 33],⟨areaIndex (2,5,8),true,(4721/20000)⟩⟩, .regular ⟨.polynomial 45,[18, 168],⟨areaIndex (1,4,9),true,(708541/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 18],⟨areaIndex (1,5,9),true,(361217/500000)⟩⟩, .regular ⟨.polynomial 51,[5, 22, 166],⟨areaIndex (0,5,9),true,(72699/200000)⟩⟩,
   .regular ⟨.polynomial 1,[156, 8, 106],⟨areaIndex (4,7,9),false,(506409/1000000)⟩⟩, .regular ⟨.polynomial 54,[157, 5, 20],⟨areaIndex (2,8,9),false,(108321/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(108321/200000)⟩, ⟨areaIndex (4,7,9),false,(506409/1000000)⟩, ⟨areaIndex (0,5,9),true,(72699/200000)⟩,
   ⟨areaIndex (1,5,9),true,(361217/500000)⟩, ⟨areaIndex (1,4,9),true,(708541/1000000)⟩, ⟨areaIndex (2,5,8),true,(4721/20000)⟩,
   ⟨areaIndex (2,4,8),true,(8303/50000)⟩, ⟨areaIndex (1,5,8),true,(2539/10000)⟩, ⟨areaIndex (0,5,8),true,(78809/500000)⟩,
   ⟨areaIndex (2,5,7),true,(46611/250000)⟩, ⟨areaIndex (2,4,7),true,(20701/125000)⟩, ⟨areaIndex (1,5,7),true,(252077/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 65,[5, 17, 169],⟨areaIndex (2,5,9),true,(70959/100000)⟩⟩, .regular ⟨.polynomial 4,[224, 0, 29, 207, 167],⟨areaIndex (1,2,5),true,(27349/250000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 110, 190, 187, 2],⟨areaIndex (2,4,7),true,(166911/1000000)⟩⟩, .regular ⟨.polynomial 7,[15, 24, 7, 176, 4],⟨areaIndex (1,4,8),true,(186361/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 25, 192, 177, 5],⟨areaIndex (2,4,8),true,(10439/62500)⟩⟩, .regular ⟨.polynomial 9,[226, 4, 7, 3, 166],⟨areaIndex (0,2,5),true,(21721/200000)⟩⟩,
   .regular ⟨.polynomial 63,[30, 179, 191, 22, 20],⟨areaIndex (3,7,8),true,(28731/200000)⟩⟩, .regular ⟨.polynomial 64,[192, 22, 115, 180, 21],⟨areaIndex (7,8,9),true,(1779/12500)⟩⟩,
   .regular ⟨.polynomial 19,[224, 196, 185, 227, 223, 3, 168],⟨areaIndex (0,8,9),true,(113217/1000000)⟩⟩, .regular ⟨.polynomial 30,[161, 1, 13, 194, 215, 182, 167],⟨areaIndex (1,7,8),true,(110519/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[201, 2, 184, 195, 9, 183, 168],⟨areaIndex (5,7,8),true,(27221/250000)⟩⟩, .regular ⟨.polynomial 32,[205, 180, 193, 28, 202, 188, 123],⟨areaIndex (4,8,9),true,(15167/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(15167/125000)⟩, ⟨areaIndex (5,7,8),true,(27221/250000)⟩, ⟨areaIndex (1,7,8),true,(110519/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(113217/1000000)⟩, ⟨areaIndex (7,8,9),true,(1779/12500)⟩, ⟨areaIndex (3,7,8),true,(28731/200000)⟩,
   ⟨areaIndex (0,2,5),true,(21721/200000)⟩, ⟨areaIndex (2,4,8),true,(10439/62500)⟩, ⟨areaIndex (1,4,8),true,(186361/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(166911/1000000)⟩, ⟨areaIndex (1,2,5),true,(27349/250000)⟩, ⟨areaIndex (2,5,9),true,(70959/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[20, 3, 181],⟨areaIndex (0,5,9),true,(72767/200000)⟩⟩, .regular ⟨.polynomial 61,[10, 171, 121],⟨areaIndex (4,7,9),false,(252553/500000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 172, 2],⟨areaIndex (2,8,9),false,(269687/500000)⟩⟩, .regular ⟨.polynomial 40,[200, 123, 7],⟨areaIndex (2,8,9),true,(391037/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[113, 9, 189],⟨areaIndex (3,4,7),true,(195527/500000)⟩⟩, .regular ⟨.polynomial 42,[190, 5, 9],⟨areaIndex (4,7,9),true,(22291/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[182, 1, 30, 221, 182],⟨areaIndex (1,4,7),false,(407131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[177, 1, 127, 16, 177],⟨areaIndex (2,4,7),false,(315361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[178, 2, 128, 17, 177, 194],⟨areaIndex (5,7,9),false,(134501/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,4, false⟩,[179, 9, 5, 16, 179],⟨areaIndex (2,4,8),false,(315361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,5, false⟩,[179, 191, 6, 27, 179],⟨areaIndex (2,5,8),false,(213139/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[8, 15, 131, 208, 17, 31, 10],⟨areaIndex (0,5,7),true,(83381/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(83381/500000)⟩, ⟨areaIndex (2,5,8),false,(213139/500000)⟩, ⟨areaIndex (2,4,8),false,(315361/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(134501/250000)⟩, ⟨areaIndex (2,4,7),false,(315361/1000000)⟩, ⟨areaIndex (1,4,7),false,(407131/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(22291/62500)⟩, ⟨areaIndex (3,4,7),true,(195527/500000)⟩, ⟨areaIndex (2,8,9),true,(391037/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(269687/500000)⟩, ⟨areaIndex (4,7,9),false,(252553/500000)⟩, ⟨areaIndex (0,5,9),true,(72767/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[9, 16, 132, 209, 176, 20, 28],⟨areaIndex (1,4,7),true,(120051/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[10, 17, 133, 210, 23, 32, 28],⟨areaIndex (1,5,7),true,(51363/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[11, 18, 134, 211, 21, 214],⟨areaIndex (2,4,7),true,(4197/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[12, 19, 135, 212, 32, 26],⟨areaIndex (2,5,7),true,(5953/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[13, 20, 136, 213, 219, 203, 202],⟨areaIndex (4,5,7),true,(24293/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[15, 21, 17, 202, 243, 5, 16],⟨areaIndex (0,5,8),true,(32117/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,5, true⟩,[16, 22, 18, 203, 230, 4, 33],⟨areaIndex (1,5,8),true,(128673/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[17, 23, 19, 204, 4, 219],⟨areaIndex (2,4,8),true,(168107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[18, 24, 20, 205, 223, 4, 31],⟨areaIndex (2,5,8),true,(4781/20000)⟩⟩, .regular ⟨.polynomial 45,[23, 206],⟨areaIndex (1,4,9),true,(710369/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[24, 23],⟨areaIndex (1,5,9),true,(726253/1000000)⟩⟩, .regular ⟨.polynomial 51,[5, 26, 204],⟨areaIndex (0,5,9),true,(183401/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(183401/500000)⟩, ⟨areaIndex (1,5,9),true,(726253/1000000)⟩, ⟨areaIndex (1,4,9),true,(710369/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(4781/20000)⟩, ⟨areaIndex (2,4,8),true,(168107/1000000)⟩, ⟨areaIndex (1,5,8),true,(128673/500000)⟩,
   ⟨areaIndex (0,5,8),true,(32117/200000)⟩, ⟨areaIndex (4,5,7),true,(24293/250000)⟩, ⟨areaIndex (2,5,7),true,(5953/31250)⟩,
   ⟨areaIndex (2,4,7),true,(4197/25000)⟩, ⟨areaIndex (1,5,7),true,(51363/200000)⟩, ⟨areaIndex (1,4,7),true,(120051/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 1,[194, 9, 144],⟨areaIndex (4,7,9),false,(504137/1000000)⟩⟩, .regular ⟨.polynomial 54,[195, 5, 25],⟨areaIndex (2,8,9),false,(538291/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[5, 22, 207],⟨areaIndex (2,5,9),true,(723087/1000000)⟩⟩, .regular ⟨.polynomial 4,[262, 0, 33, 245, 205],⟨areaIndex (1,2,5),true,(111451/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 148, 228, 225, 2],⟨areaIndex (2,4,7),true,(168531/1000000)⟩⟩, .regular ⟨.polynomial 7,[16, 29, 7, 214, 4],⟨areaIndex (1,4,8),true,(5901/31250)⟩⟩,
   .regular ⟨.polynomial 8,[1, 30, 230, 215, 5],⟨areaIndex (2,4,8),true,(84293/500000)⟩⟩, .regular ⟨.polynomial 9,[264, 4, 7, 3, 204],⟨areaIndex (0,2,5),true,(347/3125)⟩⟩,
   .regular ⟨.polynomial 66,[252, 27, 247, 3, 25],⟨areaIndex (2,3,7),true,(7989/62500)⟩⟩, .regular ⟨.polynomial 63,[0, 218, 230, 28, 25],⟨areaIndex (3,7,8),true,(153017/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[3, 215, 30, 221, 23],⟨areaIndex (4,8,9),true,(122091/1000000)⟩⟩, .regular ⟨.polynomial 68,[232, 0, 31, 220, 25],⟨areaIndex (7,8,9),true,(151321/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(151321/1000000)⟩, ⟨areaIndex (4,8,9),true,(122091/1000000)⟩, ⟨areaIndex (3,7,8),true,(153017/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(7989/62500)⟩, ⟨areaIndex (0,2,5),true,(347/3125)⟩, ⟨areaIndex (2,4,8),true,(84293/500000)⟩,
   ⟨areaIndex (1,4,8),true,(5901/31250)⟩, ⟨areaIndex (2,4,7),true,(168531/1000000)⟩, ⟨areaIndex (1,2,5),true,(111451/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(723087/1000000)⟩, ⟨areaIndex (2,8,9),false,(538291/1000000)⟩, ⟨areaIndex (4,7,9),false,(504137/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 14,[228, 256, 236, 251, 240, 23, 208],⟨areaIndex (1,7,9),true,(11021/100000)⟩⟩, .regular ⟨.polynomial 27,[218, 8, 33, 20, 10, 222, 12],⟨areaIndex (2,5,8),true,(59963/250000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 219, 223, 11, 235, 224, 29],⟨areaIndex (2,4,8),true,(85101/500000)⟩⟩, .regular ⟨.polynomial 30,[203, 3, 17, 236, 257, 224, 209],⟨areaIndex (1,7,8),true,(112019/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[243, 4, 226, 237, 13, 225, 210],⟨areaIndex (5,7,8),true,(3487/31250)⟩⟩, .regular ⟨.polynomial 32,[247, 222, 235, 37, 244, 230, 165],⟨areaIndex (4,8,9),true,(30603/250000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 239, 8],⟨areaIndex (2,3,8),true,(373841/1000000)⟩⟩, .regular ⟨.polynomial 61,[14, 213, 163],⟨areaIndex (4,7,9),false,(251743/500000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 214, 2],⟨areaIndex (2,8,9),false,(6689/12500)⟩⟩, .regular ⟨.polynomial 69,[7, 41, 226],⟨areaIndex (2,5,9),true,(723889/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[243, 166, 10],⟨areaIndex (2,8,9),true,(200019/500000)⟩⟩, .regular ⟨.polynomial 40,[244, 167, 2],⟨areaIndex (7,8,9),false,(286403/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(286403/1000000)⟩, ⟨areaIndex (2,8,9),true,(200019/500000)⟩, ⟨areaIndex (2,5,9),true,(723889/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(6689/12500)⟩, ⟨areaIndex (4,7,9),false,(251743/500000)⟩, ⟨areaIndex (2,3,8),true,(373841/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(30603/250000)⟩, ⟨areaIndex (5,7,8),true,(3487/31250)⟩, ⟨areaIndex (1,7,8),true,(112019/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(85101/500000)⟩, ⟨areaIndex (2,5,8),true,(59963/250000)⟩, ⟨areaIndex (1,7,9),true,(11021/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 41,[157, 14, 233],⟨areaIndex (3,4,7),true,(12513/31250)⟩⟩, .regular ⟨.polynomial 42,[234, 7, 13],⟨areaIndex (4,7,9),true,(366733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[226, 1, 37, 265, 226],⟨areaIndex (1,4,7),false,(397769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[223, 160, 12, 8, 272, 227],⟨areaIndex (1,3,8),false,(10817/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[222, 2, 172, 23, 222],⟨areaIndex (2,4,7),false,(76321/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[223, 3, 173, 24, 222, 239],⟨areaIndex (5,7,9),false,(268111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,4, false⟩,[224, 12, 7, 15, 224],⟨areaIndex (2,4,8),false,(76321/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,5, false⟩,[224, 236, 8, 17, 224],⟨areaIndex (2,5,8),false,(417277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[11, 20, 176, 253, 220, 26, 34],⟨areaIndex (1,4,7),true,(242101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[12, 21, 177, 254, 29, 38, 34],⟨areaIndex (1,5,7),true,(260753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[13, 22, 178, 255, 19, 258],⟨areaIndex (2,4,7),true,(8507/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[14, 23, 179, 256, 21, 13],⟨areaIndex (2,5,7),true,(97801/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(97801/500000)⟩, ⟨areaIndex (2,4,7),true,(8507/50000)⟩, ⟨areaIndex (1,5,7),true,(260753/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(242101/1000000)⟩, ⟨areaIndex (2,5,8),false,(417277/1000000)⟩, ⟨areaIndex (2,4,8),false,(76321/250000)⟩,
   ⟨areaIndex (5,7,9),false,(268111/500000)⟩, ⟨areaIndex (2,4,7),false,(76321/250000)⟩, ⟨areaIndex (1,3,8),false,(10817/20000)⟩,
   ⟨areaIndex (1,4,7),false,(397769/1000000)⟩, ⟨areaIndex (4,7,9),true,(366733/1000000)⟩, ⟨areaIndex (3,4,7),true,(12513/31250)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[15, 24, 180, 257, 263, 247, 246],⟨areaIndex (4,5,7),true,(1523/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,5, true⟩,[17, 25, 19, 246, 273, 3, 38],⟨areaIndex (1,5,8),true,(259803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[18, 26, 20, 247, 265, 2, 16],⟨areaIndex (2,5,8),true,(243527/1000000)⟩⟩, .regular ⟨.polynomial 46,[23, 22],⟨areaIndex (1,5,9),true,(730453/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[279, 7, 15],⟨areaIndex (1,3,4),true,(735517/1000000)⟩⟩, .regular ⟨.polynomial 70,[8, 28, 15],⟨areaIndex (1,4,9),true,(179761/250000)⟩⟩,
   .regular ⟨.polynomial 71,[23, 27, 175],⟨areaIndex (2,3,4),true,(349221/500000)⟩⟩, .regular ⟨.polynomial 1,[237, 8, 187],⟨areaIndex (4,7,9),false,(501877/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[5, 21, 249],⟨areaIndex (2,5,9),true,(147313/200000)⟩⟩, .regular ⟨.polynomial 4,[304, 0, 37, 287, 247],⟨areaIndex (1,2,5),true,(113583/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 28, 4, 255, 2],⟨areaIndex (1,4,8),true,(48073/250000)⟩⟩, .regular ⟨.polynomial 66,[291, 22, 286, 12, 20],⟨areaIndex (2,3,7),true,(66699/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(66699/500000)⟩, ⟨areaIndex (1,4,8),true,(48073/250000)⟩, ⟨areaIndex (1,2,5),true,(113583/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(147313/200000)⟩, ⟨areaIndex (4,7,9),false,(501877/1000000)⟩, ⟨areaIndex (2,3,4),true,(349221/500000)⟩,
   ⟨areaIndex (1,4,9),true,(179761/250000)⟩, ⟨areaIndex (1,3,4),true,(735517/1000000)⟩, ⟨areaIndex (1,5,9),true,(730453/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(243527/1000000)⟩, ⟨areaIndex (1,5,8),true,(259803/1000000)⟩, ⟨areaIndex (4,5,7),true,(1523/15625)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 63,[0, 257, 269, 23, 19],⟨areaIndex (3,7,8),true,(81309/500000)⟩⟩, .regular ⟨.polynomial 67,[34, 254, 26, 260, 17],⟨areaIndex (4,8,9),true,(127091/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[271, 0, 27, 259, 26],⟨areaIndex (2,4,8),true,(171167/1000000)⟩⟩, .regular ⟨.polynomial 68,[272, 1, 28, 260, 20],⟨areaIndex (7,8,9),true,(160581/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[280, 262, 7, 268, 246],⟨areaIndex (3,5,9),true,(18641/200000)⟩⟩, .regular ⟨.polynomial 11,[262, 298, 274, 12, 2, 292, 25],⟨areaIndex (2,4,7),true,(171897/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[1, 298, 9, 293, 282, 20, 202],⟨areaIndex (1,7,9),true,(111817/1000000)⟩⟩, .regular ⟨.polynomial 27,[260, 1, 32, 18, 10, 264, 11],⟨areaIndex (2,5,8),true,(49207/200000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 261, 272, 0, 284, 267, 250],⟨areaIndex (3,5,8),true,(23313/200000)⟩⟩, .regular ⟨.polynomial 60,[3, 262, 266, 12, 278, 267, 27],⟨areaIndex (2,4,8),true,(173689/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[25, 3, 32],⟨areaIndex (1,4,9),true,(720651/1000000)⟩⟩, .regular ⟨.polynomial 75,[11, 5, 34],⟨areaIndex (2,3,4),true,(705711/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(705711/1000000)⟩, ⟨areaIndex (1,4,9),true,(720651/1000000)⟩, ⟨areaIndex (2,4,8),true,(173689/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(23313/200000)⟩, ⟨areaIndex (2,5,8),true,(49207/200000)⟩, ⟨areaIndex (1,7,9),true,(111817/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(171897/1000000)⟩, ⟨areaIndex (3,5,9),true,(18641/200000)⟩, ⟨areaIndex (7,8,9),true,(160581/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(171167/1000000)⟩, ⟨areaIndex (4,8,9),true,(127091/1000000)⟩, ⟨areaIndex (3,7,8),true,(81309/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 38,[12, 281, 11],⟨areaIndex (2,3,8),true,(48627/125000)⟩⟩, .regular ⟨.polynomial 39,[3, 255, 11],⟨areaIndex (2,8,9),false,(263477/500000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 39, 12],⟨areaIndex (2,4,9),true,(350409/500000)⟩⟩, .regular ⟨.polynomial 69,[7, 40, 268],⟨areaIndex (2,5,9),true,(739073/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[285, 208, 12],⟨areaIndex (2,8,9),true,(204649/500000)⟩⟩, .regular ⟨.polynomial 41,[198, 16, 274],⟨areaIndex (3,4,7),true,(410017/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[275, 16, 14],⟨areaIndex (4,7,9),true,(5948/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[267, 1, 34, 306, 267],⟨areaIndex (1,4,7),false,(48521/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[268, 2, 35, 307, 310, 296, 5],⟨areaIndex (2,7,9),true,(156429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[217, 12, 13, 8, 217],⟨areaIndex (2,5,8),false,(401419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[264, 3, 1, 16, 264],⟨areaIndex (2,4,7),false,(290633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[265, 4, 2, 17, 265],⟨areaIndex (4,7,9),false,(31213/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(31213/62500)⟩, ⟨areaIndex (2,4,7),false,(290633/1000000)⟩, ⟨areaIndex (2,5,8),false,(401419/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(156429/1000000)⟩, ⟨areaIndex (1,4,7),false,(48521/125000)⟩, ⟨areaIndex (4,7,9),true,(5948/15625)⟩,
   ⟨areaIndex (3,4,7),true,(410017/1000000)⟩, ⟨areaIndex (2,8,9),true,(204649/500000)⟩, ⟨areaIndex (2,5,9),true,(739073/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(350409/500000)⟩, ⟨areaIndex (2,8,9),false,(263477/500000)⟩, ⟨areaIndex (2,3,8),true,(48627/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,2,4, false⟩,[266, 22, 7, 14, 266],⟨areaIndex (2,4,8),false,(58269/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[266, 278, 8, 17, 13, 291, 289],⟨areaIndex (3,4,8),true,(38899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[12, 22, 5, 295, 262, 27, 15],⟨areaIndex (1,4,7),true,(49389/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[13, 23, 6, 296, 29, 37, 35],⟨areaIndex (1,5,7),true,(132929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[14, 24, 7, 297, 18, 13],⟨areaIndex (2,4,7),true,(35049/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[15, 25, 8, 298, 21, 13],⟨areaIndex (2,5,7),true,(12717/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[16, 26, 9, 299, 305, 289, 288],⟨areaIndex (4,5,7),true,(97819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[7, 27, 29, 288, 2, 16],⟨areaIndex (2,4,8),true,(175103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[8, 28, 30, 289, 307, 2, 16],⟨areaIndex (2,5,8),true,(25027/100000)⟩⟩, .regular ⟨.polynomial 71,[20, 1, 7],⟨areaIndex (2,3,4),true,(143943/200000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 13, 15],⟨areaIndex (2,4,9),true,(356173/500000)⟩⟩, .regular ⟨.polynomial 1,[277, 6, 14],⟨areaIndex (4,7,9),false,(24803/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(24803/50000)⟩, ⟨areaIndex (2,4,9),true,(356173/500000)⟩, ⟨areaIndex (2,3,4),true,(143943/200000)⟩,
   ⟨areaIndex (2,5,8),true,(25027/100000)⟩, ⟨areaIndex (2,4,8),true,(175103/1000000)⟩, ⟨areaIndex (4,5,7),true,(97819/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(12717/62500)⟩, ⟨areaIndex (2,4,7),true,(35049/200000)⟩, ⟨areaIndex (1,5,7),true,(132929/500000)⟩,
   ⟨areaIndex (1,4,7),true,(49389/200000)⟩, ⟨areaIndex (3,4,8),true,(38899/250000)⟩, ⟨areaIndex (2,4,8),false,(58269/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 54,[278, 4, 34],⟨areaIndex (2,8,9),false,(26277/50000)⟩⟩, .regular ⟨.polynomial 65,[4, 20, 290],⟨areaIndex (2,5,9),true,(94071/125000)⟩⟩,
   .regular ⟨.polynomial 55,[307, 17, 34],⟨areaIndex (2,8,9),true,(41001/100000)⟩⟩, .regular ⟨.polynomial 56,[13, 38, 296],⟨areaIndex (3,4,7),true,(205607/500000)⟩⟩,
   .regular ⟨.polynomial 62,[4, 297, 38],⟨areaIndex (7,8,9),false,(275969/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 20, 6, 310, 4],⟨areaIndex (2,4,7),true,(178177/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 40, 7, 299, 6],⟨areaIndex (2,4,8),true,(179197/1000000)⟩⟩, .regular ⟨.polynomial 66,[335, 3, 330, 1, 23],⟨areaIndex (2,3,7),true,(14121/100000)⟩⟩,
   .regular ⟨.polynomial 63,[0, 301, 313, 4, 21],⟨areaIndex (3,7,8),true,(17677/100000)⟩⟩, .regular ⟨.polynomial 64,[314, 26, 24, 302, 4],⟨areaIndex (2,4,7),true,(181/1000)⟩⟩,
   .regular ⟨.polynomial 67,[3, 299, 7, 305, 24],⟨areaIndex (4,8,9),true,(68253/500000)⟩⟩, .regular ⟨.polynomial 68,[316, 0, 8, 304, 6],⟨areaIndex (2,4,8),true,(46043/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(46043/250000)⟩, ⟨areaIndex (4,8,9),true,(68253/500000)⟩, ⟨areaIndex (2,4,7),true,(181/1000)⟩,
   ⟨areaIndex (3,7,8),true,(17677/100000)⟩, ⟨areaIndex (2,3,7),true,(14121/100000)⟩, ⟨areaIndex (2,4,8),true,(179197/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(178177/1000000)⟩, ⟨areaIndex (7,8,9),false,(275969/1000000)⟩, ⟨areaIndex (3,4,7),true,(205607/500000)⟩,
   ⟨areaIndex (2,8,9),true,(41001/100000)⟩, ⟨areaIndex (2,5,9),true,(94071/125000)⟩, ⟨areaIndex (2,8,9),false,(26277/50000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 68,[317, 1, 9, 305, 23],⟨areaIndex (7,8,9),true,(43613/250000)⟩⟩, .regular ⟨.polynomial 72,[325, 307, 11, 313, 291],⟨areaIndex (3,5,9),true,(95003/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[0, 342, 12, 337, 326, 22, 246],⟨areaIndex (1,7,9),true,(57083/500000)⟩⟩, .regular ⟨.polynomial 27,[304, 5, 12, 20, 13, 308, 15],⟨areaIndex (2,5,8),true,(255873/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 305, 316, 0, 328, 311, 294],⟨areaIndex (3,5,8),true,(120061/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 322, 8],⟨areaIndex (2,3,8),true,(20549/50000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 296, 7],⟨areaIndex (2,8,9),false,(31691/62500)⟩⟩, .regular ⟨.polynomial 39,[7, 16, 8],⟨areaIndex (2,4,9),true,(11417/15625)⟩⟩,
   .regular ⟨.polynomial 40,[325, 35, 7],⟨areaIndex (2,8,9),true,(423881/1000000)⟩⟩, .regular ⟨.polynomial 41,[31, 12, 314],⟨areaIndex (3,4,7),true,(212683/500000)⟩⟩,
   .regular ⟨.polynomial 42,[315, 11, 9],⟨areaIndex (4,7,9),true,(201979/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[307, 1, 32, 346, 307],⟨areaIndex (1,4,7),false,(372819/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(372819/1000000)⟩, ⟨areaIndex (4,7,9),true,(201979/500000)⟩, ⟨areaIndex (3,4,7),true,(212683/500000)⟩,
   ⟨areaIndex (2,8,9),true,(423881/1000000)⟩, ⟨areaIndex (2,4,9),true,(11417/15625)⟩, ⟨areaIndex (2,8,9),false,(31691/62500)⟩,
   ⟨areaIndex (2,3,8),true,(20549/50000)⟩, ⟨areaIndex (3,5,8),true,(120061/1000000)⟩, ⟨areaIndex (2,5,8),true,(255873/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(57083/500000)⟩, ⟨areaIndex (3,5,9),true,(95003/1000000)⟩, ⟨areaIndex (7,8,9),true,(43613/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[308, 2, 33, 347, 350, 336, 4],⟨areaIndex (2,7,9),true,(79773/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[257, 8, 9, 7, 257],⟨areaIndex (2,5,8),false,(375959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,4, false⟩,[304, 15, 5, 14, 304],⟨areaIndex (2,4,8),false,(267347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,9, false⟩,[305, 16, 6, 15, 305],⟨areaIndex (4,8,9),false,(219681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[9, 15, 3, 333, 16, 8],⟨areaIndex (2,4,7),true,(95983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[10, 16, 4, 334, 307, 1],⟨areaIndex (4,7,9),false,(242297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,8, false⟩,[11, 17, 5, 335, 4, 319],⟨areaIndex (5,7,8),false,(171651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[1, 18, 20, 324, 2, 11],⟨areaIndex (2,4,8),true,(194303/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 7, 9],⟨areaIndex (2,4,9),true,(75547/100000)⟩⟩, .regular ⟨.polynomial 1,[311, 4, 8],⟨areaIndex (4,7,9),false,(238111/500000)⟩⟩,
   .regular ⟨.polynomial 54,[312, 2, 23],⟨areaIndex (2,8,9),false,(19877/40000)⟩⟩, .regular ⟨.polynomial 55,[340, 10, 22],⟨areaIndex (2,8,9),true,(213499/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(213499/500000)⟩, ⟨areaIndex (2,8,9),false,(19877/40000)⟩, ⟨areaIndex (4,7,9),false,(238111/500000)⟩,
   ⟨areaIndex (2,4,9),true,(75547/100000)⟩, ⟨areaIndex (2,4,8),true,(194303/1000000)⟩, ⟨areaIndex (5,7,8),false,(171651/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(242297/500000)⟩, ⟨areaIndex (2,4,7),true,(95983/500000)⟩, ⟨areaIndex (4,8,9),false,(219681/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(267347/1000000)⟩, ⟨areaIndex (2,5,8),false,(375959/1000000)⟩, ⟨areaIndex (2,7,9),true,(79773/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 55,[1, 341, 11],⟨areaIndex (7,8,9),false,(244379/1000000)⟩⟩, .regular ⟨.polynomial 5,[5, 12, 4, 342, 2],⟨areaIndex (2,4,7),true,(203771/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 27, 5, 331, 4],⟨areaIndex (2,4,8),true,(205943/1000000)⟩⟩, .regular ⟨.polynomial 76,[367, 16, 24, 1, 15],⟨areaIndex (2,7,9),true,(163167/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[1, 329, 4, 335, 14],⟨areaIndex (4,8,9),true,(19571/125000)⟩⟩, .regular ⟨.polynomial 68,[346, 0, 5, 334, 4],⟨areaIndex (2,4,8),true,(222079/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[347, 1, 6, 335, 15],⟨areaIndex (7,8,9),true,(203/1000)⟩⟩, .regular ⟨.polynomial 77,[338, 0, 336, 332, 12],⟨areaIndex (4,8,9),true,(160371/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 322, 0],⟨areaIndex (2,8,9),false,(111321/250000)⟩⟩, .regular ⟨.polynomial 40,[5, 0, 2],⟨areaIndex (2,7,8),false,(79117/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(79117/1000000)⟩, ⟨areaIndex (2,8,9),false,(111321/250000)⟩, ⟨areaIndex (4,8,9),true,(160371/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(203/1000)⟩, ⟨areaIndex (2,4,8),true,(222079/1000000)⟩, ⟨areaIndex (4,8,9),true,(19571/125000)⟩,
   ⟨areaIndex (2,7,9),true,(163167/1000000)⟩, ⟨areaIndex (2,4,8),true,(205943/1000000)⟩, ⟨areaIndex (2,4,7),true,(203771/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(244379/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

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
  exact false_of_endpoints (l := 351) (u := 0)
    (index := areaIndex (2,7,8)) (low := (93/1000))
    (high := (79117/1000000)) hb27
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppppppStage0
