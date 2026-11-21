module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpppppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpppppmStage0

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
   Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(96910607907/157000000000)⟩, ⟨areaIndex (2,4,9),false,(25990845913/31400000000)⟩, ⟨areaIndex (2,3,9),false,(61754851/125000000)⟩,
   ⟨areaIndex (2,3,8),false,(65053860199/100000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(173341759/200000000)⟩,
   ⟨areaIndex (1,4,9),false,(178237/200000)⟩, ⟨areaIndex (1,4,5),false,(299233/1000000)⟩, ⟨areaIndex (1,3,8),false,(21999218369/31250000000)⟩,
   ⟨areaIndex (1,3,5),false,(197976041/200000000)⟩, ⟨areaIndex (1,3,4),false,(178237/200000)⟩, ⟨areaIndex (1,2,9),false,(46049539563/78500000000)⟩,
   ⟨areaIndex (0,4,9),false,(34485972233/40000000000)⟩, ⟨areaIndex (0,3,4),false,(82505439717/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,9),false,(1375283939303/1962500000000)⟩, ⟨areaIndex (0,1,4),false,(299233/1000000)⟩, ⟨areaIndex (0,1,3),false,(1164210613/1562500000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(700767/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(970487337/5000000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21763/200000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (25990845913/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (61754851/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (65053860199/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178237/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197976041/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (46049539563/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (34485972233/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (1375283939303/1962500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (1164210613/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (970487337/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,2,7,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 2 4 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 2 4 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 2 7 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 7 2 3 4 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 9 2 4 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 0 3 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 1 3 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 8 1 4 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 9 1 3 4 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 3 7 1 2 4 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 7 1 3 5 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 4 7 2 3 5 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 1 2 4 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,1,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,1,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,2,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,4,5,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,4,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,3,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,4,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (3,4,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,1,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,3,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,3,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,3,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,4,9) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,8,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (3,4,7) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,5,9) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (4,7,9) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 0 7 1 3 5 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 7 0 1 4 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 8 9 0 2 4 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (2,4,5,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (2,4,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (3,5,8,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (0,1,3) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 1 3 2 5 7 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 2 7 0 1 8 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,1,3,4)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,1,4,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,2,3,7)

def clause66 : Clause := [(relation66.index facts true).getD []]

def terms67 : SignedPoly := [((1),[(4,5,9),(4,7,9)]), ((-1023/1000),[(4,5,9)]), ((1023/1000),[(4,5,7)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 7) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation68 : Relation := .fan (1,3,8) 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 4 8 0 2 3 5

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (1,2,3,7)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (1,3,7,8)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 7 9 0 1 4 5

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (1,4,7,9)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (1,5,7,9)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (1,7,8,9)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (2,5,7,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   clause67_holds S hs,
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 45, 20],⟨areaIndex (1,8,9),false,(141037/200000)⟩⟩, .regular ⟨.polynomial 1,[6, 42, 39],⟨areaIndex (3,4,7),false,(680709/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 40, 36],⟨areaIndex (4,7,9),false,(320867/500000)⟩⟩, .regular ⟨.polynomial 3,[69, 39, 64, 53, 17],⟨areaIndex (1,2,4),true,(11901/100000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 38, 40, 39, 4],⟨areaIndex (2,4,7),true,(118573/1000000)⟩⟩, .regular ⟨.polynomial 5,[67, 34, 64, 44, 9],⟨areaIndex (0,3,9),true,(107507/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 35, 54, 45, 10],⟨areaIndex (1,3,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 7,[50, 37, 47, 40, 11],⟨areaIndex (3,4,8),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[73, 31, 65, 52, 20],⟨areaIndex (1,4,5),true,(4403/40000)⟩⟩, .regular ⟨.polynomial 9,[70, 32, 66, 45, 21],⟨areaIndex (2,4,5),true,(137673/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 31, 54, 5, 11],⟨areaIndex (1,4,7),true,(139529/1000000)⟩⟩, .regular ⟨.polynomial 11,[0, 31, 55, 33, 8],⟨areaIndex (1,4,8),true,(60397/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(60397/500000)⟩, ⟨areaIndex (1,4,7),true,(139529/1000000)⟩, ⟨areaIndex (2,4,5),true,(137673/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(4403/40000)⟩, ⟨areaIndex (3,4,8),true,(93731/1000000)⟩, ⟨areaIndex (1,3,9),true,(93731/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(107507/1000000)⟩, ⟨areaIndex (2,4,7),true,(118573/1000000)⟩, ⟨areaIndex (1,2,4),true,(11901/100000)⟩,
   ⟨areaIndex (4,7,9),false,(320867/500000)⟩, ⟨areaIndex (3,4,7),false,(680709/1000000)⟩, ⟨areaIndex (1,8,9),false,(141037/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[7, 32, 48, 34, 9],⟨areaIndex (2,4,8),true,(117757/1000000)⟩⟩, .regular ⟨.polynomial 13,[35, 66, 48, 62, 0, 60, 21],⟨areaIndex (2,4,7),true,(60209/500000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 7, 35, 67, 50, 61, 24],⟨areaIndex (2,7,9),true,(57101/500000)⟩⟩, .regular ⟨.polynomial 15,[50, 59, 33, 11, 0, 3, 15],⟨areaIndex (1,4,7),true,(3621/25000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 68, 52, 63, 55, 0, 21],⟨areaIndex (1,7,9),true,(24997/250000)⟩⟩, .regular ⟨.polynomial 17,[39, 67, 52, 61, 4, 0, 16],⟨areaIndex (2,4,7),true,(60243/500000)⟩⟩,
   .regular ⟨.polynomial 18,[45, 79, 72, 61, 12, 0, 19],⟨areaIndex (0,3,7),true,(11543/100000)⟩⟩, .regular ⟨.polynomial 19,[66, 55, 46, 15, 12, 1, 24],⟨areaIndex (1,7,9),true,(25067/250000)⟩⟩,
   .regular ⟨.polynomial 20,[41, 71, 0, 7, 64, 55, 20],⟨areaIndex (1,4,7),true,(6629/40000)⟩⟩, .regular ⟨.polynomial 21,[53, 71, 0, 60, 68, 57, 31],⟨areaIndex (2,7,9),true,(7427/62500)⟩⟩,
   .regular ⟨.polynomial 22,[18, 49, 58, 69, 72, 54, 28],⟨areaIndex (2,3,7),true,(113957/1000000)⟩⟩, .regular ⟨.polynomial 23,[71, 45, 53, 2, 69, 48, 21],⟨areaIndex (1,5,8),true,(6223/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(6223/40000)⟩, ⟨areaIndex (2,3,7),true,(113957/1000000)⟩, ⟨areaIndex (2,7,9),true,(7427/62500)⟩,
   ⟨areaIndex (1,4,7),true,(6629/40000)⟩, ⟨areaIndex (1,7,9),true,(25067/250000)⟩, ⟨areaIndex (0,3,7),true,(11543/100000)⟩,
   ⟨areaIndex (2,4,7),true,(60243/500000)⟩, ⟨areaIndex (1,7,9),true,(24997/250000)⟩, ⟨areaIndex (1,4,7),true,(3621/25000)⟩,
   ⟨areaIndex (2,7,9),true,(57101/500000)⟩, ⟨areaIndex (2,4,7),true,(60209/500000)⟩, ⟨areaIndex (2,4,8),true,(117757/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[66, 46, 54, 6, 64, 49, 22],⟨areaIndex (2,5,8),true,(74697/500000)⟩⟩, .regular ⟨.polynomial 25,[21, 43, 69, 60, 75, 47, 26],⟨areaIndex (1,7,8),true,(50897/500000)⟩⟩,
   .regular ⟨.polynomial 26,[89, 7, 73],⟨areaIndex (0,1,3),true,(30143/100000)⟩⟩, .regular ⟨.polynomial 27,[90, 81, 7],⟨areaIndex (0,1,9),true,(71567/250000)⟩⟩,
   .regular ⟨.polynomial 28,[88, 82, 6],⟨areaIndex (0,2,9),true,(4763/15625)⟩⟩, .regular ⟨.polynomial 29,[36, 35, 52],⟨areaIndex (1,5,9),false,(455709/500000)⟩⟩,
   .regular ⟨.polynomial 30,[35, 32, 66],⟨areaIndex (3,4,9),false,(166687/250000)⟩⟩, .regular ⟨.polynomial 31,[8, 66, 59],⟨areaIndex (2,3,8),true,(299957/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 33, 52],⟨areaIndex (2,8,9),false,(616977/1000000)⟩⟩, .regular ⟨.polynomial 33,[68, 11, 51],⟨areaIndex (2,8,9),true,(4763/15625)⟩⟩,
   .regular ⟨.polynomial 34,[26, 62, 56],⟨areaIndex (3,4,7),true,(279731/1000000)⟩⟩, .regular ⟨.polynomial 35,[68],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,4,7),true,(279731/1000000)⟩, ⟨areaIndex (2,8,9),true,(4763/15625)⟩,
   ⟨areaIndex (2,8,9),false,(616977/1000000)⟩, ⟨areaIndex (2,3,8),true,(299957/1000000)⟩, ⟨areaIndex (3,4,9),false,(166687/250000)⟩,
   ⟨areaIndex (1,5,9),false,(455709/500000)⟩, ⟨areaIndex (0,2,9),true,(4763/15625)⟩, ⟨areaIndex (0,1,9),true,(71567/250000)⟩,
   ⟨areaIndex (0,1,3),true,(30143/100000)⟩, ⟨areaIndex (1,7,8),true,(50897/500000)⟩, ⟨areaIndex (2,5,8),true,(74697/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[79],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 36,[27],⟨areaIndex (2,3,4),false,(862327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[55, 85, 19, 101, 9, 88, 77],⟨areaIndex (2,7,9),true,(1493/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[54, 19, 93, 102, 94, 15, 58],⟨areaIndex (5,7,8),true,(12663/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[54, 1, 94, 100, 98, 8, 66],⟨areaIndex (3,7,8),true,(120733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[54, 33, 97, 99, 95, 68, 62],⟨areaIndex (7,8,9),true,(22793/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[52, 7, 21, 89, 106, 101, 99],⟨areaIndex (0,5,7),true,(31897/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[53, 8, 22, 90, 93, 82, 79],⟨areaIndex (2,7,9),true,(155717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[6, 9, 26, 21, 6],⟨areaIndex (3,4,7),false,(156971/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 75, 20, 13, 111, 18, 109],⟨areaIndex (0,1,8),true,(12733/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[10, 76, 21, 14, 10],⟨areaIndex (2,5,8),false,(514043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[11, 77, 22, 15, 90, 80],⟨areaIndex (3,4,8),true,(25479/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(25479/250000)⟩, ⟨areaIndex (2,5,8),false,(514043/1000000)⟩, ⟨areaIndex (0,1,8),true,(12733/100000)⟩,
   ⟨areaIndex (3,4,7),false,(156971/250000)⟩, ⟨areaIndex (2,7,9),true,(155717/1000000)⟩, ⟨areaIndex (0,5,7),true,(31897/250000)⟩,
   ⟨areaIndex (7,8,9),true,(22793/200000)⟩, ⟨areaIndex (3,7,8),true,(120733/1000000)⟩, ⟨areaIndex (5,7,8),true,(12663/125000)⟩,
   ⟨areaIndex (2,7,9),true,(1493/12500)⟩, ⟨areaIndex (2,3,4),false,(862327/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[12, 78, 23, 16, 87, 77],⟨areaIndex (3,8,9),true,(25451/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[52, 8, 84, 26, 91, 24],⟨areaIndex (2,5,7),true,(125383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[51, 71, 6, 32, 51],⟨areaIndex (4,7,9),false,(551531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,3,9, false⟩,[52, 71, 17, 38, 53, 20],⟨areaIndex (3,8,9),false,(552489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[19, 10, 8, 87, 118, 6, 24],⟨areaIndex (0,1,7),true,(32699/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[20, 11, 9, 88, 49, 41, 97],⟨areaIndex (1,4,7),true,(206131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[21, 12, 10, 89, 41, 90],⟨areaIndex (2,4,7),true,(13433/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,9, false⟩,[22, 13, 11, 90, 57, 3],⟨areaIndex (3,7,9),false,(458413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[11, 78, 15, 8, 115, 113, 13],⟨areaIndex (0,5,8),true,(126163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[12, 79, 16, 9, 99, 47, 7],⟨areaIndex (2,5,8),true,(211967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[7, 16, 78, 80, 3, 94],⟨areaIndex (2,4,8),true,(69837/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,3,9, false⟩,[8, 17, 79, 81, 28, 3],⟨areaIndex (3,8,9),false,(519191/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(519191/1000000)⟩, ⟨areaIndex (2,4,8),true,(69837/500000)⟩, ⟨areaIndex (2,5,8),true,(211967/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(126163/1000000)⟩, ⟨areaIndex (3,7,9),false,(458413/1000000)⟩, ⟨areaIndex (2,4,7),true,(13433/100000)⟩,
   ⟨areaIndex (1,4,7),true,(206131/1000000)⟩, ⟨areaIndex (0,1,7),true,(32699/250000)⟩, ⟨areaIndex (3,8,9),false,(552489/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(551531/1000000)⟩, ⟨areaIndex (2,5,7),true,(125383/1000000)⟩, ⟨areaIndex (3,8,9),true,(25451/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[34, 20],⟨areaIndex (1,3,5),true,(177487/250000)⟩⟩, .regular ⟨.polynomial 38,[35, 83],⟨areaIndex (1,4,9),true,(175411/250000)⟩⟩,
   .regular ⟨.polynomial 39,[97, 22],⟨areaIndex (2,3,5),true,(350577/500000)⟩⟩, .regular ⟨.polynomial 40,[10, 117, 43],⟨areaIndex (0,1,9),true,(10127/31250)⟩⟩,
   .regular ⟨.polynomial 41,[122, 7, 94],⟨areaIndex (0,3,5),true,(312163/1000000)⟩⟩, .regular ⟨.polynomial 42,[75, 112, 11],⟨areaIndex (3,4,7),false,(296027/500000)⟩⟩,
   .regular ⟨.polynomial 43,[30, 8, 96],⟨areaIndex (2,3,8),false,(602033/1000000)⟩⟩, .regular ⟨.polynomial 44,[44, 102, 26],⟨areaIndex (2,3,8),true,(32769/100000)⟩⟩,
   .regular ⟨.polynomial 2,[69, 13, 24],⟨areaIndex (4,7,9),false,(537687/1000000)⟩⟩, .regular ⟨.polynomial 45,[70, 10, 89],⟨areaIndex (2,8,9),false,(29753/50000)⟩⟩,
   .regular ⟨.polynomial 46,[105, 26, 28],⟨areaIndex (2,8,9),true,(181341/500000)⟩⟩, .regular ⟨.polynomial 47,[23, 30, 93],⟨areaIndex (3,4,7),true,(315649/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(315649/1000000)⟩, ⟨areaIndex (2,8,9),true,(181341/500000)⟩, ⟨areaIndex (2,8,9),false,(29753/50000)⟩,
   ⟨areaIndex (4,7,9),false,(537687/1000000)⟩, ⟨areaIndex (2,3,8),true,(32769/100000)⟩, ⟨areaIndex (2,3,8),false,(602033/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(296027/500000)⟩, ⟨areaIndex (0,3,5),true,(312163/1000000)⟩, ⟨areaIndex (0,1,9),true,(10127/31250)⟩,
   ⟨areaIndex (2,3,5),true,(350577/500000)⟩, ⟨areaIndex (1,4,9),true,(175411/250000)⟩, ⟨areaIndex (1,3,5),true,(177487/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[102, 23, 91],⟨areaIndex (3,5,9),true,(71951/250000)⟩⟩, .regular ⟨.polynomial 49,[95, 93, 31],⟨areaIndex (4,7,9),true,(59993/200000)⟩⟩,
   .regular ⟨.polynomial 50,[140, 13, 138, 127, 91],⟨areaIndex (1,2,5),true,(100221/1000000)⟩⟩, .regular ⟨.polynomial 51,[139, 13, 11, 66, 45],⟨areaIndex (0,1,4),true,(110733/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[17, 32, 112, 111, 6],⟨areaIndex (2,4,7),true,(145013/1000000)⟩⟩, .regular ⟨.polynomial 6,[130, 4, 16, 116, 41],⟨areaIndex (1,3,9),true,(20461/200000)⟩⟩,
   .regular ⟨.polynomial 7,[121, 108, 10, 111, 42],⟨areaIndex (3,4,8),true,(104759/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 102, 136, 17, 91],⟨areaIndex (1,4,5),true,(697/6250)⟩⟩,
   .regular ⟨.polynomial 52,[141, 104, 137, 21, 43],⟨areaIndex (0,4,8),true,(317/3125)⟩⟩, .regular ⟨.polynomial 9,[142, 104, 138, 117, 44],⟨areaIndex (0,4,9),true,(96973/250000)⟩⟩,
   .regular ⟨.polynomial 11,[28, 102, 20, 104, 13],⟨areaIndex (1,4,8),true,(157011/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 103, 119, 105, 14],⟨areaIndex (2,4,8),true,(72559/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(72559/500000)⟩, ⟨areaIndex (1,4,8),true,(157011/1000000)⟩, ⟨areaIndex (0,4,9),true,(96973/250000)⟩,
   ⟨areaIndex (0,4,8),true,(317/3125)⟩, ⟨areaIndex (1,4,5),true,(697/6250)⟩, ⟨areaIndex (3,4,8),true,(104759/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(20461/200000)⟩, ⟨areaIndex (2,4,7),true,(145013/1000000)⟩, ⟨areaIndex (0,1,4),true,(110733/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(100221/1000000)⟩, ⟨areaIndex (4,7,9),true,(59993/200000)⟩, ⟨areaIndex (3,5,9),true,(71951/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[148, 21, 19, 9, 93],⟨areaIndex (0,2,5),true,(97479/1000000)⟩⟩, .regular ⟨.polynomial 54,[17, 104, 14, 115, 38],⟨areaIndex (3,8,9),true,(124901/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[25, 140, 13, 33, 8, 43, 56],⟨areaIndex (0,3,7),true,(64033/500000)⟩⟩, .regular ⟨.polynomial 16,[118, 139, 123, 134, 126, 33, 49],⟨areaIndex (1,7,9),true,(53553/500000)⟩⟩,
   .regular ⟨.polynomial 56,[12, 44, 6, 140, 24, 11, 94],⟨areaIndex (0,2,7),true,(56279/500000)⟩⟩, .regular ⟨.polynomial 22,[85, 116, 125, 136, 139, 17, 95],⟨areaIndex (2,3,7),true,(117781/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[86, 48, 28, 125, 140, 112, 91],⟨areaIndex (1,7,8),true,(105667/1000000)⟩⟩, .regular ⟨.polynomial 57,[152, 110, 148, 20, 6, 111, 54],⟨areaIndex (0,8,9),true,(198843/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[39, 5, 139],⟨areaIndex (0,1,3),true,(175931/500000)⟩⟩, .regular ⟨.polynomial 27,[40, 147, 5],⟨areaIndex (0,1,9),true,(165451/500000)⟩⟩,
   .regular ⟨.polynomial 30,[56, 96, 130],⟨areaIndex (3,4,9),false,(331183/500000)⟩⟩, .regular ⟨.polynomial 31,[5, 130, 54],⟨areaIndex (2,3,8),true,(165757/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(165757/500000)⟩, ⟨areaIndex (3,4,9),false,(331183/500000)⟩, ⟨areaIndex (0,1,9),true,(165451/500000)⟩,
   ⟨areaIndex (0,1,3),true,(175931/500000)⟩, ⟨areaIndex (0,8,9),true,(198843/1000000)⟩, ⟨areaIndex (1,7,8),true,(105667/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(117781/1000000)⟩, ⟨areaIndex (0,2,7),true,(56279/500000)⟩, ⟨areaIndex (1,7,9),true,(53553/500000)⟩,
   ⟨areaIndex (0,3,7),true,(64033/500000)⟩, ⟨areaIndex (3,8,9),true,(124901/1000000)⟩, ⟨areaIndex (0,2,5),true,(97479/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 58,[59, 97, 119],⟨areaIndex (2,5,9),false,(427367/500000)⟩⟩, .regular ⟨.polynomial 59,[20, 98, 53],⟨areaIndex (4,7,9),false,(131751/250000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 99, 118],⟨areaIndex (2,8,9),false,(36851/62500)⟩⟩, .regular ⟨.polynomial 34,[20, 58, 121],⟨areaIndex (3,4,7),true,(79623/250000)⟩⟩,
   .regular ⟨.polynomial 60,[130, 14, 119],⟨areaIndex (3,5,9),true,(310901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[115, 57, 155, 12, 159, 5, 15],⟨areaIndex (3,7,8),true,(16267/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[116, 58, 156, 13, 45, 44, 121],⟨areaIndex (5,7,8),true,(116383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[116, 24, 22, 161, 157, 130, 29],⟨areaIndex (7,8,9),true,(116329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[114, 4, 50, 151, 168, 39, 161],⟨areaIndex (0,5,7),true,(35923/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[69, 135, 47, 9, 171, 12, 169],⟨areaIndex (0,1,8),true,(19187/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[70, 136, 48, 10, 70],⟨areaIndex (2,5,8),false,(241243/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[71, 137, 49, 11, 150, 140],⟨areaIndex (3,4,8),true,(105151/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(105151/1000000)⟩, ⟨areaIndex (2,5,8),false,(241243/500000)⟩, ⟨areaIndex (0,1,8),true,(19187/125000)⟩,
   ⟨areaIndex (0,5,7),true,(35923/250000)⟩, ⟨areaIndex (7,8,9),true,(116329/1000000)⟩, ⟨areaIndex (5,7,8),true,(116383/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(16267/125000)⟩, ⟨areaIndex (3,5,9),true,(310901/1000000)⟩, ⟨areaIndex (3,4,7),true,(79623/250000)⟩,
   ⟨areaIndex (2,8,9),false,(36851/62500)⟩, ⟨areaIndex (4,7,9),false,(131751/250000)⟩, ⟨areaIndex (2,5,9),false,(427367/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[41, 6, 143, 18, 45, 50],⟨areaIndex (2,5,7),true,(7489/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[110, 129, 38, 25, 162, 119, 31],⟨areaIndex (1,3,8),false,(606429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[111, 130, 39, 26, 160, 116],⟨areaIndex (1,8,9),false,(124873/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[12, 7, 67, 146, 177, 5, 17],⟨areaIndex (0,1,7),true,(146501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[13, 8, 68, 147, 108, 29, 50],⟨areaIndex (1,4,7),true,(13809/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[14, 9, 69, 148, 29, 149],⟨areaIndex (2,4,7),true,(147789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,9, false⟩,[15, 10, 70, 149, 116, 54],⟨areaIndex (3,7,9),false,(432337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[49, 137, 13, 7, 50, 172, 10],⟨areaIndex (0,5,8),true,(136429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[50, 138, 14, 8, 53, 106, 7],⟨areaIndex (2,5,8),true,(114167/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[19, 13, 137, 139, 41, 5, 23],⟨areaIndex (0,1,8),true,(77949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[20, 14, 138, 140, 4, 154],⟨areaIndex (2,4,8),true,(148549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,3,9, false⟩,[21, 15, 139, 141, 24, 4],⟨areaIndex (3,8,9),false,(252443/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(252443/500000)⟩, ⟨areaIndex (2,4,8),true,(148549/1000000)⟩, ⟨areaIndex (0,1,8),true,(77949/500000)⟩,
   ⟨areaIndex (2,5,8),true,(114167/500000)⟩, ⟨areaIndex (0,5,8),true,(136429/1000000)⟩, ⟨areaIndex (3,7,9),false,(432337/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(147789/1000000)⟩, ⟨areaIndex (1,4,7),true,(13809/62500)⟩, ⟨areaIndex (0,1,7),true,(146501/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(124873/200000)⟩, ⟨areaIndex (1,3,8),false,(606429/1000000)⟩, ⟨areaIndex (2,5,7),true,(7489/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 37,[29, 17],⟨areaIndex (1,3,5),true,(7289/10000)⟩⟩, .regular ⟨.polynomial 38,[30, 143],⟨areaIndex (1,4,9),true,(705517/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[157, 19],⟨areaIndex (2,3,5),true,(716233/1000000)⟩⟩, .regular ⟨.polynomial 61,[11, 36, 170],⟨areaIndex (0,1,3),true,(367567/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 178, 36],⟨areaIndex (0,1,9),true,(346607/1000000)⟩⟩, .regular ⟨.polynomial 41,[183, 9, 155],⟨areaIndex (0,3,5),true,(322429/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[136, 173, 13],⟨areaIndex (3,4,7),false,(577241/1000000)⟩⟩, .regular ⟨.polynomial 43,[91, 10, 157],⟨areaIndex (2,3,8),false,(292833/500000)⟩⟩,
   .regular ⟨.polynomial 44,[38, 163, 26],⟨areaIndex (2,3,8),true,(340917/1000000)⟩⟩, .regular ⟨.polynomial 2,[130, 15, 85],⟨areaIndex (4,7,9),false,(131057/250000)⟩⟩,
   .regular ⟨.polynomial 45,[131, 11, 150],⟨areaIndex (2,8,9),false,(117237/200000)⟩⟩, .regular ⟨.polynomial 46,[166, 87, 27],⟨areaIndex (2,8,9),true,(182523/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(182523/500000)⟩, ⟨areaIndex (2,8,9),false,(117237/200000)⟩, ⟨areaIndex (4,7,9),false,(131057/250000)⟩,
   ⟨areaIndex (2,3,8),true,(340917/1000000)⟩, ⟨areaIndex (2,3,8),false,(292833/500000)⟩, ⟨areaIndex (3,4,7),false,(577241/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(322429/1000000)⟩, ⟨areaIndex (0,1,9),true,(346607/1000000)⟩, ⟨areaIndex (0,1,3),true,(367567/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(716233/1000000)⟩, ⟨areaIndex (1,4,9),true,(705517/1000000)⟩, ⟨areaIndex (1,3,5),true,(7289/10000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 47,[24, 30, 154],⟨areaIndex (3,4,7),true,(328287/1000000)⟩⟩, .regular ⟨.polynomial 49,[155, 153, 29],⟨areaIndex (4,7,9),true,(302329/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[200, 13, 198, 187, 151],⟨areaIndex (1,2,5),true,(51293/500000)⟩⟩, .regular ⟨.polynomial 51,[199, 13, 10, 55, 105],⟨areaIndex (0,1,4),true,(143/1250)⟩⟩,
   .regular ⟨.polynomial 4,[17, 92, 172, 171, 5],⟨areaIndex (2,4,7),true,(74783/500000)⟩⟩, .regular ⟨.polynomial 6,[190, 36, 16, 176, 101],⟨areaIndex (1,3,9),true,(13327/125000)⟩⟩,
   .regular ⟨.polynomial 7,[181, 168, 9, 171, 102],⟨areaIndex (3,4,8),true,(26529/250000)⟩⟩, .regular ⟨.polynomial 8,[3, 162, 196, 17, 151],⟨areaIndex (1,4,5),true,(181/1600)⟩⟩,
   .regular ⟨.polynomial 52,[201, 164, 197, 21, 103],⟨areaIndex (0,4,8),true,(104137/1000000)⟩⟩, .regular ⟨.polynomial 11,[28, 161, 19, 163, 11],⟨areaIndex (1,4,8),true,(164357/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 162, 178, 164, 12],⟨areaIndex (2,4,8),true,(149651/1000000)⟩⟩, .regular ⟨.polynomial 53,[207, 20, 17, 8, 152],⟨areaIndex (0,2,5),true,(20141/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(20141/200000)⟩, ⟨areaIndex (2,4,8),true,(149651/1000000)⟩, ⟨areaIndex (1,4,8),true,(164357/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(104137/1000000)⟩, ⟨areaIndex (1,4,5),true,(181/1600)⟩, ⟨areaIndex (3,4,8),true,(26529/250000)⟩,
   ⟨areaIndex (1,3,9),true,(13327/125000)⟩, ⟨areaIndex (2,4,7),true,(74783/500000)⟩, ⟨areaIndex (0,1,4),true,(143/1250)⟩,
   ⟨areaIndex (1,2,5),true,(51293/500000)⟩, ⟨areaIndex (4,7,9),true,(302329/1000000)⟩, ⟨areaIndex (3,4,7),true,(328287/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 54,[15, 163, 12, 174, 37],⟨areaIndex (3,8,9),true,(5443/40000)⟩⟩, .regular ⟨.polynomial 55,[24, 199, 44, 33, 7, 40, 115],⟨areaIndex (0,3,7),true,(141159/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[43, 199, 181, 25, 29, 193, 36],⟨areaIndex (2,5,7),true,(82323/500000)⟩⟩, .regular ⟨.polynomial 16,[178, 199, 183, 194, 186, 34, 109],⟨areaIndex (1,7,9),true,(3397/31250)⟩⟩,
   .regular ⟨.polynomial 63,[30, 104, 56, 200, 23, 183, 37],⟨areaIndex (0,2,7),true,(60063/500000)⟩⟩, .regular ⟨.polynomial 22,[145, 176, 185, 196, 199, 16, 155],⟨areaIndex (2,3,7),true,(1191/10000)⟩⟩,
   .regular ⟨.polynomial 25,[146, 46, 28, 185, 200, 172, 151],⟨areaIndex (1,7,8),true,(53221/500000)⟩⟩, .regular ⟨.polynomial 57,[212, 170, 208, 19, 7, 171, 114],⟨areaIndex (0,8,9),true,(100271/500000)⟩⟩,
   .regular ⟨.polynomial 64,[28, 168, 162],⟨areaIndex (0,3,4),false,(822851/1000000)⟩⟩, .regular ⟨.polynomial 26,[41, 7, 200],⟨areaIndex (0,1,3),true,(19033/50000)⟩⟩,
   .regular ⟨.polynomial 65,[170, 29, 160],⟨areaIndex (0,4,9),false,(843811/1000000)⟩⟩, .regular ⟨.polynomial 66,[6, 9, 5],⟨areaIndex (0,2,3),true,(76077/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(76077/200000)⟩, ⟨areaIndex (0,4,9),false,(843811/1000000)⟩, ⟨areaIndex (0,1,3),true,(19033/50000)⟩,
   ⟨areaIndex (0,3,4),false,(822851/1000000)⟩, ⟨areaIndex (0,8,9),true,(100271/500000)⟩, ⟨areaIndex (1,7,8),true,(53221/500000)⟩,
   ⟨areaIndex (2,3,7),true,(1191/10000)⟩, ⟨areaIndex (0,2,7),true,(60063/500000)⟩, ⟨areaIndex (1,7,9),true,(3397/31250)⟩,
   ⟨areaIndex (2,5,7),true,(82323/500000)⟩, ⟨areaIndex (0,3,7),true,(141159/1000000)⟩, ⟨areaIndex (3,8,9),true,(5443/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 31,[6, 191, 54],⟨areaIndex (2,3,8),true,(85559/250000)⟩⟩, .regular ⟨.polynomial 59,[20, 158, 113],⟨areaIndex (4,7,9),false,(522451/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 159, 178],⟨areaIndex (2,8,9),false,(585083/1000000)⟩⟩, .regular ⟨.polynomial 34,[20, 57, 181],⟨areaIndex (3,4,7),true,(82313/250000)⟩⟩,
   .regular ⟨.polynomial 60,[190, 15, 179],⟨areaIndex (3,5,9),true,(12883/40000)⟩⟩, .support 67 ⟨areaIndex (4,5,9), areaIndex (4,7,9), areaIndex (4,5,7), (1023/1000)⟩ [184, 3] ⟨areaIndex (4,5,7),true,(136513/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[176, 118, 216, 13, 220, 5, 17],⟨areaIndex (3,7,8),true,(26771/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[177, 119, 217, 14, 47, 46, 182],⟨areaIndex (5,7,8),true,(120879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 25, 23, 222, 218, 191, 30],⟨areaIndex (7,8,9),true,(58329/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[175, 5, 52, 212, 229, 39, 222],⟨areaIndex (0,5,7),true,(3747/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[130, 196, 49, 9, 232, 12, 230],⟨areaIndex (0,1,8),true,(165417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[131, 197, 50, 10, 131],⟨areaIndex (2,5,8),false,(117941/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(117941/250000)⟩, ⟨areaIndex (0,1,8),true,(165417/1000000)⟩, ⟨areaIndex (0,5,7),true,(3747/25000)⟩,
   ⟨areaIndex (7,8,9),true,(58329/500000)⟩, ⟨areaIndex (5,7,8),true,(120879/1000000)⟩, ⟨areaIndex (3,7,8),true,(26771/200000)⟩,
   ⟨areaIndex (4,5,7),true,(136513/1000000)⟩, ⟨areaIndex (3,5,9),true,(12883/40000)⟩, ⟨areaIndex (3,4,7),true,(82313/250000)⟩,
   ⟨areaIndex (2,8,9),false,(585083/1000000)⟩, ⟨areaIndex (4,7,9),false,(522451/1000000)⟩, ⟨areaIndex (2,3,8),true,(85559/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[132, 198, 51, 11, 211, 201],⟨areaIndex (3,4,8),true,(106251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[41, 6, 204, 19, 235, 15, 2],⟨areaIndex (0,1,7),true,(30681/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[42, 7, 205, 20, 172, 50],⟨areaIndex (3,7,9),false,(84447/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[172, 191, 39, 28, 224, 181, 33],⟨areaIndex (1,3,8),false,(600209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[173, 192, 40, 29, 222, 178],⟨areaIndex (1,8,9),false,(123897/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[14, 8, 129, 208, 169, 31, 51],⟨areaIndex (1,4,7),true,(44861/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[15, 9, 130, 209, 31, 210],⟨areaIndex (2,4,7),true,(150141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[48, 197, 12, 6, 49, 232, 9],⟨areaIndex (0,5,8),true,(140433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[49, 198, 13, 7, 53, 166, 29],⟨areaIndex (2,5,8),true,(4717/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[19, 12, 197, 199, 2, 213],⟨areaIndex (2,4,8),true,(150263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,3,9, false⟩,[20, 13, 198, 200, 83, 7],⟨areaIndex (3,8,9),false,(125429/250000)⟩⟩, .regular ⟨.polynomial 37,[28, 15],⟨areaIndex (1,3,5),true,(734171/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(734171/1000000)⟩, ⟨areaIndex (3,8,9),false,(125429/250000)⟩, ⟨areaIndex (2,4,8),true,(150263/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(4717/20000)⟩, ⟨areaIndex (0,5,8),true,(140433/1000000)⟩, ⟨areaIndex (2,4,7),true,(150141/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(44861/200000)⟩, ⟨areaIndex (1,8,9),false,(123897/200000)⟩, ⟨areaIndex (1,3,8),false,(600209/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(84447/200000)⟩, ⟨areaIndex (0,1,7),true,(30681/200000)⟩, ⟨areaIndex (3,4,8),true,(106251/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[29, 202],⟨areaIndex (1,4,9),true,(176573/250000)⟩⟩, .regular ⟨.polynomial 39,[216, 17],⟨areaIndex (2,3,5),true,(720729/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[12, 36, 229],⟨areaIndex (0,1,3),true,(96891/250000)⟩⟩, .regular ⟨.polynomial 40,[13, 237, 35],⟨areaIndex (0,1,9),true,(355109/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[242, 8, 214],⟨areaIndex (0,3,5),true,(326433/1000000)⟩⟩, .regular ⟨.polynomial 42,[195, 232, 11],⟨areaIndex (3,4,7),false,(14347/25000)⟩⟩,
   .regular ⟨.polynomial 68,[233, 35, 23],⟨areaIndex (1,3,8),true,(333297/1000000)⟩⟩, .regular ⟨.polynomial 43,[151, 10, 217],⟨areaIndex (2,3,8),false,(11563/20000)⟩⟩,
   .regular ⟨.polynomial 44,[38, 223, 25],⟨areaIndex (2,3,8),true,(69191/200000)⟩⟩, .regular ⟨.polynomial 2,[190, 14, 145],⟨areaIndex (4,7,9),false,(130469/250000)⟩⟩,
   .regular ⟨.polynomial 45,[191, 12, 210],⟨areaIndex (2,8,9),false,(584471/1000000)⟩⟩, .regular ⟨.polynomial 46,[226, 147, 26],⟨areaIndex (2,8,9),true,(2923/8000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(2923/8000)⟩, ⟨areaIndex (2,8,9),false,(584471/1000000)⟩, ⟨areaIndex (4,7,9),false,(130469/250000)⟩,
   ⟨areaIndex (2,3,8),true,(69191/200000)⟩, ⟨areaIndex (2,3,8),false,(11563/20000)⟩, ⟨areaIndex (1,3,8),true,(333297/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(14347/25000)⟩, ⟨areaIndex (0,3,5),true,(326433/1000000)⟩, ⟨areaIndex (0,1,9),true,(355109/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(96891/250000)⟩, ⟨areaIndex (2,3,5),true,(720729/1000000)⟩, ⟨areaIndex (1,4,9),true,(176573/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 47,[23, 29, 214],⟨areaIndex (3,4,7),true,(166553/500000)⟩⟩, .regular ⟨.polynomial 49,[215, 213, 28],⟨areaIndex (4,7,9),true,(151329/500000)⟩⟩,
   .regular ⟨.polynomial 50,[260, 14, 258, 247, 211],⟨areaIndex (1,2,5),true,(25811/250000)⟩⟩, .regular ⟨.polynomial 51,[259, 14, 11, 55, 165],⟨areaIndex (0,1,4),true,(23229/200000)⟩⟩,
   .regular ⟨.polynomial 4,[18, 152, 232, 231, 5],⟨areaIndex (2,4,7),true,(150461/1000000)⟩⟩, .regular ⟨.polynomial 6,[250, 36, 17, 236, 161],⟨areaIndex (1,3,9),true,(108303/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[241, 228, 9, 231, 162],⟨areaIndex (3,4,8),true,(13329/125000)⟩⟩, .regular ⟨.polynomial 8,[3, 222, 256, 18, 44],⟨areaIndex (1,4,5),true,(23249/200000)⟩⟩,
   .regular ⟨.polynomial 9,[261, 223, 257, 236, 45],⟨areaIndex (2,4,5),true,(28133/200000)⟩⟩, .regular ⟨.polynomial 69,[207, 164, 1, 237, 224],⟨areaIndex (1,2,4),false,(27531/40000)⟩⟩,
   .regular ⟨.polynomial 11,[28, 222, 21, 224, 12],⟨areaIndex (1,4,8),true,(33167/200000)⟩⟩, .regular ⟨.polynomial 12,[6, 223, 239, 225, 13],⟨areaIndex (2,4,8),true,(30097/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(30097/200000)⟩, ⟨areaIndex (1,4,8),true,(33167/200000)⟩, ⟨areaIndex (1,2,4),false,(27531/40000)⟩,
   ⟨areaIndex (2,4,5),true,(28133/200000)⟩, ⟨areaIndex (1,4,5),true,(23249/200000)⟩, ⟨areaIndex (3,4,8),true,(13329/125000)⟩,
   ⟨areaIndex (1,3,9),true,(108303/1000000)⟩, ⟨areaIndex (2,4,7),true,(150461/1000000)⟩, ⟨areaIndex (0,1,4),true,(23229/200000)⟩,
   ⟨areaIndex (1,2,5),true,(25811/250000)⟩, ⟨areaIndex (4,7,9),true,(151329/500000)⟩, ⟨areaIndex (3,4,7),true,(166553/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 53,[268, 22, 19, 9, 213],⟨areaIndex (0,2,5),true,(101759/1000000)⟩⟩, .regular ⟨.polynomial 54,[16, 224, 13, 235, 37],⟨areaIndex (3,8,9),true,(70113/500000)⟩⟩,
   .regular ⟨.polynomial 55,[26, 260, 45, 36, 8, 40, 176],⟨areaIndex (0,3,7),true,(146933/1000000)⟩⟩, .regular ⟨.polynomial 62,[43, 260, 242, 27, 30, 254, 35],⟨areaIndex (2,5,7),true,(16903/100000)⟩⟩,
   .regular ⟨.polynomial 16,[239, 260, 244, 255, 247, 34, 170],⟨areaIndex (1,7,9),true,(54533/500000)⟩⟩, .regular ⟨.polynomial 63,[42, 165, 57, 261, 25, 244, 36],⟨areaIndex (0,2,7),true,(124997/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[206, 237, 246, 257, 260, 17, 216],⟨areaIndex (2,3,7),true,(119603/1000000)⟩⟩, .regular ⟨.polynomial 23,[31, 233, 241, 37, 24, 49, 25],⟨areaIndex (1,5,8),true,(234609/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[56, 236, 27, 8, 7, 13, 176],⟨areaIndex (0,4,8),true,(52563/500000)⟩⟩, .regular ⟨.polynomial 25,[209, 48, 32, 248, 263, 235, 214],⟨areaIndex (1,7,8),true,(106577/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[275, 233, 271, 22, 9, 234, 177],⟨areaIndex (0,8,9),true,(100481/500000)⟩⟩, .regular ⟨.polynomial 64,[32, 231, 225],⟨areaIndex (0,3,4),false,(401427/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(401427/500000)⟩, ⟨areaIndex (0,8,9),true,(100481/500000)⟩, ⟨areaIndex (1,7,8),true,(106577/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(52563/500000)⟩, ⟨areaIndex (1,5,8),true,(234609/1000000)⟩, ⟨areaIndex (2,3,7),true,(119603/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(124997/1000000)⟩, ⟨areaIndex (1,7,9),true,(54533/500000)⟩, ⟨areaIndex (2,5,7),true,(16903/100000)⟩,
   ⟨areaIndex (0,3,7),true,(146933/1000000)⟩, ⟨areaIndex (3,8,9),true,(70113/500000)⟩, ⟨areaIndex (0,2,5),true,(101759/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 26,[46, 9, 263],⟨areaIndex (0,1,3),true,(196669/500000)⟩⟩, .regular ⟨.polynomial 65,[233, 33, 223],⟨areaIndex (0,4,9),false,(835309/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[8, 11, 7],⟨areaIndex (0,2,3),true,(391533/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 254, 56],⟨areaIndex (2,3,8),true,(173229/500000)⟩⟩,
   .regular ⟨.polynomial 59,[23, 221, 176],⟨areaIndex (4,7,9),false,(130389/250000)⟩⟩, .regular ⟨.polynomial 32,[17, 222, 241],⟨areaIndex (2,8,9),false,(584249/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[23, 59, 244],⟨areaIndex (3,4,7),true,(333487/1000000)⟩⟩, .regular ⟨.polynomial 60,[253, 17, 242],⟨areaIndex (3,5,9),true,(163113/500000)⟩⟩,
   .regular ⟨.polynomial 35,[42],⟨areaIndex (3,4,5),false,(279271/1000000)⟩⟩, .regular ⟨.polynomial 36,[24],⟨areaIndex (2,3,4),false,(171867/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[240, 182, 280, 16, 284, 6, 20],⟨areaIndex (3,7,8),true,(13547/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[241, 183, 281, 17, 51, 50, 246],⟨areaIndex (5,7,8),true,(24557/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(24557/200000)⟩, ⟨areaIndex (3,7,8),true,(13547/100000)⟩, ⟨areaIndex (2,3,4),false,(171867/200000)⟩,
   ⟨areaIndex (3,4,5),false,(279271/1000000)⟩, ⟨areaIndex (3,5,9),true,(163113/500000)⟩, ⟨areaIndex (3,4,7),true,(333487/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(584249/1000000)⟩, ⟨areaIndex (4,7,9),false,(130389/250000)⟩, ⟨areaIndex (2,3,8),true,(173229/500000)⟩,
   ⟨areaIndex (0,2,3),true,(391533/1000000)⟩, ⟨areaIndex (0,4,9),false,(835309/1000000)⟩, ⟨areaIndex (0,1,3),true,(196669/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[12, 29, 15, 286, 282, 255, 34],⟨areaIndex (7,8,9),true,(58643/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[239, 6, 55, 276, 293, 44, 286],⟨areaIndex (0,5,7),true,(151753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[194, 260, 53, 10, 296, 13, 294],⟨areaIndex (0,1,8),true,(171097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[195, 261, 54, 11, 195],⟨areaIndex (2,5,8),false,(233771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[196, 262, 55, 12, 275, 265],⟨areaIndex (3,4,8),true,(26671/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[45, 6, 268, 22, 299, 16, 2],⟨areaIndex (0,1,7),true,(157467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[46, 7, 269, 23, 39, 54, 22],⟨areaIndex (1,5,7),true,(231909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[47, 8, 270, 24, 237, 56],⟨areaIndex (3,7,9),false,(419213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,2, true⟩,[237, 42, 192, 39, 34, 247],⟨areaIndex (1,2,7),false,(104533/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[238, 257, 45, 33, 290, 247, 39],⟨areaIndex (1,3,8),false,(598897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[239, 258, 46, 34, 288, 244],⟨areaIndex (1,8,9),false,(618587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[17, 10, 195, 274, 235, 36, 58],⟨areaIndex (1,4,7),true,(56243/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(56243/250000)⟩, ⟨areaIndex (1,8,9),false,(618587/1000000)⟩, ⟨areaIndex (1,3,8),false,(598897/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(104533/250000)⟩, ⟨areaIndex (3,7,9),false,(419213/1000000)⟩, ⟨areaIndex (1,5,7),true,(231909/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(157467/1000000)⟩, ⟨areaIndex (3,4,8),true,(26671/250000)⟩, ⟨areaIndex (2,5,8),false,(233771/500000)⟩,
   ⟨areaIndex (0,1,8),true,(171097/1000000)⟩, ⟨areaIndex (0,5,7),true,(151753/1000000)⟩, ⟨areaIndex (7,8,9),true,(58643/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[18, 11, 196, 275, 36, 276],⟨areaIndex (2,4,7),true,(75289/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[55, 263, 14, 8, 56, 298, 11],⟨areaIndex (0,5,8),true,(141751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[56, 264, 15, 9, 62, 42, 7],⟨areaIndex (1,5,8),true,(59471/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[57, 265, 16, 10, 61, 42, 35],⟨areaIndex (2,5,8),true,(11997/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[23, 15, 264, 266, 3, 280],⟨areaIndex (2,4,8),true,(75299/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,3,9, false⟩,[24, 16, 265, 267, 150, 9],⟨areaIndex (3,8,9),false,(500901/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[32, 18],⟨areaIndex (1,3,5),true,(184053/250000)⟩⟩, .regular ⟨.polynomial 38,[33, 269],⟨areaIndex (1,4,9),true,(706427/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[283, 20],⟨areaIndex (2,3,5),true,(144527/200000)⟩⟩, .regular ⟨.polynomial 61,[15, 42, 296],⟨areaIndex (0,1,3),true,(1987/5000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 304, 41],⟨areaIndex (0,1,9),true,(359533/1000000)⟩⟩, .regular ⟨.polynomial 41,[309, 9, 281],⟨areaIndex (0,3,5),true,(327751/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(327751/1000000)⟩, ⟨areaIndex (0,1,9),true,(359533/1000000)⟩, ⟨areaIndex (0,1,3),true,(1987/5000)⟩,
   ⟨areaIndex (2,3,5),true,(144527/200000)⟩, ⟨areaIndex (1,4,9),true,(706427/1000000)⟩, ⟨areaIndex (1,3,5),true,(184053/250000)⟩,
   ⟨areaIndex (3,8,9),false,(500901/1000000)⟩, ⟨areaIndex (2,4,8),true,(75299/500000)⟩, ⟨areaIndex (2,5,8),true,(11997/50000)⟩,
   ⟨areaIndex (1,5,8),true,(59471/250000)⟩, ⟨areaIndex (0,5,8),true,(141751/1000000)⟩, ⟨areaIndex (2,4,7),true,(75289/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 42,[262, 299, 12],⟨areaIndex (3,4,7),false,(573213/1000000)⟩⟩, .regular ⟨.polynomial 43,[217, 9, 283],⟨areaIndex (2,3,8),false,(28703/50000)⟩⟩,
   .regular ⟨.polynomial 44,[43, 289, 27],⟨areaIndex (2,3,8),true,(348073/1000000)⟩⟩, .regular ⟨.polynomial 44,[1, 290, 28],⟨areaIndex (2,3,7),false,(34559/100000)⟩⟩,
   .regular ⟨.polynomial 2,[257, 15, 212],⟨areaIndex (4,7,9),false,(521439/1000000)⟩⟩, .regular ⟨.polynomial 45,[258, 12, 277],⟨areaIndex (2,8,9),false,(73017/125000)⟩⟩,
   .regular ⟨.polynomial 46,[293, 214, 29],⟨areaIndex (2,8,9),true,(366003/1000000)⟩⟩, .regular ⟨.polynomial 47,[26, 32, 281],⟨areaIndex (3,4,7),true,(167577/500000)⟩⟩,
   .regular ⟨.polynomial 49,[282, 280, 31],⟨areaIndex (4,7,9),true,(151643/500000)⟩⟩, .regular ⟨.polynomial 50,[327, 14, 325, 314, 278],⟨areaIndex (1,2,5),true,(103499/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[326, 14, 11, 62, 232],⟨areaIndex (0,1,4),true,(58969/500000)⟩⟩, .regular ⟨.polynomial 4,[18, 219, 299, 298, 5],⟨areaIndex (2,4,7),true,(150637/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(150637/1000000)⟩, ⟨areaIndex (0,1,4),true,(58969/500000)⟩, ⟨areaIndex (1,2,5),true,(103499/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(151643/500000)⟩, ⟨areaIndex (3,4,7),true,(167577/500000)⟩, ⟨areaIndex (2,8,9),true,(366003/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(73017/125000)⟩, ⟨areaIndex (4,7,9),false,(521439/1000000)⟩, ⟨areaIndex (2,3,7),false,(34559/100000)⟩,
   ⟨areaIndex (2,3,8),true,(348073/1000000)⟩, ⟨areaIndex (2,3,8),false,(28703/50000)⟩, ⟨areaIndex (3,4,7),false,(573213/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 6,[317, 40, 17, 303, 228],⟨areaIndex (1,3,9),true,(108937/1000000)⟩⟩, .regular ⟨.polynomial 7,[308, 295, 10, 298, 229],⟨areaIndex (3,4,8),true,(106849/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[309, 42, 268, 41, 230],⟨areaIndex (3,4,9),true,(97497/1000000)⟩⟩, .regular ⟨.polynomial 8,[4, 290, 324, 19, 49],⟨areaIndex (1,4,5),true,(118043/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[329, 291, 325, 304, 50],⟨areaIndex (2,4,5),true,(142097/1000000)⟩⟩, .regular ⟨.polynomial 69,[275, 232, 1, 305, 292],⟨areaIndex (1,2,4),false,(683803/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[30, 290, 22, 292, 13],⟨areaIndex (1,4,8),true,(166117/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 291, 307, 293, 14],⟨areaIndex (2,4,8),true,(150643/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[336, 23, 20, 10, 281],⟨areaIndex (0,2,5),true,(1277/12500)⟩⟩, .regular ⟨.polynomial 54,[18, 292, 14, 303, 41],⟨areaIndex (3,8,9),true,(71019/500000)⟩⟩,
   .regular ⟨.polynomial 55,[27, 328, 50, 40, 9, 44, 244],⟨areaIndex (0,3,7),true,(74811/500000)⟩⟩, .regular ⟨.polynomial 62,[47, 328, 310, 28, 31, 322, 37],⟨areaIndex (2,5,7),true,(21331/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(21331/125000)⟩, ⟨areaIndex (0,3,7),true,(74811/500000)⟩, ⟨areaIndex (3,8,9),true,(71019/500000)⟩,
   ⟨areaIndex (0,2,5),true,(1277/12500)⟩, ⟨areaIndex (2,4,8),true,(150643/1000000)⟩, ⟨areaIndex (1,4,8),true,(166117/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(683803/1000000)⟩, ⟨areaIndex (2,4,5),true,(142097/1000000)⟩, ⟨areaIndex (1,4,5),true,(118043/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(97497/1000000)⟩, ⟨areaIndex (3,4,8),true,(106849/1000000)⟩, ⟨areaIndex (1,3,9),true,(108937/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 16,[9, 328, 312, 323, 315, 36, 50],⟨areaIndex (1,7,9),true,(22001/200000)⟩⟩, .regular ⟨.polynomial 63,[46, 233, 62, 329, 26, 312, 38],⟨areaIndex (0,2,7),true,(15917/125000)⟩⟩,
   .regular ⟨.polynomial 22,[274, 305, 314, 325, 328, 18, 284],⟨areaIndex (2,3,7),true,(119817/1000000)⟩⟩, .regular ⟨.polynomial 70,[60, 303, 27, 7, 6, 13, 243],⟨areaIndex (0,4,8),true,(106617/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[276, 51, 32, 315, 330, 302, 281],⟨areaIndex (1,7,8),true,(53341/500000)⟩⟩, .regular ⟨.polynomial 57,[342, 300, 338, 22, 8, 301, 244],⟨areaIndex (0,8,9),true,(8051/40000)⟩⟩,
   .regular ⟨.polynomial 64,[32, 298, 292],⟨areaIndex (0,3,4),false,(396509/500000)⟩⟩, .regular ⟨.polynomial 26,[49, 8, 330],⟨areaIndex (0,1,3),true,(400089/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[300, 33, 290],⟨areaIndex (0,4,9),false,(166177/200000)⟩⟩, .regular ⟨.polynomial 66,[7, 10, 6],⟨areaIndex (0,2,3),true,(15871/40000)⟩⟩,
   .regular ⟨.polynomial 72,[49, 333, 30],⟨areaIndex (1,2,3),false,(335361/500000)⟩⟩, .regular ⟨.polynomial 30,[61, 289, 323],⟨areaIndex (3,4,9),false,(329687/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(329687/500000)⟩, ⟨areaIndex (1,2,3),false,(335361/500000)⟩, ⟨areaIndex (0,2,3),true,(15871/40000)⟩,
   ⟨areaIndex (0,4,9),false,(166177/200000)⟩, ⟨areaIndex (0,1,3),true,(400089/1000000)⟩, ⟨areaIndex (0,3,4),false,(396509/500000)⟩,
   ⟨areaIndex (0,8,9),true,(8051/40000)⟩, ⟨areaIndex (1,7,8),true,(53341/500000)⟩, ⟨areaIndex (0,4,8),true,(106617/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(119817/1000000)⟩, ⟨areaIndex (0,2,7),true,(15917/125000)⟩, ⟨areaIndex (1,7,9),true,(22001/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 31,[9, 323, 61],⟨areaIndex (2,3,8),true,(348287/1000000)⟩⟩, .regular ⟨.polynomial 59,[25, 290, 245],⟨areaIndex (4,7,9),false,(26069/50000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 291, 310],⟨areaIndex (2,8,9),false,(584091/1000000)⟩⟩, .regular ⟨.polynomial 34,[25, 64, 313],⟨areaIndex (3,4,7),true,(335319/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[322, 18, 311],⟨areaIndex (3,5,9),true,(164019/500000)⟩⟩, .regular ⟨.polynomial 35,[44],⟨areaIndex (3,4,5),false,(55473/200000)⟩⟩,
   .regular ⟨.polynomial 36,[25],⟨areaIndex (2,3,4),false,(857903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[309, 251, 349, 17, 353, 6, 21],⟨areaIndex (3,7,8),true,(136207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[310, 252, 350, 18, 54, 52, 315],⟨areaIndex (5,7,8),true,(123629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[14, 31, 17, 355, 351, 324, 36],⟨areaIndex (7,8,9),true,(5883/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[308, 6, 58, 345, 362, 46, 355],⟨areaIndex (0,5,7),true,(7613/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[4, 7, 35, 20, 12, 29],⟨areaIndex (1,2,7),false,(103559/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(103559/250000)⟩, ⟨areaIndex (0,5,7),true,(7613/50000)⟩, ⟨areaIndex (7,8,9),true,(5883/50000)⟩,
   ⟨areaIndex (5,7,8),true,(123629/1000000)⟩, ⟨areaIndex (3,7,8),true,(136207/1000000)⟩, ⟨areaIndex (2,3,4),false,(857903/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(55473/200000)⟩, ⟨areaIndex (3,5,9),true,(164019/500000)⟩, ⟨areaIndex (3,4,7),true,(335319/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(584091/1000000)⟩, ⟨areaIndex (4,7,9),false,(26069/50000)⟩, ⟨areaIndex (2,3,8),true,(348287/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[264, 330, 56, 11, 366, 16, 364],⟨areaIndex (0,1,8),true,(87119/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[265, 331, 57, 12, 265],⟨areaIndex (2,5,8),false,(465713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[266, 332, 58, 13, 345, 335],⟨areaIndex (3,4,8),true,(106871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[49, 7, 338, 24, 369, 19, 2],⟨areaIndex (0,1,7),true,(31941/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[50, 8, 339, 25, 42, 57, 61],⟨areaIndex (1,5,7),true,(234049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[51, 9, 340, 26, 307, 59],⟨areaIndex (3,7,9),false,(669/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[307, 326, 47, 34, 359, 316, 41],⟨areaIndex (1,3,8),false,(598591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[308, 327, 48, 35, 357, 313],⟨areaIndex (1,8,9),false,(618417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[17, 10, 264, 343, 304, 37, 60],⟨areaIndex (1,4,7),true,(112549/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[18, 11, 265, 344, 37, 345],⟨areaIndex (2,4,7),true,(7533/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[57, 332, 14, 7, 58, 367, 11],⟨areaIndex (0,5,8),true,(28427/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[58, 333, 15, 8, 64, 43, 6],⟨areaIndex (1,5,8),true,(47993/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(47993/200000)⟩, ⟨areaIndex (0,5,8),true,(28427/200000)⟩, ⟨areaIndex (2,4,7),true,(7533/50000)⟩,
   ⟨areaIndex (1,4,7),true,(112549/500000)⟩, ⟨areaIndex (1,8,9),false,(618417/1000000)⟩, ⟨areaIndex (1,3,8),false,(598591/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(669/1600)⟩, ⟨areaIndex (1,5,7),true,(234049/1000000)⟩, ⟨areaIndex (0,1,7),true,(31941/200000)⟩,
   ⟨areaIndex (3,4,8),true,(106871/1000000)⟩, ⟨areaIndex (2,5,8),false,(465713/1000000)⟩, ⟨areaIndex (0,1,8),true,(87119/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[59, 334, 16, 9, 63, 43, 36],⟨areaIndex (2,5,8),true,(30201/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[23, 15, 333, 335, 3, 349],⟨areaIndex (2,4,8),true,(18833/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,3,9, false⟩,[24, 16, 334, 336, 26, 8],⟨areaIndex (3,8,9),false,(62341/125000)⟩⟩, .regular ⟨.polynomial 37,[34, 18],⟨areaIndex (1,3,5),true,(737161/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[35, 338],⟨areaIndex (1,4,9),true,(176633/250000)⟩⟩, .regular ⟨.polynomial 39,[352, 20],⟨areaIndex (2,3,5),true,(723479/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 43, 365],⟨areaIndex (0,1,3),true,(402327/1000000)⟩⟩, .regular ⟨.polynomial 40,[15, 373, 42],⟨areaIndex (0,1,9),true,(36271/100000)⟩⟩,
   .regular ⟨.polynomial 41,[378, 9, 350],⟨areaIndex (0,3,5),true,(65627/200000)⟩⟩, .regular ⟨.polynomial 42,[331, 368, 12],⟨areaIndex (3,4,7),false,(573087/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[286, 9, 352],⟨areaIndex (2,3,8),false,(71549/125000)⟩⟩, .regular ⟨.polynomial 44,[44, 358, 27],⟨areaIndex (2,3,8),true,(10907/31250)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(10907/31250)⟩, ⟨areaIndex (2,3,8),false,(71549/125000)⟩, ⟨areaIndex (3,4,7),false,(573087/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(65627/200000)⟩, ⟨areaIndex (0,1,9),true,(36271/100000)⟩, ⟨areaIndex (0,1,3),true,(402327/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(723479/1000000)⟩, ⟨areaIndex (1,4,9),true,(176633/250000)⟩, ⟨areaIndex (1,3,5),true,(737161/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(62341/125000)⟩, ⟨areaIndex (2,4,8),true,(18833/125000)⟩, ⟨areaIndex (2,5,8),true,(30201/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 44,[1, 359, 28],⟨areaIndex (2,3,7),false,(68637/200000)⟩⟩, .regular ⟨.polynomial 2,[326, 15, 281],⟨areaIndex (4,7,9),false,(521357/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[327, 12, 346],⟨areaIndex (2,8,9),false,(58407/100000)⟩⟩, .regular ⟨.polynomial 46,[362, 283, 29],⟨areaIndex (2,8,9),true,(366377/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[25, 32, 350],⟨areaIndex (3,4,7),true,(168039/500000)⟩⟩, .regular ⟨.polynomial 49,[351, 349, 31],⟨areaIndex (4,7,9),true,(15183/50000)⟩⟩,
   .regular ⟨.polynomial 50,[396, 14, 394, 383, 347],⟨areaIndex (1,2,5),true,(103617/1000000)⟩⟩, .regular ⟨.polynomial 51,[395, 14, 11, 63, 301],⟨areaIndex (0,1,4),true,(11907/100000)⟩⟩,
   .regular ⟨.polynomial 4,[18, 288, 368, 367, 5],⟨areaIndex (2,4,7),true,(150671/1000000)⟩⟩, .regular ⟨.polynomial 6,[386, 40, 17, 372, 297],⟨areaIndex (1,3,9),true,(109221/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[377, 364, 10, 367, 298],⟨areaIndex (3,4,8),true,(106947/1000000)⟩⟩, .regular ⟨.polynomial 71,[378, 42, 337, 41, 299],⟨areaIndex (3,4,9),true,(49961/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(49961/500000)⟩, ⟨areaIndex (3,4,8),true,(106947/1000000)⟩, ⟨areaIndex (1,3,9),true,(109221/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(150671/1000000)⟩, ⟨areaIndex (0,1,4),true,(11907/100000)⟩, ⟨areaIndex (1,2,5),true,(103617/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(15183/50000)⟩, ⟨areaIndex (3,4,7),true,(168039/500000)⟩, ⟨areaIndex (2,8,9),true,(366377/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(58407/100000)⟩, ⟨areaIndex (4,7,9),false,(521357/1000000)⟩, ⟨areaIndex (2,3,7),false,(68637/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 8,[4, 359, 393, 19, 51],⟨areaIndex (1,4,5),true,(119063/1000000)⟩⟩, .regular ⟨.polynomial 9,[398, 360, 394, 373, 52],⟨areaIndex (2,4,5),true,(142853/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[344, 301, 1, 374, 361],⟨areaIndex (1,2,4),false,(136253/200000)⟩⟩, .regular ⟨.polynomial 11,[30, 359, 22, 361, 13],⟨areaIndex (1,4,8),true,(20773/125000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 360, 376, 362, 14],⟨areaIndex (2,4,8),true,(9417/62500)⟩⟩, .regular ⟨.polynomial 53,[405, 23, 20, 10, 350],⟨areaIndex (0,2,5),true,(102319/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 361, 14, 372, 40],⟨areaIndex (3,8,9),true,(142861/1000000)⟩⟩, .regular ⟨.polynomial 55,[27, 397, 50, 39, 9, 44, 313],⟨areaIndex (0,3,7),true,(75473/500000)⟩⟩,
   .regular ⟨.polynomial 62,[47, 397, 379, 28, 31, 391, 37],⟨areaIndex (2,5,7),true,(171273/1000000)⟩⟩, .regular ⟨.polynomial 16,[9, 397, 381, 392, 384, 36, 50],⟨areaIndex (1,7,9),true,(22093/200000)⟩⟩,
   .regular ⟨.polynomial 63,[45, 302, 64, 398, 26, 381, 38],⟨areaIndex (0,2,7),true,(128687/1000000)⟩⟩, .regular ⟨.polynomial 22,[343, 374, 383, 394, 397, 18, 353],⟨areaIndex (2,3,7),true,(119913/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(119913/1000000)⟩, ⟨areaIndex (0,2,7),true,(128687/1000000)⟩, ⟨areaIndex (1,7,9),true,(22093/200000)⟩,
   ⟨areaIndex (2,5,7),true,(171273/1000000)⟩, ⟨areaIndex (0,3,7),true,(75473/500000)⟩, ⟨areaIndex (3,8,9),true,(142861/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(102319/1000000)⟩, ⟨areaIndex (2,4,8),true,(9417/62500)⟩, ⟨areaIndex (1,4,8),true,(20773/125000)⟩,
   ⟨areaIndex (1,2,4),false,(136253/200000)⟩, ⟨areaIndex (2,4,5),true,(142853/1000000)⟩, ⟨areaIndex (1,4,5),true,(119063/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 70,[62, 372, 27, 7, 6, 13, 312],⟨areaIndex (0,4,8),true,(53629/500000)⟩⟩, .regular ⟨.polynomial 25,[345, 51, 32, 384, 399, 371, 350],⟨areaIndex (1,7,8),true,(26687/250000)⟩⟩,
   .regular ⟨.polynomial 57,[411, 369, 407, 22, 8, 370, 313],⟨areaIndex (0,8,9),true,(201437/1000000)⟩⟩, .regular ⟨.polynomial 64,[32, 367, 361],⟨areaIndex (0,3,4),false,(788091/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[48, 8, 399],⟨areaIndex (0,1,3),true,(403651/1000000)⟩⟩, .regular ⟨.polynomial 65,[369, 33, 359],⟨areaIndex (0,4,9),false,(206927/250000)⟩⟩,
   .regular ⟨.polynomial 66,[7, 10, 6],⟨areaIndex (0,2,3),true,(199773/500000)⟩⟩, .regular ⟨.polynomial 72,[55, 402, 30],⟨areaIndex (1,2,3),false,(664421/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[403, 6, 60],⟨areaIndex (1,3,8),true,(67191/200000)⟩⟩, .regular ⟨.polynomial 30,[62, 359, 393],⟨areaIndex (3,4,9),false,(328971/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 393, 62],⟨areaIndex (2,3,8),true,(1091/3125)⟩⟩, .regular ⟨.polynomial 59,[26, 360, 315],⟨areaIndex (4,7,9),false,(260673/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(260673/500000)⟩, ⟨areaIndex (2,3,8),true,(1091/3125)⟩, ⟨areaIndex (3,4,9),false,(328971/500000)⟩,
   ⟨areaIndex (1,3,8),true,(67191/200000)⟩, ⟨areaIndex (1,2,3),false,(664421/1000000)⟩, ⟨areaIndex (0,2,3),true,(199773/500000)⟩,
   ⟨areaIndex (0,4,9),false,(206927/250000)⟩, ⟨areaIndex (0,1,3),true,(403651/1000000)⟩, ⟨areaIndex (0,3,4),false,(788091/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(201437/1000000)⟩, ⟨areaIndex (1,7,8),true,(26687/250000)⟩, ⟨areaIndex (0,4,8),true,(53629/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 32,[19, 361, 380],⟨areaIndex (2,8,9),false,(292031/500000)⟩⟩, .regular ⟨.polynomial 34,[26, 65, 383],⟨areaIndex (3,4,7),true,(168077/500000)⟩⟩,
   .regular ⟨.polynomial 60,[392, 19, 381],⟨areaIndex (3,5,9),true,(328861/1000000)⟩⟩, .regular ⟨.polynomial 35,[45],⟨areaIndex (3,4,5),false,(276521/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[26],⟨areaIndex (2,3,4),false,(857147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[380, 19, 419, 61, 423, 8, 22],⟨areaIndex (3,7,8),true,(27321/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[380, 322, 420, 19, 55, 53, 385],⟨areaIndex (5,7,8),true,(123939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[15, 32, 18, 425, 421, 394, 37],⟨areaIndex (7,8,9),true,(117859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[378, 6, 59, 415, 432, 47, 425],⟨areaIndex (0,5,7),true,(152391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[4, 7, 36, 21, 13, 30],⟨areaIndex (1,2,7),false,(51391/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[334, 400, 57, 11, 436, 17, 434],⟨areaIndex (0,1,8),true,(175751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[335, 401, 58, 12, 335],⟨areaIndex (2,5,8),false,(5811/12500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(5811/12500)⟩, ⟨areaIndex (0,1,8),true,(175751/1000000)⟩, ⟨areaIndex (1,2,7),false,(51391/125000)⟩,
   ⟨areaIndex (0,5,7),true,(152391/1000000)⟩, ⟨areaIndex (7,8,9),true,(117859/1000000)⟩, ⟨areaIndex (5,7,8),true,(123939/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(27321/200000)⟩, ⟨areaIndex (2,3,4),false,(857147/1000000)⟩, ⟨areaIndex (3,4,5),false,(276521/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(328861/1000000)⟩, ⟨areaIndex (3,4,7),true,(168077/500000)⟩, ⟨areaIndex (2,8,9),false,(292031/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[336, 402, 59, 13, 415, 405],⟨areaIndex (3,4,8),true,(106957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[50, 7, 408, 25, 439, 20, 2],⟨areaIndex (0,1,7),true,(160809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[51, 8, 409, 26, 43, 58, 62],⟨areaIndex (1,5,7),true,(58779/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[52, 9, 410, 27, 377, 60],⟨areaIndex (3,7,9),false,(208289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[377, 396, 48, 35, 429, 386, 42],⟨areaIndex (1,3,8),false,(74813/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[378, 397, 49, 36, 427, 383],⟨areaIndex (1,8,9),false,(123677/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[17, 10, 334, 413, 374, 38, 61],⟨areaIndex (1,4,7),true,(112569/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[18, 11, 335, 414, 38, 415],⟨areaIndex (2,4,7),true,(37669/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[58, 402, 14, 7, 59, 437, 11],⟨areaIndex (0,5,8),true,(142241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[59, 403, 15, 8, 65, 44, 6],⟨areaIndex (1,5,8),true,(120513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[60, 404, 16, 9, 64, 44, 37],⟨areaIndex (2,5,8),true,(12119/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[23, 15, 403, 405, 3, 419],⟨areaIndex (2,4,8),true,(150677/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(150677/1000000)⟩, ⟨areaIndex (2,5,8),true,(12119/50000)⟩, ⟨areaIndex (1,5,8),true,(120513/500000)⟩,
   ⟨areaIndex (0,5,8),true,(142241/1000000)⟩, ⟨areaIndex (2,4,7),true,(37669/250000)⟩, ⟨areaIndex (1,4,7),true,(112569/500000)⟩,
   ⟨areaIndex (1,8,9),false,(123677/200000)⟩, ⟨areaIndex (1,3,8),false,(74813/125000)⟩, ⟨areaIndex (3,7,9),false,(208289/500000)⟩,
   ⟨areaIndex (1,5,7),true,(58779/250000)⟩, ⟨areaIndex (0,1,7),true,(160809/1000000)⟩, ⟨areaIndex (3,4,8),true,(106957/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,3,9, false⟩,[24, 16, 404, 406, 26, 8],⟨areaIndex (3,8,9),false,(6219/12500)⟩⟩, .regular ⟨.polynomial 37,[35, 18],⟨areaIndex (1,3,5),true,(737537/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[36, 408],⟨areaIndex (1,4,9),true,(353299/500000)⟩⟩, .regular ⟨.polynomial 39,[422, 20],⟨areaIndex (2,3,5),true,(723789/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 44, 435],⟨areaIndex (0,1,3),true,(80951/200000)⟩⟩, .regular ⟨.polynomial 40,[15, 443, 43],⟨areaIndex (0,1,9),true,(182137/500000)⟩⟩,
   .regular ⟨.polynomial 41,[448, 9, 420],⟨areaIndex (0,3,5),true,(328241/1000000)⟩⟩, .regular ⟨.polynomial 42,[401, 438, 12],⟨areaIndex (3,4,7),false,(573047/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[356, 9, 422],⟨areaIndex (2,3,8),false,(28581/50000)⟩⟩, .regular ⟨.polynomial 44,[45, 428, 27],⟨areaIndex (2,3,8),true,(174759/500000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 429, 28],⟨areaIndex (2,3,7),false,(68403/200000)⟩⟩, .regular ⟨.polynomial 2,[396, 15, 351],⟨areaIndex (4,7,9),false,(521341/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(521341/1000000)⟩, ⟨areaIndex (2,3,7),false,(68403/200000)⟩, ⟨areaIndex (2,3,8),true,(174759/500000)⟩,
   ⟨areaIndex (2,3,8),false,(28581/50000)⟩, ⟨areaIndex (3,4,7),false,(573047/1000000)⟩, ⟨areaIndex (0,3,5),true,(328241/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(182137/500000)⟩, ⟨areaIndex (0,1,3),true,(80951/200000)⟩, ⟨areaIndex (2,3,5),true,(723789/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(353299/500000)⟩, ⟨areaIndex (1,3,5),true,(737537/1000000)⟩, ⟨areaIndex (3,8,9),false,(6219/12500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 45,[397, 12, 416],⟨areaIndex (2,8,9),false,(584057/1000000)⟩⟩, .regular ⟨.polynomial 46,[432, 353, 29],⟨areaIndex (2,8,9),true,(22911/62500)⟩⟩,
   .regular ⟨.polynomial 47,[25, 32, 420],⟨areaIndex (3,4,7),true,(168281/500000)⟩⟩, .regular ⟨.polynomial 49,[421, 419, 31],⟨areaIndex (4,7,9),true,(303859/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[466, 14, 464, 453, 417],⟨areaIndex (1,2,5),true,(6479/62500)⟩⟩, .regular ⟨.polynomial 51,[465, 14, 11, 64, 371],⟨areaIndex (0,1,4),true,(119687/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[18, 358, 438, 437, 5],⟨areaIndex (2,4,7),true,(75339/500000)⟩⟩, .regular ⟨.polynomial 6,[456, 40, 17, 442, 367],⟨areaIndex (1,3,9),true,(3417/31250)⟩⟩,
   .regular ⟨.polynomial 7,[447, 434, 10, 437, 368],⟨areaIndex (3,4,8),true,(106997/1000000)⟩⟩, .regular ⟨.polynomial 71,[448, 42, 407, 41, 369],⟨areaIndex (3,4,9),true,(101011/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 429, 463, 19, 52],⟨areaIndex (1,4,5),true,(23947/200000)⟩⟩, .regular ⟨.polynomial 9,[468, 430, 464, 443, 53],⟨areaIndex (2,4,5),true,(71701/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(71701/500000)⟩, ⟨areaIndex (1,4,5),true,(23947/200000)⟩, ⟨areaIndex (3,4,9),true,(101011/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(106997/1000000)⟩, ⟨areaIndex (1,3,9),true,(3417/31250)⟩, ⟨areaIndex (2,4,7),true,(75339/500000)⟩,
   ⟨areaIndex (0,1,4),true,(119687/1000000)⟩, ⟨areaIndex (1,2,5),true,(6479/62500)⟩, ⟨areaIndex (4,7,9),true,(303859/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(168281/500000)⟩, ⟨areaIndex (2,8,9),true,(22911/62500)⟩, ⟨areaIndex (2,8,9),false,(584057/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 69,[414, 371, 1, 444, 431],⟨areaIndex (1,2,4),false,(339797/500000)⟩⟩, .regular ⟨.polynomial 11,[30, 429, 22, 431, 13],⟨areaIndex (1,4,8),true,(2597/15625)⟩⟩,
   .regular ⟨.polynomial 12,[7, 430, 446, 432, 14],⟨areaIndex (2,4,8),true,(75339/500000)⟩⟩, .regular ⟨.polynomial 53,[475, 23, 20, 10, 420],⟨areaIndex (0,2,5),true,(819/8000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 431, 14, 442, 40],⟨areaIndex (3,8,9),true,(28651/200000)⟩⟩, .regular ⟨.polynomial 55,[27, 467, 50, 39, 9, 44, 383],⟨areaIndex (0,3,7),true,(151563/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[47, 467, 449, 28, 31, 461, 37],⟨areaIndex (2,5,7),true,(6861/40000)⟩⟩, .regular ⟨.polynomial 16,[9, 467, 451, 462, 454, 36, 50],⟨areaIndex (1,7,9),true,(22137/200000)⟩⟩,
   .regular ⟨.polynomial 63,[45, 372, 65, 468, 26, 451, 38],⟨areaIndex (0,2,7),true,(64667/500000)⟩⟩, .regular ⟨.polynomial 22,[413, 444, 453, 464, 467, 18, 423],⟨areaIndex (2,3,7),true,(29991/250000)⟩⟩,
   .regular ⟨.polynomial 70,[63, 442, 27, 7, 6, 13, 382],⟨areaIndex (0,4,8),true,(53787/500000)⟩⟩, .regular ⟨.polynomial 25,[415, 51, 32, 454, 469, 441, 420],⟨areaIndex (1,7,8),true,(3337/31250)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(3337/31250)⟩, ⟨areaIndex (0,4,8),true,(53787/500000)⟩, ⟨areaIndex (2,3,7),true,(29991/250000)⟩,
   ⟨areaIndex (0,2,7),true,(64667/500000)⟩, ⟨areaIndex (1,7,9),true,(22137/200000)⟩, ⟨areaIndex (2,5,7),true,(6861/40000)⟩,
   ⟨areaIndex (0,3,7),true,(151563/1000000)⟩, ⟨areaIndex (3,8,9),true,(28651/200000)⟩, ⟨areaIndex (0,2,5),true,(819/8000)⟩,
   ⟨areaIndex (2,4,8),true,(75339/500000)⟩, ⟨areaIndex (1,4,8),true,(2597/15625)⟩, ⟨areaIndex (1,2,4),false,(339797/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 57,[481, 439, 477, 22, 8, 440, 383],⟨areaIndex (0,8,9),true,(100757/500000)⟩⟩, .regular ⟨.polynomial 64,[32, 437, 431],⟨areaIndex (0,3,4),false,(785663/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[48, 8, 469],⟨areaIndex (0,1,3),true,(101343/250000)⟩⟩, .regular ⟨.polynomial 65,[439, 33, 429],⟨areaIndex (0,4,9),false,(25817/31250)⟩⟩,
   .regular ⟨.polynomial 66,[7, 10, 6],⟨areaIndex (0,2,3),true,(400861/1000000)⟩⟩, .regular ⟨.polynomial 72,[55, 472, 30],⟨areaIndex (1,2,3),false,(660143/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[473, 6, 60],⟨areaIndex (1,3,8),true,(336389/1000000)⟩⟩, .regular ⟨.polynomial 30,[62, 429, 463],⟨areaIndex (3,4,9),false,(328593/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 463, 62],⟨areaIndex (2,3,8),true,(349569/1000000)⟩⟩, .regular ⟨.polynomial 59,[26, 430, 385],⟨areaIndex (4,7,9),false,(521339/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 431, 450],⟨areaIndex (2,8,9),false,(73007/125000)⟩⟩, .regular ⟨.polynomial 34,[26, 65, 453],⟨areaIndex (3,4,7),true,(168301/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(168301/500000)⟩, ⟨areaIndex (2,8,9),false,(73007/125000)⟩, ⟨areaIndex (4,7,9),false,(521339/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(349569/1000000)⟩, ⟨areaIndex (3,4,9),false,(328593/500000)⟩, ⟨areaIndex (1,3,8),true,(336389/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(660143/1000000)⟩, ⟨areaIndex (0,2,3),true,(400861/1000000)⟩, ⟨areaIndex (0,4,9),false,(25817/31250)⟩,
   ⟨areaIndex (0,1,3),true,(101343/250000)⟩, ⟨areaIndex (0,3,4),false,(785663/1000000)⟩, ⟨areaIndex (0,8,9),true,(100757/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 60,[462, 19, 451],⟨areaIndex (3,5,9),true,(65851/200000)⟩⟩, .regular ⟨.polynomial 35,[45],⟨areaIndex (3,4,5),false,(276211/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[26],⟨areaIndex (2,3,4),false,(428299/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[450, 19, 489, 61, 493, 8, 22],⟨areaIndex (3,7,8),true,(136831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[450, 392, 490, 19, 55, 53, 455],⟨areaIndex (5,7,8),true,(62033/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[15, 32, 18, 495, 491, 464, 37],⟨areaIndex (7,8,9),true,(117959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[448, 6, 59, 485, 502, 47, 495],⟨areaIndex (0,5,7),true,(38107/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[4, 7, 36, 21, 13, 30],⟨areaIndex (1,2,7),false,(3273/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[404, 470, 57, 11, 506, 17, 504],⟨areaIndex (0,1,8),true,(7059/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[405, 471, 58, 12, 405],⟨areaIndex (2,5,8),false,(464431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[406, 472, 59, 13, 485, 475],⟨areaIndex (3,4,8),true,(107003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[50, 7, 478, 25, 509, 20, 2],⟨areaIndex (0,1,7),true,(8067/50000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(8067/50000)⟩, ⟨areaIndex (3,4,8),true,(107003/1000000)⟩, ⟨areaIndex (2,5,8),false,(464431/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(7059/40000)⟩, ⟨areaIndex (1,2,7),false,(3273/8000)⟩, ⟨areaIndex (0,5,7),true,(38107/250000)⟩,
   ⟨areaIndex (7,8,9),true,(117959/1000000)⟩, ⟨areaIndex (5,7,8),true,(62033/500000)⟩, ⟨areaIndex (3,7,8),true,(136831/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(428299/500000)⟩, ⟨areaIndex (3,4,5),false,(276211/1000000)⟩, ⟨areaIndex (3,5,9),true,(65851/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[51, 8, 479, 26, 43, 58, 62],⟨areaIndex (1,5,7),true,(235619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[52, 9, 480, 27, 447, 60],⟨areaIndex (3,7,9),false,(415743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[447, 466, 48, 35, 499, 456, 42],⟨areaIndex (1,3,8),false,(299237/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[448, 467, 49, 36, 497, 453],⟨areaIndex (1,8,9),false,(618379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[17, 10, 404, 483, 444, 38, 61],⟨areaIndex (1,4,7),true,(56289/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[18, 11, 405, 484, 38, 485],⟨areaIndex (2,4,7),true,(150679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[58, 472, 14, 7, 59, 507, 11],⟨areaIndex (0,5,8),true,(71137/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[59, 473, 15, 8, 65, 44, 6],⟨areaIndex (1,5,8),true,(60409/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[60, 474, 16, 9, 64, 44, 37],⟨areaIndex (2,5,8),true,(60711/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[23, 15, 473, 475, 3, 489],⟨areaIndex (2,4,8),true,(150679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,3,9, false⟩,[24, 16, 474, 476, 26, 8],⟨areaIndex (3,8,9),false,(496883/1000000)⟩⟩, .regular ⟨.polynomial 37,[35, 18],⟨areaIndex (1,3,5),true,(7377/10000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(7377/10000)⟩, ⟨areaIndex (3,8,9),false,(496883/1000000)⟩, ⟨areaIndex (2,4,8),true,(150679/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(60711/250000)⟩, ⟨areaIndex (1,5,8),true,(60409/250000)⟩, ⟨areaIndex (0,5,8),true,(71137/500000)⟩,
   ⟨areaIndex (2,4,7),true,(150679/1000000)⟩, ⟨areaIndex (1,4,7),true,(56289/250000)⟩, ⟨areaIndex (1,8,9),false,(618379/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(299237/500000)⟩, ⟨areaIndex (3,7,9),false,(415743/1000000)⟩, ⟨areaIndex (1,5,7),true,(235619/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 38,[36, 478],⟨areaIndex (1,4,9),true,(353317/500000)⟩⟩, .regular ⟨.polynomial 39,[492, 20],⟨areaIndex (2,3,5),true,(180979/250000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 44, 505],⟨areaIndex (0,1,3),true,(405903/1000000)⟩⟩, .regular ⟨.polynomial 40,[15, 513, 43],⟨areaIndex (0,1,9),true,(14601/40000)⟩⟩,
   .regular ⟨.polynomial 41,[518, 9, 490],⟨areaIndex (0,3,5),true,(164137/500000)⟩⟩, .regular ⟨.polynomial 42,[471, 508, 12],⟨areaIndex (3,4,7),false,(573029/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[426, 9, 492],⟨areaIndex (2,3,8),false,(142789/250000)⟩⟩, .regular ⟨.polynomial 44,[45, 498, 27],⟨areaIndex (2,3,8),true,(69959/200000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 499, 28],⟨areaIndex (2,3,7),false,(13653/40000)⟩⟩, .regular ⟨.polynomial 2,[466, 15, 421],⟨areaIndex (4,7,9),false,(260669/500000)⟩⟩,
   .regular ⟨.polynomial 45,[467, 12, 486],⟨areaIndex (2,8,9),false,(116811/200000)⟩⟩, .regular ⟨.polynomial 46,[502, 423, 29],⟨areaIndex (2,8,9),true,(91669/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(91669/250000)⟩, ⟨areaIndex (2,8,9),false,(116811/200000)⟩, ⟨areaIndex (4,7,9),false,(260669/500000)⟩,
   ⟨areaIndex (2,3,7),false,(13653/40000)⟩, ⟨areaIndex (2,3,8),true,(69959/200000)⟩, ⟨areaIndex (2,3,8),false,(142789/250000)⟩,
   ⟨areaIndex (3,4,7),false,(573029/1000000)⟩, ⟨areaIndex (0,3,5),true,(164137/500000)⟩, ⟨areaIndex (0,1,9),true,(14601/40000)⟩,
   ⟨areaIndex (0,1,3),true,(405903/1000000)⟩, ⟨areaIndex (2,3,5),true,(180979/250000)⟩, ⟨areaIndex (1,4,9),true,(353317/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 46,[1, 503, 424],⟨areaIndex (7,8,9),false,(167669/500000)⟩⟩, .regular ⟨.polynomial 47,[26, 33, 491],⟨areaIndex (3,4,7),true,(168417/500000)⟩⟩,
   .regular ⟨.polynomial 49,[492, 490, 32],⟨areaIndex (4,7,9),true,(303959/1000000)⟩⟩, .regular ⟨.polynomial 50,[537, 15, 535, 524, 488],⟨areaIndex (1,2,5),true,(25921/250000)⟩⟩,
   .regular ⟨.polynomial 51,[536, 15, 12, 65, 442],⟨areaIndex (0,1,4),true,(60029/500000)⟩⟩, .regular ⟨.polynomial 6,[526, 40, 17, 512, 437],⟨areaIndex (1,3,9),true,(109401/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[517, 504, 10, 507, 438],⟨areaIndex (3,4,8),true,(53513/500000)⟩⟩, .regular ⟨.polynomial 71,[518, 42, 477, 41, 439],⟨areaIndex (3,4,9),true,(101481/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 499, 533, 19, 52],⟨areaIndex (1,4,5),true,(120091/1000000)⟩⟩, .regular ⟨.polynomial 9,[538, 500, 534, 513, 53],⟨areaIndex (2,4,5),true,(143673/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[484, 441, 1, 514, 501],⟨areaIndex (1,2,4),false,(169677/250000)⟩⟩, .regular ⟨.polynomial 11,[30, 499, 22, 501, 13],⟨areaIndex (1,4,8),true,(166219/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(166219/1000000)⟩, ⟨areaIndex (1,2,4),false,(169677/250000)⟩, ⟨areaIndex (2,4,5),true,(143673/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(120091/1000000)⟩, ⟨areaIndex (3,4,9),true,(101481/1000000)⟩, ⟨areaIndex (3,4,8),true,(53513/500000)⟩,
   ⟨areaIndex (1,3,9),true,(109401/1000000)⟩, ⟨areaIndex (0,1,4),true,(60029/500000)⟩, ⟨areaIndex (1,2,5),true,(25921/250000)⟩,
   ⟨areaIndex (4,7,9),true,(303959/1000000)⟩, ⟨areaIndex (3,4,7),true,(168417/500000)⟩, ⟨areaIndex (7,8,9),false,(167669/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 53,[544, 22, 19, 8, 489],⟨areaIndex (0,2,5),true,(102397/1000000)⟩⟩, .regular ⟨.polynomial 54,[17, 500, 13, 511, 39],⟨areaIndex (3,8,9),true,(143469/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[26, 536, 49, 38, 8, 43, 452],⟨areaIndex (0,3,7),true,(30371/200000)⟩⟩, .regular ⟨.polynomial 62,[46, 536, 518, 27, 30, 530, 36],⟨areaIndex (2,5,7),true,(171651/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 536, 520, 531, 523, 35, 49],⟨areaIndex (1,7,9),true,(110809/1000000)⟩⟩, .regular ⟨.polynomial 63,[44, 441, 64, 537, 25, 520, 37],⟨areaIndex (0,2,7),true,(64821/500000)⟩⟩,
   .regular ⟨.polynomial 22,[482, 513, 522, 533, 536, 16, 492],⟨areaIndex (2,3,7),true,(14999/125000)⟩⟩, .regular ⟨.polynomial 70,[62, 511, 26, 33, 6, 12, 451],⟨areaIndex (0,4,8),true,(107721/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[484, 50, 31, 523, 538, 510, 489],⟨areaIndex (1,7,8),true,(53401/500000)⟩⟩, .regular ⟨.polynomial 57,[550, 508, 546, 21, 8, 509, 452],⟨areaIndex (0,8,9),true,(201551/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[31, 506, 500],⟨areaIndex (0,3,4),false,(156903/200000)⟩⟩, .regular ⟨.polynomial 26,[47, 8, 538],⟨areaIndex (0,1,3),true,(81239/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(81239/200000)⟩, ⟨areaIndex (0,3,4),false,(156903/200000)⟩, ⟨areaIndex (0,8,9),true,(201551/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(53401/500000)⟩, ⟨areaIndex (0,4,8),true,(107721/1000000)⟩, ⟨areaIndex (2,3,7),true,(14999/125000)⟩,
   ⟨areaIndex (0,2,7),true,(64821/500000)⟩, ⟨areaIndex (1,7,9),true,(110809/1000000)⟩, ⟨areaIndex (2,5,7),true,(171651/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(30371/200000)⟩, ⟨areaIndex (3,8,9),true,(143469/1000000)⟩, ⟨areaIndex (0,2,5),true,(102397/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 65,[508, 32, 498],⟨areaIndex (0,4,9),false,(825393/1000000)⟩⟩, .regular ⟨.polynomial 66,[7, 10, 6],⟨areaIndex (0,2,3),true,(401489/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[54, 541, 29],⟨areaIndex (1,2,3),false,(13149/20000)⟩⟩, .regular ⟨.polynomial 73,[542, 6, 59],⟨areaIndex (1,3,8),true,(336633/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[61, 498, 532],⟨areaIndex (3,4,9),false,(656637/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 532, 61],⟨areaIndex (2,3,8),true,(349823/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[23, 62, 520],⟨areaIndex (3,4,7),true,(336857/1000000)⟩⟩, .regular ⟨.polynomial 60,[529, 17, 518],⟨areaIndex (3,5,9),true,(329469/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[42],⟨areaIndex (3,4,5),false,(69021/250000)⟩⟩, .regular ⟨.polynomial 36,[23],⟨areaIndex (2,3,4),false,(856327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[517, 17, 556, 58, 560, 6, 20],⟨areaIndex (3,7,8),true,(136951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[517, 459, 557, 17, 52, 50, 522],⟨areaIndex (5,7,8),true,(24827/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(24827/200000)⟩, ⟨areaIndex (3,7,8),true,(136951/1000000)⟩, ⟨areaIndex (2,3,4),false,(856327/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(69021/250000)⟩, ⟨areaIndex (3,5,9),true,(329469/1000000)⟩, ⟨areaIndex (3,4,7),true,(336857/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(349823/1000000)⟩, ⟨areaIndex (3,4,9),false,(656637/1000000)⟩, ⟨areaIndex (1,3,8),true,(336633/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(13149/20000)⟩, ⟨areaIndex (0,2,3),true,(401489/1000000)⟩, ⟨areaIndex (0,4,9),false,(825393/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[13, 29, 16, 562, 558, 531, 33],⟨areaIndex (7,8,9),true,(14751/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[515, 6, 56, 552, 569, 44, 562],⟨areaIndex (0,5,7),true,(152441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[4, 7, 56, 19, 11, 27],⟨areaIndex (1,2,7),false,(203991/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[471, 537, 54, 9, 573, 15, 571],⟨areaIndex (0,1,8),true,(22107/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[472, 538, 55, 10, 472],⟨areaIndex (2,5,8),false,(464177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[473, 539, 56, 11, 552, 542],⟨areaIndex (3,4,8),true,(107029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[47, 7, 545, 23, 576, 18, 2],⟨areaIndex (0,1,7),true,(161613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[48, 8, 546, 24, 39, 55, 59],⟨areaIndex (1,5,7),true,(235901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[49, 9, 547, 25, 514, 57],⟨areaIndex (3,7,9),false,(83059/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[514, 533, 45, 59, 566, 523, 39],⟨areaIndex (1,3,8),false,(598463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[515, 534, 46, 60, 564, 520],⟨areaIndex (1,8,9),false,(309189/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[48, 10, 471, 550, 511, 35, 58],⟨areaIndex (1,4,7),true,(56291/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(56291/250000)⟩, ⟨areaIndex (1,8,9),false,(309189/500000)⟩, ⟨areaIndex (1,3,8),false,(598463/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(83059/200000)⟩, ⟨areaIndex (1,5,7),true,(235901/1000000)⟩, ⟨areaIndex (0,1,7),true,(161613/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(107029/1000000)⟩, ⟨areaIndex (2,5,8),false,(464177/1000000)⟩, ⟨areaIndex (0,1,8),true,(22107/125000)⟩,
   ⟨areaIndex (1,2,7),false,(203991/500000)⟩, ⟨areaIndex (0,5,7),true,(152441/1000000)⟩, ⟨areaIndex (7,8,9),true,(14751/125000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[54, 538, 13, 6, 55, 573, 10],⟨areaIndex (0,5,8),true,(71143/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[55, 539, 14, 7, 61, 40, 5],⟨areaIndex (1,5,8),true,(60489/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[56, 540, 15, 8, 60, 40, 34],⟨areaIndex (2,5,8),true,(243069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,3,9, false⟩,[53, 14, 539, 541, 22, 6],⟨areaIndex (3,8,9),false,(9929/20000)⟩⟩,
   .regular ⟨.polynomial 37,[31, 16],⟨areaIndex (1,3,5),true,(737787/1000000)⟩⟩, .regular ⟨.polynomial 38,[32, 543],⟨areaIndex (1,4,9),true,(176663/250000)⟩⟩,
   .regular ⟨.polynomial 39,[557, 18],⟨areaIndex (2,3,5),true,(144797/200000)⟩⟩, .regular ⟨.polynomial 61,[12, 40, 570],⟨areaIndex (0,1,3),true,(101617/250000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 578, 39],⟨areaIndex (0,1,9),true,(182711/500000)⟩⟩, .regular ⟨.polynomial 41,[583, 8, 555],⟨areaIndex (0,3,5),true,(164143/500000)⟩⟩,
   .regular ⟨.polynomial 42,[536, 573, 10],⟨areaIndex (3,4,7),false,(573021/1000000)⟩⟩, .regular ⟨.polynomial 43,[491, 8, 557],⟨areaIndex (2,3,8),false,(570931/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(570931/1000000)⟩, ⟨areaIndex (3,4,7),false,(573021/1000000)⟩, ⟨areaIndex (0,3,5),true,(164143/500000)⟩,
   ⟨areaIndex (0,1,9),true,(182711/500000)⟩, ⟨areaIndex (0,1,3),true,(101617/250000)⟩, ⟨areaIndex (2,3,5),true,(144797/200000)⟩,
   ⟨areaIndex (1,4,9),true,(176663/250000)⟩, ⟨areaIndex (1,3,5),true,(737787/1000000)⟩, ⟨areaIndex (3,8,9),false,(9929/20000)⟩,
   ⟨areaIndex (2,5,8),true,(243069/1000000)⟩, ⟨areaIndex (1,5,8),true,(60489/250000)⟩, ⟨areaIndex (0,5,8),true,(71143/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 44,[41, 563, 25],⟨areaIndex (2,3,8),true,(349943/1000000)⟩⟩, .regular ⟨.polynomial 44,[1, 564, 26],⟨areaIndex (2,3,7),false,(17049/50000)⟩⟩,
   .regular ⟨.polynomial 46,[565, 486, 25],⟨areaIndex (2,8,9),true,(14669/40000)⟩⟩, .regular ⟨.polynomial 47,[21, 28, 553],⟨areaIndex (3,4,7),true,(16849/50000)⟩⟩,
   .regular ⟨.polynomial 49,[554, 552, 27],⟨areaIndex (4,7,9),true,(38001/125000)⟩⟩, .regular ⟨.polynomial 50,[599, 12, 597, 586, 550],⟨areaIndex (1,2,5),true,(20739/200000)⟩⟩,
   .regular ⟨.polynomial 51,[598, 12, 9, 57, 504],⟨areaIndex (0,1,4),true,(60127/500000)⟩⟩, .regular ⟨.polynomial 6,[588, 35, 14, 574, 499],⟨areaIndex (1,3,9),true,(109431/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[579, 566, 7, 569, 500],⟨areaIndex (3,4,8),true,(107041/1000000)⟩⟩, .regular ⟨.polynomial 71,[580, 37, 539, 36, 501],⟨areaIndex (3,4,9),true,(50857/500000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 561, 595, 16, 45],⟨areaIndex (1,4,5),true,(120269/1000000)⟩⟩, .regular ⟨.polynomial 9,[600, 562, 596, 575, 46],⟨areaIndex (2,4,5),true,(35951/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(35951/250000)⟩, ⟨areaIndex (1,4,5),true,(120269/1000000)⟩, ⟨areaIndex (3,4,9),true,(50857/500000)⟩,
   ⟨areaIndex (3,4,8),true,(107041/1000000)⟩, ⟨areaIndex (1,3,9),true,(109431/1000000)⟩, ⟨areaIndex (0,1,4),true,(60127/500000)⟩,
   ⟨areaIndex (1,2,5),true,(20739/200000)⟩, ⟨areaIndex (4,7,9),true,(38001/125000)⟩, ⟨areaIndex (3,4,7),true,(16849/50000)⟩,
   ⟨areaIndex (2,8,9),true,(14669/40000)⟩, ⟨areaIndex (2,3,7),false,(17049/50000)⟩, ⟨areaIndex (2,3,8),true,(349943/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 69,[546, 503, 1, 576, 563],⟨areaIndex (1,2,4),false,(135653/200000)⟩⟩, .regular ⟨.polynomial 11,[25, 561, 19, 563, 75],⟨areaIndex (1,4,8),true,(10389/62500)⟩⟩,
   .regular ⟨.polynomial 53,[606, 19, 16, 8, 551],⟨areaIndex (0,2,5),true,(12801/125000)⟩⟩, .regular ⟨.polynomial 54,[14, 562, 12, 573, 34],⟨areaIndex (3,8,9),true,(143587/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[23, 598, 44, 33, 8, 38, 514],⟨areaIndex (0,3,7),true,(152007/1000000)⟩⟩, .regular ⟨.polynomial 62,[41, 598, 580, 24, 26, 592, 31],⟨areaIndex (2,5,7),true,(171713/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 598, 582, 593, 585, 30, 44],⟨areaIndex (1,7,9),true,(11087/100000)⟩⟩, .regular ⟨.polynomial 63,[39, 503, 57, 599, 22, 582, 32],⟨areaIndex (0,2,7),true,(32451/250000)⟩⟩,
   .regular ⟨.polynomial 22,[544, 575, 584, 595, 598, 16, 554],⟨areaIndex (2,3,7),true,(120007/1000000)⟩⟩, .regular ⟨.polynomial 70,[55, 573, 23, 95, 6, 12, 513],⟨areaIndex (0,4,8),true,(10779/100000)⟩⟩,
   .regular ⟨.polynomial 25,[546, 45, 28, 585, 600, 572, 551],⟨areaIndex (1,7,8),true,(106811/1000000)⟩⟩, .regular ⟨.polynomial 57,[612, 570, 608, 20, 8, 571, 514],⟨areaIndex (0,8,9),true,(20157/100000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(20157/100000)⟩, ⟨areaIndex (1,7,8),true,(106811/1000000)⟩, ⟨areaIndex (0,4,8),true,(10779/100000)⟩,
   ⟨areaIndex (2,3,7),true,(120007/1000000)⟩, ⟨areaIndex (0,2,7),true,(32451/250000)⟩, ⟨areaIndex (1,7,9),true,(11087/100000)⟩,
   ⟨areaIndex (2,5,7),true,(171713/1000000)⟩, ⟨areaIndex (0,3,7),true,(152007/1000000)⟩, ⟨areaIndex (3,8,9),true,(143587/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(12801/125000)⟩, ⟨areaIndex (1,4,8),true,(10389/62500)⟩, ⟨areaIndex (1,2,4),false,(135653/200000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 64,[28, 568, 562],⟨areaIndex (0,3,4),false,(15679/20000)⟩⟩, .regular ⟨.polynomial 26,[42, 8, 600],⟨areaIndex (0,1,3),true,(20331/50000)⟩⟩,
   .regular ⟨.polynomial 65,[570, 29, 560],⟨areaIndex (0,4,9),false,(206249/250000)⟩⟩, .regular ⟨.polynomial 66,[7, 10, 6],⟨areaIndex (0,2,3),true,(200909/500000)⟩⟩,
   .regular ⟨.polynomial 72,[49, 603, 26],⟨areaIndex (1,2,3),false,(327981/500000)⟩⟩, .regular ⟨.polynomial 73,[604, 6, 54],⟨areaIndex (1,3,8),true,(168381/500000)⟩⟩,
   .regular ⟨.polynomial 30,[56, 560, 594],⟨areaIndex (3,4,9),false,(328183/500000)⟩⟩, .regular ⟨.polynomial 31,[10, 594, 56],⟨areaIndex (2,3,8),true,(174979/500000)⟩⟩,
   .regular ⟨.polynomial 34,[23, 57, 582],⟨areaIndex (3,4,7),true,(10531/31250)⟩⟩, .regular ⟨.polynomial 60,[591, 17, 580],⟨areaIndex (3,5,9),true,(329587/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[39],⟨areaIndex (3,4,5),false,(55203/200000)⟩⟩, .regular ⟨.polynomial 36,[23],⟨areaIndex (2,3,4),false,(214049/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(214049/250000)⟩, ⟨areaIndex (3,4,5),false,(55203/200000)⟩, ⟨areaIndex (3,5,9),true,(329587/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(10531/31250)⟩, ⟨areaIndex (2,3,8),true,(174979/500000)⟩, ⟨areaIndex (3,4,9),false,(328183/500000)⟩,
   ⟨areaIndex (1,3,8),true,(168381/500000)⟩, ⟨areaIndex (1,2,3),false,(327981/500000)⟩, ⟨areaIndex (0,2,3),true,(200909/500000)⟩,
   ⟨areaIndex (0,4,9),false,(206249/250000)⟩, ⟨areaIndex (0,1,3),true,(20331/50000)⟩, ⟨areaIndex (0,3,4),false,(15679/20000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[579, 17, 618, 53, 622, 6, 20],⟨areaIndex (3,7,8),true,(27403/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[579, 521, 619, 17, 48, 46, 584],⟨areaIndex (5,7,8),true,(15521/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[13, 29, 16, 624, 620, 593, 33],⟨areaIndex (7,8,9),true,(118031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[577, 6, 51, 614, 631, 41, 624],⟨areaIndex (0,5,7),true,(76223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[4, 7, 118, 19, 11, 27],⟨areaIndex (1,2,7),false,(407381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 8, 119, 20, 532, 6],⟨areaIndex (4,5,7),false,(128917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[534, 600, 51, 10, 636, 16, 634],⟨areaIndex (0,1,8),true,(177047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[535, 601, 52, 11, 535],⟨areaIndex (2,5,8),false,(232021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[536, 602, 53, 12, 615, 605],⟨areaIndex (3,4,8),true,(107043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[45, 8, 608, 24, 639, 19, 2],⟨areaIndex (0,1,7),true,(20219/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[46, 9, 609, 25, 40, 53, 56],⟨areaIndex (1,5,7),true,(47209/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[47, 10, 610, 26, 577, 55],⟨areaIndex (3,7,9),false,(103751/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(103751/250000)⟩, ⟨areaIndex (1,5,7),true,(47209/200000)⟩, ⟨areaIndex (0,1,7),true,(20219/125000)⟩,
   ⟨areaIndex (3,4,8),true,(107043/1000000)⟩, ⟨areaIndex (2,5,8),false,(232021/500000)⟩, ⟨areaIndex (0,1,8),true,(177047/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(128917/500000)⟩, ⟨areaIndex (1,2,7),false,(407381/1000000)⟩, ⟨areaIndex (0,5,7),true,(76223/500000)⟩,
   ⟨areaIndex (7,8,9),true,(118031/1000000)⟩, ⟨areaIndex (5,7,8),true,(15521/125000)⟩, ⟨areaIndex (3,7,8),true,(27403/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[577, 596, 45, 122, 629, 586, 40],⟨areaIndex (1,3,8),false,(598457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[110, 10, 533, 612, 573, 35, 55],⟨areaIndex (1,4,7),true,(225169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[51, 600, 13, 5, 52, 635, 10],⟨areaIndex (0,5,8),true,(142291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[52, 601, 14, 6, 58, 40, 4],⟨areaIndex (1,5,8),true,(121059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[53, 602, 15, 7, 57, 40, 34],⟨areaIndex (2,5,8),true,(243179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,3,9, false⟩,[115, 14, 601, 603, 22, 5],⟨areaIndex (3,8,9),false,(496223/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[31, 16],⟨areaIndex (1,3,5),true,(737829/1000000)⟩⟩, .regular ⟨.polynomial 38,[32, 605],⟨areaIndex (1,4,9),true,(706661/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[619, 18],⟨areaIndex (2,3,5),true,(362009/500000)⟩⟩, .regular ⟨.polynomial 61,[11, 40, 632],⟨areaIndex (0,1,3),true,(406759/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 640, 39],⟨areaIndex (0,1,9),true,(182811/500000)⟩⟩, .regular ⟨.polynomial 41,[645, 8, 617],⟨areaIndex (0,3,5),true,(328291/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(328291/1000000)⟩, ⟨areaIndex (0,1,9),true,(182811/500000)⟩, ⟨areaIndex (0,1,3),true,(406759/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(362009/500000)⟩, ⟨areaIndex (1,4,9),true,(706661/1000000)⟩, ⟨areaIndex (1,3,5),true,(737829/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(496223/1000000)⟩, ⟨areaIndex (2,5,8),true,(243179/1000000)⟩, ⟨areaIndex (1,5,8),true,(121059/500000)⟩,
   ⟨areaIndex (0,5,8),true,(142291/1000000)⟩, ⟨areaIndex (1,4,7),true,(225169/1000000)⟩, ⟨areaIndex (1,3,8),false,(598457/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 42,[598, 635, 10],⟨areaIndex (3,4,7),false,(71627/125000)⟩⟩, .regular ⟨.polynomial 43,[553, 8, 619],⟨areaIndex (2,3,8),false,(570821/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[41, 625, 25],⟨areaIndex (2,3,8),true,(175011/500000)⟩⟩, .regular ⟨.polynomial 44,[1, 626, 26],⟨areaIndex (2,3,7),false,(170403/500000)⟩⟩,
   .regular ⟨.polynomial 46,[627, 548, 25],⟨areaIndex (2,8,9),true,(91687/250000)⟩⟩, .regular ⟨.polynomial 47,[20, 28, 615],⟨areaIndex (3,4,7),true,(168529/500000)⟩⟩,
   .regular ⟨.polynomial 49,[616, 614, 27],⟨areaIndex (4,7,9),true,(304031/1000000)⟩⟩, .regular ⟨.polynomial 50,[661, 12, 659, 648, 612],⟨areaIndex (1,2,5),true,(103701/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[660, 12, 9, 57, 566],⟨areaIndex (0,1,4),true,(120353/1000000)⟩⟩, .regular ⟨.polynomial 7,[640, 627, 6, 630, 561],⟨areaIndex (3,4,8),true,(107049/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[641, 36, 600, 35, 562],⟨areaIndex (3,4,9),true,(50921/500000)⟩⟩, .regular ⟨.polynomial 8,[2, 622, 656, 15, 44],⟨areaIndex (1,4,5),true,(120361/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(120361/1000000)⟩, ⟨areaIndex (3,4,9),true,(50921/500000)⟩, ⟨areaIndex (3,4,8),true,(107049/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(120353/1000000)⟩, ⟨areaIndex (1,2,5),true,(103701/1000000)⟩, ⟨areaIndex (4,7,9),true,(304031/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(168529/500000)⟩, ⟨areaIndex (2,8,9),true,(91687/250000)⟩, ⟨areaIndex (2,3,7),false,(170403/500000)⟩,
   ⟨areaIndex (2,3,8),true,(175011/500000)⟩, ⟨areaIndex (2,3,8),false,(570821/1000000)⟩, ⟨areaIndex (3,4,7),false,(71627/125000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 9,[661, 623, 657, 636, 45],⟨areaIndex (2,4,5),true,(143873/1000000)⟩⟩, .regular ⟨.polynomial 53,[665, 16, 13, 5, 610],⟨areaIndex (0,2,5),true,(51207/500000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 621, 9, 632, 30],⟨areaIndex (3,8,9),true,(143649/1000000)⟩⟩, .regular ⟨.polynomial 62,[37, 656, 638, 20, 22, 650, 26],⟨areaIndex (2,5,7),true,(171743/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 656, 640, 651, 643, 26, 40],⟨areaIndex (1,7,9),true,(55451/500000)⟩⟩, .regular ⟨.polynomial 63,[34, 561, 53, 657, 18, 640, 90],⟨areaIndex (0,2,7),true,(25977/200000)⟩⟩,
   .regular ⟨.polynomial 22,[602, 633, 642, 653, 656, 12, 612],⟨areaIndex (2,3,7),true,(24003/200000)⟩⟩, .regular ⟨.polynomial 70,[51, 631, 19, 153, 5, 9, 571],⟨areaIndex (0,4,8),true,(53913/500000)⟩⟩,
   .regular ⟨.polynomial 25,[604, 41, 24, 643, 658, 630, 609],⟨areaIndex (1,7,8),true,(1669/15625)⟩⟩, .regular ⟨.polynomial 74,[9, 663, 666, 4, 673, 14, 625],⟨areaIndex (5,7,9),true,(83183/500000)⟩⟩,
   .regular ⟨.polynomial 64,[24, 626, 620],⟨areaIndex (0,3,4),false,(783659/1000000)⟩⟩, .regular ⟨.polynomial 72,[42, 658, 19],⟨areaIndex (1,2,3),false,(655187/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(655187/1000000)⟩, ⟨areaIndex (0,3,4),false,(783659/1000000)⟩, ⟨areaIndex (5,7,9),true,(83183/500000)⟩,
   ⟨areaIndex (1,7,8),true,(1669/15625)⟩, ⟨areaIndex (0,4,8),true,(53913/500000)⟩, ⟨areaIndex (2,3,7),true,(24003/200000)⟩,
   ⟨areaIndex (0,2,7),true,(25977/200000)⟩, ⟨areaIndex (1,7,9),true,(55451/500000)⟩, ⟨areaIndex (2,5,7),true,(171743/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(143649/1000000)⟩, ⟨areaIndex (0,2,5),true,(51207/500000)⟩, ⟨areaIndex (2,4,5),true,(143873/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 73,[659, 3, 47],⟨areaIndex (1,3,8),true,(336831/1000000)⟩⟩, .regular ⟨.polynomial 75,[35, 619, 18],⟨areaIndex (1,7,9),false,(72397/200000)⟩⟩,
   .regular ⟨.polynomial 76,[39, 9, 4],⟨areaIndex (1,5,9),true,(513313/1000000)⟩⟩, .regular ⟨.polynomial 77,[6, 10, 48],⟨areaIndex (1,8,9),true,(335749/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[52, 618, 652],⟨areaIndex (3,4,9),false,(131247/200000)⟩⟩, .regular ⟨.polynomial 31,[10, 652, 52],⟨areaIndex (2,3,8),true,(35003/100000)⟩⟩,
   .regular ⟨.polynomial 78,[14, 574, 8],⟨areaIndex (2,5,9),true,(246913/500000)⟩⟩, .regular ⟨.polynomial 34,[21, 54, 641],⟨areaIndex (3,4,7),true,(42133/125000)⟩⟩,
   .regular ⟨.polynomial 60,[650, 17, 639],⟨areaIndex (3,5,9),true,(329649/1000000)⟩⟩, .support 67 ⟨areaIndex (4,5,9), areaIndex (4,7,9), areaIndex (4,5,7), (1023/1000)⟩ [51, 155] ⟨areaIndex (4,5,9),false,(525781/1000000)⟩,
   .regular ⟨.polynomial 35,[37],⟨areaIndex (3,4,5),false,(137991/500000)⟩⟩, .regular ⟨.polynomial 36,[22],⟨areaIndex (2,3,4),false,(856127/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(856127/1000000)⟩, ⟨areaIndex (3,4,5),false,(137991/500000)⟩, ⟨areaIndex (4,5,9),false,(525781/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(329649/1000000)⟩, ⟨areaIndex (3,4,7),true,(42133/125000)⟩, ⟨areaIndex (2,5,9),true,(246913/500000)⟩,
   ⟨areaIndex (2,3,8),true,(35003/100000)⟩, ⟨areaIndex (3,4,9),false,(131247/200000)⟩, ⟨areaIndex (1,8,9),true,(335749/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(513313/1000000)⟩, ⟨areaIndex (1,7,9),false,(72397/200000)⟩, ⟨areaIndex (1,3,8),true,(336831/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[639, 19, 678, 50, 36, 41, 3],⟨areaIndex (3,5,7),true,(382953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[640, 20, 679, 51, 683, 12, 22],⟨areaIndex (3,7,8),true,(137049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[641, 21, 680, 52, 683, 26, 649],⟨areaIndex (4,5,7),true,(69781/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[641, 583, 681, 21, 48, 46, 646],⟨areaIndex (5,7,8),true,(15523/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[17, 30, 20, 686, 682, 655, 33],⟨areaIndex (7,8,9),true,(118043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[638, 4, 54, 676, 638],⟨areaIndex (1,5,7),false,(64241/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 10, 180, 23, 594, 663],⟨areaIndex (3,5,7),false,(37949/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[595, 6, 27, 24, 595],⟨areaIndex (2,5,7),false,(6313/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[596, 662, 51, 14, 596],⟨areaIndex (2,5,8),false,(46397/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[597, 663, 52, 15, 676, 666],⟨areaIndex (3,4,8),true,(2141/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[44, 8, 669, 27, 38, 51, 54],⟨areaIndex (1,5,7),true,(236117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,3, true⟩,[45, 9, 670, 28, 45],⟨areaIndex (2,3,7),false,(85193/250000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(85193/250000)⟩, ⟨areaIndex (1,5,7),true,(236117/1000000)⟩, ⟨areaIndex (3,4,8),true,(2141/20000)⟩,
   ⟨areaIndex (2,5,8),false,(46397/100000)⟩, ⟨areaIndex (2,5,7),false,(6313/15625)⟩, ⟨areaIndex (3,5,7),false,(37949/62500)⟩,
   ⟨areaIndex (1,5,7),false,(64241/125000)⟩, ⟨areaIndex (7,8,9),true,(118043/1000000)⟩, ⟨areaIndex (5,7,8),true,(15523/125000)⟩,
   ⟨areaIndex (4,5,7),true,(69781/500000)⟩, ⟨areaIndex (3,7,8),true,(137049/1000000)⟩, ⟨areaIndex (3,5,7),true,(382953/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[46, 10, 671, 29, 638, 54],⟨areaIndex (3,7,9),false,(414853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,8, false⟩,[47, 11, 672, 30, 4, 667],⟨areaIndex (5,7,8),false,(137839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,9, false⟩,[48, 12, 673, 31, 541, 17, 657],⟨areaIndex (5,7,9),false,(46251/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[50, 661, 13, 5, 54, 38, 35],⟨areaIndex (2,5,8),true,(60809/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[18, 659, 660, 664, 636, 44, 690],⟨areaIndex (1,2,8),true,(99493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,3,7, false⟩,[175, 12, 661, 663, 52, 668],⟨areaIndex (3,7,8),false,(351989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,3,9, false⟩,[176, 13, 662, 664, 25, 5],⟨areaIndex (3,8,9),false,(31007/62500)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(31007/62500)⟩, ⟨areaIndex (3,7,8),false,(351989/1000000)⟩, ⟨areaIndex (1,2,8),true,(99493/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(60809/250000)⟩, ⟨areaIndex (5,7,9),false,(46251/100000)⟩, ⟨areaIndex (5,7,8),false,(137839/500000)⟩,
   ⟨areaIndex (3,7,9),false,(414853/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (1,2,3),false,(655187/1000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(99493/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(737829/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(336831/1000000)⟩, ⟨areaIndex (1,4,5),true,(120361/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(299233/1000000)⟩, ⟨areaIndex (1,4,9),true,(706661/1000000)⟩, ⟨areaIndex (1,4,9),false,(178237/200000)⟩,
   ⟨areaIndex (1,5,7),true,(236117/1000000)⟩, ⟨areaIndex (1,5,7),false,(64241/125000)⟩, ⟨areaIndex (1,5,9),true,(513313/1000000)⟩,
   ⟨areaIndex (1,5,9),false,(455709/500000)⟩, ⟨areaIndex (1,7,9),true,(55451/500000)⟩, ⟨areaIndex (1,7,9),false,(72397/200000)⟩,
   ⟨areaIndex (1,8,9),true,(335749/1000000)⟩, ⟨areaIndex (1,8,9),false,(309189/500000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),false,(856127/1000000)⟩, ⟨areaIndex (2,3,5),true,(362009/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(24003/200000)⟩, ⟨areaIndex (2,3,7),false,(85193/250000)⟩, ⟨areaIndex (2,3,8),true,(35003/100000)⟩,
   ⟨areaIndex (2,3,8),false,(570821/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(61754851/125000000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,4,7),true,(150679/1000000)⟩, ⟨areaIndex (2,4,8),true,(150679/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,9),false,(25990845913/31400000000)⟩, ⟨areaIndex (2,5,7),false,(6313/15625)⟩,
   ⟨areaIndex (2,5,8),true,(60809/250000)⟩, ⟨areaIndex (2,5,8),false,(46397/100000)⟩, ⟨areaIndex (2,5,9),true,(246913/500000)⟩,
   ⟨areaIndex (2,5,9),false,(427367/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(137991/500000)⟩, ⟨areaIndex (3,4,7),true,(42133/125000)⟩, ⟨areaIndex (3,4,7),false,(71627/125000)⟩,
   ⟨areaIndex (3,4,8),true,(2141/20000)⟩, ⟨areaIndex (3,4,9),true,(50921/500000)⟩, ⟨areaIndex (3,5,7),true,(382953/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(37949/62500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(329649/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(137049/1000000)⟩, ⟨areaIndex (3,7,8),false,(351989/1000000)⟩, ⟨areaIndex (3,8,9),true,(143649/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(31007/62500)⟩, ⟨areaIndex (4,5,7),true,(69781/500000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,9),false,(525781/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(304031/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(260669/500000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(15523/125000)⟩,
   ⟨areaIndex (5,7,8),false,(137839/500000)⟩, ⟨areaIndex (5,7,9),false,(46251/100000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),true,(118043/1000000)⟩, ⟨areaIndex (7,8,9),false,(167669/500000)⟩]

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
  have hsub : exported.all (state53.contains) = true := by decide +kernel
  intro e he
  exact hb54 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpppppmStage0
