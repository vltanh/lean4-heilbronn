module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmppppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppppmStage0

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
   Bracket.fact (4,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(103309483/125000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,8,9),false,(96910607907/157000000000)⟩,
   ⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,9),false,(25990845913/31400000000)⟩, ⟨areaIndex (2,3,9),false,(61754851/125000000)⟩,
   ⟨areaIndex (2,3,8),false,(65053860199/100000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(173341759/200000000)⟩,
   ⟨areaIndex (1,5,9),false,(30576248687/31400000000)⟩, ⟨areaIndex (1,4,9),false,(178237/200000)⟩, ⟨areaIndex (1,4,5),false,(299233/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(70108276291/100000000000)⟩, ⟨areaIndex (1,3,8),false,(21999218369/31250000000)⟩, ⟨areaIndex (1,3,5),false,(197976041/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178237/200000)⟩, ⟨areaIndex (0,3,5),false,(854661/1000000)⟩, ⟨areaIndex (0,3,4),false,(82505439717/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,9),false,(1375283939303/1962500000000)⟩, ⟨areaIndex (0,1,5),false,(255742775013/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(299233/1000000)⟩, ⟨areaIndex (0,1,3),false,(1164210613/1562500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(21763/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(21763/200000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(700767/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(1188072517/10000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(970487337/5000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21763/200000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (103309483/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,8,9) false false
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (70108276291/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (854661/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (255742775013/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (21763/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21763/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (1188072517/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (970487337/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21763/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 7 2 3 4 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 2 4 5 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 2 4 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 5 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 5 3 4 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 8 1 3 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 8 1 3 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 1 4 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 5 2 4 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 4 9 2 3 5 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 1 2 3 4

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 9 0 1 3 4

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 9 0 1 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 8 9 2 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,1,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,4,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,4,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (3,5,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((-1),[(2,7,8)]), ((-1),[(4,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,3,4) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,4,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,8,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,3,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,3,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,4,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,8,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (3,4,9) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,5,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (3,5,9) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 0 7 1 3 4 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 1 3 0 2 7 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 1 7 2 3 4 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 7 8 1 2 3 5

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,1,7,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,2,7,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,3,4,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,3,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (2,5,9) 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 1 7 2 3 5 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 3 5 1 4 7 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 2 3 4 5 8 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,1,3,5)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (2,3,5,7)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 4 8 0 2 3 5

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 2 7 3 5 8 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 3 5 2 4 7 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 5 8 2 3 7 9

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,1,3,4)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 1 3 4 5 8 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 2 7 0 1 3 4

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 2 3 5 7 8 9

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (2,7,8,9)

def clause84 : Clause := [(relation84.index facts false).getD []]

def terms85 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause85 : Clause := [(terms85.index facts).getD []]

theorem clause85_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause85).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms85 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms85,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation86 : Relation := .affine (3,5,7,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (3,5,7,9)

def clause87 : Clause := [(relation87.index facts true).getD []]

def terms88 : SignedPoly := [((-1),[(5,7,9),(7,8,9)]), ((-1023/1000),[(5,7,9)]), ((1023/1000),[(5,7,8)])]

def clause88 : Clause := [(terms88.index facts).getD []]

theorem clause88_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause88).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms88 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 5) (c := 4) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms88,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation89 : Relation := .fan (0,2,9) 7

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 2 7 0 1 3 8

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 5 8 0 2 3 9

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 5 8 0 2 4 9

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .six 5 8 1 3 4 7

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 5 8 2 3 4 7

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 8 9 0 2 3 5

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .affine (0,3,7,9)

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .affine (0,4,7,9)

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .affine (0,5,7,9)

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .affine (1,2,3,7)

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .affine (1,2,5,7)

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .affine (1,3,4,7)

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .affine (1,3,7,9)

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .affine (1,4,7,9)

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .affine (2,3,4,7)

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .affine (2,5,8,9)

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .affine (4,5,8,9)

def clause110 : Clause := [(relation110.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   clause85_holds S hs,
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   clause88_holds S hs,
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 43, 33],⟨areaIndex (2,4,8),false,(494709/1000000)⟩⟩, .regular ⟨.polynomial 1,[73, 54, 72, 58, 23],⟨areaIndex (1,2,4),true,(101049/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 36, 53, 47, 17],⟨areaIndex (2,3,7),true,(101537/1000000)⟩⟩, .regular ⟨.polynomial 3,[60, 35, 56, 45, 11],⟨areaIndex (1,3,9),true,(105131/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 34, 47, 39, 11],⟨areaIndex (3,4,8),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 29, 45, 0, 6],⟨areaIndex (2,4,8),true,(130681/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 30, 42, 1, 5],⟨areaIndex (3,8,9),true,(10531/100000)⟩⟩, .regular ⟨.polynomial 7,[52, 65, 39, 73, 49, 67, 11],⟨areaIndex (0,3,7),true,(122669/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 58, 35, 65, 2, 60, 23],⟨areaIndex (2,5,8),true,(145537/1000000)⟩⟩, .regular ⟨.polynomial 9,[34, 66, 47, 62, 3, 60, 22],⟨areaIndex (2,4,7),true,(61063/500000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 67, 48, 62, 1, 61, 23],⟨areaIndex (2,5,7),true,(61597/500000)⟩⟩, .regular ⟨.polynomial 11,[6, 50, 35, 55, 4, 52, 12],⟨areaIndex (2,5,8),true,(147193/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(147193/1000000)⟩, ⟨areaIndex (2,5,7),true,(61597/500000)⟩, ⟨areaIndex (2,4,7),true,(61063/500000)⟩,
   ⟨areaIndex (2,5,8),true,(145537/1000000)⟩, ⟨areaIndex (0,3,7),true,(122669/1000000)⟩, ⟨areaIndex (3,8,9),true,(10531/100000)⟩,
   ⟨areaIndex (2,4,8),true,(130681/1000000)⟩, ⟨areaIndex (3,4,8),true,(93731/1000000)⟩, ⟨areaIndex (1,3,9),true,(105131/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(101537/1000000)⟩, ⟨areaIndex (1,2,4),true,(101049/1000000)⟩, ⟨areaIndex (2,4,8),false,(494709/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65, 50, 46, 67, 63, 6, 18],⟨areaIndex (1,4,7),true,(158747/1000000)⟩⟩, .regular ⟨.polynomial 13,[65, 51, 44, 68, 64, 1, 19],⟨areaIndex (1,5,7),true,(160141/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[38, 66, 60, 49, 62, 44, 14],⟨areaIndex (1,4,8),true,(70441/500000)⟩⟩, .regular ⟨.polynomial 15,[39, 59, 51, 50, 55, 45, 15],⟨areaIndex (2,4,8),true,(70441/500000)⟩⟩,
   .regular ⟨.polynomial 16,[60, 40, 46, 56, 59, 42, 17],⟨areaIndex (2,5,8),true,(6711/40000)⟩⟩, .regular ⟨.polynomial 17,[74, 42, 70, 55, 15, 46, 25],⟨areaIndex (1,7,8),true,(19203/200000)⟩⟩,
   .regular ⟨.polynomial 18,[71, 76, 82, 65, 89, 46, 40],⟨areaIndex (4,7,9),true,(2123/15625)⟩⟩, .regular ⟨.polynomial 19,[71, 77, 82, 66, 89, 47, 41],⟨areaIndex (5,7,9),true,(66527/500000)⟩⟩,
   .regular ⟨.polynomial 20,[55, 56, 61, 13, 64, 44, 28],⟨areaIndex (5,8,9),true,(58813/500000)⟩⟩, .regular ⟨.polynomial 21,[90, 13, 72],⟨areaIndex (0,1,3),true,(308669/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[88, 14, 19],⟨areaIndex (0,2,3),true,(158603/500000)⟩⟩, .regular ⟨.polynomial 23,[85, 82, 18],⟨areaIndex (0,3,4),true,(279731/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(279731/1000000)⟩, ⟨areaIndex (0,2,3),true,(158603/500000)⟩, ⟨areaIndex (0,1,3),true,(308669/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(58813/500000)⟩, ⟨areaIndex (5,7,9),true,(66527/500000)⟩, ⟨areaIndex (4,7,9),true,(2123/15625)⟩,
   ⟨areaIndex (1,7,8),true,(19203/200000)⟩, ⟨areaIndex (2,5,8),true,(6711/40000)⟩, ⟨areaIndex (2,4,8),true,(70441/500000)⟩,
   ⟨areaIndex (1,4,8),true,(70441/500000)⟩, ⟨areaIndex (1,5,7),true,(160141/1000000)⟩, ⟨areaIndex (1,4,7),true,(158747/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[10, 71, 4],⟨areaIndex (1,5,9),true,(77239/200000)⟩⟩, .regular ⟨.polynomial 25,[33, 9, 20],⟨areaIndex (2,3,8),false,(19753/31250)⟩⟩,
   .regular ⟨.polynomial 26,[23, 64, 55],⟨areaIndex (2,3,8),true,(287537/1000000)⟩⟩, .regular ⟨.polynomial 27,[17, 64, 8],⟨areaIndex (2,4,9),true,(175499/500000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 65, 8],⟨areaIndex (2,5,9),true,(5457/15625)⟩⟩, .regular ⟨.polynomial 29,[24, 22, 53],⟨areaIndex (3,4,9),true,(292041/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[60, 23, 9],⟨areaIndex (3,5,9),true,(9873/31250)⟩⟩, .regular ⟨.polynomial 31,[66],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 32,[77],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[55, 84, 25, 102, 98, 87, 75],⟨areaIndex (2,7,9),true,(23243/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[53, 81, 92, 103, 10, 87, 4],⟨areaIndex (3,4,7),true,(337239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[53, 1, 93, 101, 98, 79, 4],⟨areaIndex (3,5,7),true,(169781/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(169781/500000)⟩, ⟨areaIndex (3,4,7),true,(337239/1000000)⟩, ⟨areaIndex (2,7,9),true,(23243/200000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(9873/31250)⟩,
   ⟨areaIndex (3,4,9),true,(292041/1000000)⟩, ⟨areaIndex (2,5,9),true,(5457/15625)⟩, ⟨areaIndex (2,4,9),true,(175499/500000)⟩,
   ⟨areaIndex (2,3,8),true,(287537/1000000)⟩, ⟨areaIndex (2,3,8),false,(19753/31250)⟩, ⟨areaIndex (1,5,9),true,(77239/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[54, 2, 94, 102, 98, 9, 29],⟨areaIndex (3,7,8),true,(60359/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[54, 32, 96, 99, 95, 65, 18],⟨areaIndex (7,8,9),true,(12229/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[53, 3, 25, 89, 108, 101, 99],⟨areaIndex (0,5,7),true,(31533/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[54, 4, 26, 90, 96, 84],⟨areaIndex (2,3,7),true,(21523/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[55, 5, 27, 91, 94, 82, 12],⟨areaIndex (2,7,9),true,(119923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[49, 6, 31, 1, 49],⟨areaIndex (3,4,7),false,(79621/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[50, 37, 26, 15, 114, 20, 113],⟨areaIndex (0,1,8),true,(133303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[11, 73, 26, 16, 51, 84],⟨areaIndex (2,4,8),false,(23429/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[12, 74, 27, 17, 89, 79],⟨areaIndex (3,4,8),true,(50321/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[13, 75, 28, 18, 87, 14],⟨areaIndex (3,8,9),true,(109693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[20, 9, 84, 6, 118, 24, 3],⟨areaIndex (0,1,7),true,(16449/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[21, 10, 85, 7, 114, 23, 106],⟨areaIndex (0,4,7),true,(139781/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(139781/1000000)⟩, ⟨areaIndex (0,1,7),true,(16449/125000)⟩, ⟨areaIndex (3,8,9),true,(109693/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(50321/500000)⟩, ⟨areaIndex (2,4,8),false,(23429/50000)⟩, ⟨areaIndex (0,1,8),true,(133303/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(79621/125000)⟩, ⟨areaIndex (2,7,9),true,(119923/1000000)⟩, ⟨areaIndex (2,3,7),true,(21523/200000)⟩,
   ⟨areaIndex (0,5,7),true,(31533/250000)⟩, ⟨areaIndex (7,8,9),true,(12229/125000)⟩, ⟨areaIndex (3,7,8),true,(60359/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[22, 11, 86, 8, 46, 101, 33],⟨areaIndex (1,4,7),true,(98033/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[23, 12, 87, 9, 94, 33],⟨areaIndex (2,4,7),true,(126093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[24, 13, 88, 10, 94, 33],⟨areaIndex (2,5,7),true,(130671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[25, 14, 89, 11, 92, 86, 78],⟨areaIndex (4,5,7),true,(4801/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[55, 32, 11, 1, 36, 79, 76],⟨areaIndex (4,7,8),true,(49999/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[11, 0, 16, 8, 116, 114, 14],⟨areaIndex (0,5,8),true,(25487/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[12, 1, 17, 9, 111, 52, 110],⟨areaIndex (1,2,8),true,(3781/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[56, 79, 9, 10, 33, 126, 123],⟨areaIndex (0,1,8),true,(40069/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[57, 80, 10, 11, 33, 123, 121],⟨areaIndex (0,2,8),true,(222907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[58, 81, 11, 12, 49, 9, 115],⟨areaIndex (0,7,8),true,(104369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[59, 82, 12, 13, 73, 54],⟨areaIndex (1,3,8),false,(627279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[60, 83, 13, 14, 111, 108, 34],⟨areaIndex (1,5,8),true,(113729/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(113729/500000)⟩, ⟨areaIndex (1,3,8),false,(627279/1000000)⟩, ⟨areaIndex (0,7,8),true,(104369/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(222907/1000000)⟩, ⟨areaIndex (0,1,8),true,(40069/250000)⟩, ⟨areaIndex (1,2,8),true,(3781/40000)⟩,
   ⟨areaIndex (0,5,8),true,(25487/200000)⟩, ⟨areaIndex (4,7,8),true,(49999/500000)⟩, ⟨areaIndex (4,5,7),true,(4801/50000)⟩,
   ⟨areaIndex (2,5,7),true,(130671/1000000)⟩, ⟨areaIndex (2,4,7),true,(126093/1000000)⟩, ⟨areaIndex (1,4,7),true,(98033/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,4, true⟩,[61, 84, 14, 15, 105, 32],⟨areaIndex (2,4,8),true,(1439/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[62, 85, 15, 16, 105, 102, 32],⟨areaIndex (2,5,8),true,(2221/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[63, 86, 16, 17, 26, 10, 42],⟨areaIndex (5,7,8),true,(67013/500000)⟩⟩, .regular ⟨.polynomial 33,[45, 10],⟨areaIndex (1,3,4),true,(702863/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[46, 1],⟨areaIndex (1,3,5),true,(736891/1000000)⟩⟩, .regular ⟨.polynomial 35,[103, 12],⟨areaIndex (2,3,4),true,(87481/125000)⟩⟩,
   .regular ⟨.polynomial 36,[104, 3],⟨areaIndex (2,3,5),true,(183469/250000)⟩⟩, .regular ⟨.polynomial 37,[20, 59, 118],⟨areaIndex (0,1,3),true,(347261/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[130, 127, 23],⟨areaIndex (0,3,4),true,(143321/500000)⟩⟩, .regular ⟨.polynomial 39,[131, 15, 99],⟨areaIndex (0,3,5),true,(62687/200000)⟩⟩,
   .regular ⟨.polynomial 40,[85, 121, 21],⟨areaIndex (3,4,7),false,(602119/1000000)⟩⟩, .regular ⟨.polynomial 41,[22, 118, 52],⟨areaIndex (1,4,9),true,(212469/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(212469/500000)⟩, ⟨areaIndex (3,4,7),false,(602119/1000000)⟩, ⟨areaIndex (0,3,5),true,(62687/200000)⟩,
   ⟨areaIndex (0,3,4),true,(143321/500000)⟩, ⟨areaIndex (0,1,3),true,(347261/1000000)⟩, ⟨areaIndex (2,3,5),true,(183469/250000)⟩,
   ⟨areaIndex (2,3,4),true,(87481/125000)⟩, ⟨areaIndex (1,3,5),true,(736891/1000000)⟩, ⟨areaIndex (1,3,4),true,(702863/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(67013/500000)⟩, ⟨areaIndex (2,5,8),true,(2221/10000)⟩, ⟨areaIndex (2,4,8),true,(1439/10000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[54, 119, 34],⟨areaIndex (1,8,9),true,(286847/1000000)⟩⟩, .regular ⟨.polynomial 43,[41, 11, 103],⟨areaIndex (2,3,8),false,(5919/10000)⟩⟩,
   .regular ⟨.polynomial 44,[34, 112, 37],⟨areaIndex (2,3,8),true,(321333/1000000)⟩⟩, .regular ⟨.polynomial 45,[25, 34, 56],⟨areaIndex (2,4,9),true,(5967/15625)⟩⟩,
   .regular ⟨.polynomial 46,[114, 35, 38],⟨areaIndex (2,8,9),true,(62151/200000)⟩⟩, .regular ⟨.polynomial 47,[32, 31, 101],⟨areaIndex (3,4,9),true,(60667/200000)⟩⟩,
   .regular ⟨.polynomial 48,[108, 41, 15],⟨areaIndex (3,5,7),true,(10867/31250)⟩⟩, .regular ⟨.polynomial 49,[109, 33, 58],⟨areaIndex (3,5,9),true,(320319/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[152, 16, 151, 137, 102],⟨areaIndex (1,2,4),true,(10131/100000)⟩⟩, .regular ⟨.polynomial 50,[153, 16, 151, 138, 103],⟨areaIndex (1,2,5),true,(103583/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[139, 47, 133, 16, 97],⟨areaIndex (2,3,7),true,(4329/40000)⟩⟩, .regular ⟨.polynomial 51,[140, 3, 18, 125, 51],⟨areaIndex (1,3,9),true,(108401/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(108401/1000000)⟩, ⟨areaIndex (2,3,7),true,(4329/40000)⟩, ⟨areaIndex (1,2,5),true,(103583/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(10131/100000)⟩, ⟨areaIndex (3,5,9),true,(320319/1000000)⟩, ⟨areaIndex (3,5,7),true,(10867/31250)⟩,
   ⟨areaIndex (3,4,9),true,(60667/200000)⟩, ⟨areaIndex (2,8,9),true,(62151/200000)⟩, ⟨areaIndex (2,4,9),true,(5967/15625)⟩,
   ⟨areaIndex (2,3,8),true,(321333/1000000)⟩, ⟨areaIndex (2,3,8),false,(5919/10000)⟩, ⟨areaIndex (1,8,9),true,(286847/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 4,[18, 114, 9, 119, 52],⟨areaIndex (3,4,8),true,(104707/1000000)⟩⟩, .regular ⟨.polynomial 52,[152, 112, 146, 24, 52],⟨areaIndex (0,4,8),true,(25681/250000)⟩⟩,
   .regular ⟨.polynomial 5,[20, 110, 10, 1, 87],⟨areaIndex (2,4,8),true,(757/5000)⟩⟩, .regular ⟨.polynomial 6,[12, 111, 10, 2, 43],⟨areaIndex (3,8,9),true,(26643/200000)⟩⟩,
   .regular ⟨.polynomial 53,[24, 146, 10, 41, 4, 40, 98],⟨areaIndex (0,3,7),true,(6757/50000)⟩⟩, .regular ⟨.polynomial 54,[127, 21, 31, 146, 32, 140, 30],⟨areaIndex (0,2,7),true,(50003/500000)⟩⟩,
   .regular ⟨.polynomial 9,[37, 147, 128, 26, 3, 141, 31],⟨areaIndex (2,4,7),true,(70739/500000)⟩⟩, .regular ⟨.polynomial 10,[28, 148, 129, 26, 29, 142, 32],⟨areaIndex (2,5,7),true,(3241/20000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 148, 16, 143, 134, 43, 100],⟨areaIndex (1,7,9),true,(23641/250000)⟩⟩, .regular ⟨.polynomial 13,[28, 131, 14, 38, 144, 31, 19],⟨areaIndex (1,5,7),true,(206211/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[118, 29, 21, 129, 22, 124, 94],⟨areaIndex (1,4,8),true,(163013/1000000)⟩⟩, .regular ⟨.polynomial 15,[119, 28, 18, 130, 19, 125, 95],⟨areaIndex (2,4,8),true,(4013/25000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(4013/25000)⟩, ⟨areaIndex (1,4,8),true,(163013/1000000)⟩, ⟨areaIndex (1,5,7),true,(206211/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(23641/250000)⟩, ⟨areaIndex (2,5,7),true,(3241/20000)⟩, ⟨areaIndex (2,4,7),true,(70739/500000)⟩,
   ⟨areaIndex (0,2,7),true,(50003/500000)⟩, ⟨areaIndex (0,3,7),true,(6757/50000)⟩, ⟨areaIndex (3,8,9),true,(26643/200000)⟩,
   ⟨areaIndex (2,4,8),true,(757/5000)⟩, ⟨areaIndex (0,4,8),true,(25681/250000)⟩, ⟨areaIndex (3,4,8),true,(104707/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 56,[153, 33, 31, 134, 14, 59, 64],⟨areaIndex (1,7,8),true,(51543/500000)⟩⟩, .regular ⟨.polynomial 18,[33, 155, 28, 4, 168, 125, 119],⟨areaIndex (4,7,9),true,(137689/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[33, 156, 28, 5, 168, 126, 120],⟨areaIndex (5,7,9),true,(143363/1000000)⟩⟩, .regular ⟨.polynomial 20,[134, 22, 140, 11, 32, 123, 107],⟨areaIndex (5,8,9),true,(8051/62500)⟩⟩,
   .regular ⟨.polynomial 21,[53, 11, 151],⟨areaIndex (0,1,3),true,(89933/250000)⟩⟩, .regular ⟨.polynomial 57,[54, 159, 8],⟨areaIndex (0,1,9),true,(79789/250000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 13, 19],⟨areaIndex (0,2,3),true,(343371/1000000)⟩⟩, .regular ⟨.polynomial 58,[13, 161, 62],⟨areaIndex (0,2,9),true,(312929/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[166, 18, 19],⟨areaIndex (0,3,4),true,(300431/1000000)⟩⟩, .regular ⟨.polynomial 59,[120, 10, 20],⟨areaIndex (1,3,8),false,(124693/200000)⟩⟩,
   .regular ⟨.polynomial 60,[157, 9, 69],⟨areaIndex (1,3,8),true,(79201/250000)⟩⟩, .regular ⟨.polynomial 24,[13, 14, 8],⟨areaIndex (1,5,9),true,(222069/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(222069/500000)⟩, ⟨areaIndex (1,3,8),true,(79201/250000)⟩, ⟨areaIndex (1,3,8),false,(124693/200000)⟩,
   ⟨areaIndex (0,3,4),true,(300431/1000000)⟩, ⟨areaIndex (0,2,9),true,(312929/1000000)⟩, ⟨areaIndex (0,2,3),true,(343371/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(79789/250000)⟩, ⟨areaIndex (0,1,3),true,(89933/250000)⟩, ⟨areaIndex (5,8,9),true,(8051/62500)⟩,
   ⟨areaIndex (5,7,9),true,(143363/1000000)⟩, ⟨areaIndex (4,7,9),true,(137689/1000000)⟩, ⟨areaIndex (1,7,8),true,(51543/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 26,[25, 146, 71],⟨areaIndex (2,3,8),true,(321943/1000000)⟩⟩, .regular ⟨.polynomial 28,[17, 68, 10],⟨areaIndex (2,5,9),true,(53167/125000)⟩⟩,
   .regular ⟨.polynomial 29,[25, 22, 134],⟨areaIndex (3,4,9),true,(165461/500000)⟩⟩, .regular ⟨.polynomial 30,[141, 23, 11],⟨areaIndex (3,5,9),true,(355031/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[46],⟨areaIndex (2,4,5),false,(37519/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[135, 164, 24, 66, 9, 167, 155],⟨areaIndex (2,7,9),true,(2409/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[133, 21, 172, 67, 9, 50, 3],⟨areaIndex (3,4,7),true,(179781/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[134, 22, 173, 68, 45, 50, 3],⟨areaIndex (3,5,7),true,(188721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[135, 23, 174, 69, 178, 9, 28],⟨areaIndex (3,7,8),true,(32563/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, true⟩,[135, 3, 175, 27, 31, 21, 141],⟨areaIndex (4,7,8),true,(20747/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[134, 148, 64, 180, 176, 146, 19],⟨areaIndex (7,8,9),true,(1231/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[134, 4, 70, 170, 189, 49, 180],⟨areaIndex (0,5,7),true,(141497/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(141497/1000000)⟩, ⟨areaIndex (7,8,9),true,(1231/12500)⟩, ⟨areaIndex (4,7,8),true,(20747/200000)⟩,
   ⟨areaIndex (3,7,8),true,(32563/250000)⟩, ⟨areaIndex (3,5,7),true,(188721/500000)⟩, ⟨areaIndex (3,4,7),true,(179781/500000)⟩,
   ⟨areaIndex (2,7,9),true,(2409/20000)⟩, ⟨areaIndex (2,4,5),false,(37519/125000)⟩, ⟨areaIndex (3,5,9),true,(355031/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(165461/500000)⟩, ⟨areaIndex (2,5,9),true,(53167/125000)⟩, ⟨areaIndex (2,3,8),true,(321943/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[135, 5, 71, 171, 177, 54],⟨areaIndex (2,3,7),true,(22111/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[15, 4, 24, 172, 175, 163, 44],⟨areaIndex (2,7,9),true,(125481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[130, 7, 31, 1, 90, 157],⟨areaIndex (3,5,7),false,(157847/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[131, 38, 27, 14, 180, 138],⟨areaIndex (1,3,8),false,(607233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[92, 154, 62, 15, 132, 165],⟨areaIndex (2,4,8),false,(17263/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[93, 155, 63, 16, 59, 160],⟨areaIndex (3,4,8),true,(10477/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[94, 156, 64, 17, 168, 14],⟨areaIndex (3,8,9),true,(27111/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[53, 10, 165, 6, 199, 26, 71],⟨areaIndex (0,1,7),true,(5899/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[54, 11, 166, 7, 195, 23, 42],⟨areaIndex (0,4,7),true,(30779/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[55, 12, 167, 8, 48, 65, 34],⟨areaIndex (1,4,7),true,(207351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[56, 13, 168, 9, 48, 65, 70],⟨areaIndex (1,5,7),true,(113113/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[57, 14, 169, 10, 172, 166, 158],⟨areaIndex (4,5,7),true,(603/6250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(603/6250)⟩, ⟨areaIndex (1,5,7),true,(113113/500000)⟩, ⟨areaIndex (1,4,7),true,(207351/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(30779/200000)⟩, ⟨areaIndex (0,1,7),true,(5899/40000)⟩, ⟨areaIndex (3,8,9),true,(27111/200000)⟩,
   ⟨areaIndex (3,4,8),true,(10477/100000)⟩, ⟨areaIndex (2,4,8),false,(17263/40000)⟩, ⟨areaIndex (1,3,8),false,(607233/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(157847/250000)⟩, ⟨areaIndex (2,7,9),true,(125481/1000000)⟩, ⟨areaIndex (2,3,7),true,(22111/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[61, 14, 15, 6, 62, 193, 12],⟨areaIndex (0,5,8),true,(27883/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[134, 157, 6, 7, 32, 204, 31],⟨areaIndex (0,1,8),true,(174193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[135, 158, 7, 8, 31, 201, 30],⟨areaIndex (0,2,8),true,(5801/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[136, 159, 8, 9, 46, 6, 193],⟨areaIndex (0,7,8),true,(110541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[137, 160, 9, 10, 71, 185, 28],⟨areaIndex (1,5,8),true,(121801/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[138, 161, 10, 11, 70, 178, 27],⟨areaIndex (2,5,8),true,(6009/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[139, 162, 11, 12, 22, 6, 39],⟨areaIndex (5,7,8),true,(17651/125000)⟩⟩, .regular ⟨.polynomial 33,[42, 21],⟨areaIndex (1,3,4),true,(713671/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[43, 1],⟨areaIndex (1,3,5),true,(93893/125000)⟩⟩, .regular ⟨.polynomial 35,[179, 23],⟨areaIndex (2,3,4),true,(140717/200000)⟩⟩,
   .regular ⟨.polynomial 36,[180, 3],⟨areaIndex (2,3,5),true,(370529/500000)⟩⟩, .regular ⟨.polynomial 37,[15, 54, 194],⟨areaIndex (0,1,3),true,(75123/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(75123/200000)⟩, ⟨areaIndex (2,3,5),true,(370529/500000)⟩, ⟨areaIndex (2,3,4),true,(140717/200000)⟩,
   ⟨areaIndex (1,3,5),true,(93893/125000)⟩, ⟨areaIndex (1,3,4),true,(713671/1000000)⟩, ⟨areaIndex (5,7,8),true,(17651/125000)⟩,
   ⟨areaIndex (2,5,8),true,(6009/25000)⟩, ⟨areaIndex (1,5,8),true,(121801/500000)⟩, ⟨areaIndex (0,7,8),true,(110541/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(5801/25000)⟩, ⟨areaIndex (0,1,8),true,(174193/1000000)⟩, ⟨areaIndex (0,5,8),true,(27883/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 38,[206, 58, 18],⟨areaIndex (0,3,4),true,(150247/500000)⟩⟩, .regular ⟨.polynomial 39,[207, 12, 175],⟨areaIndex (0,3,5),true,(65083/200000)⟩⟩,
   .regular ⟨.polynomial 40,[161, 197, 16],⟨areaIndex (3,4,7),false,(295417/500000)⟩⟩, .regular ⟨.polynomial 43,[115, 9, 177],⟨areaIndex (2,3,8),false,(14341/25000)⟩⟩,
   .regular ⟨.polynomial 44,[27, 186, 31],⟨areaIndex (2,3,8),true,(333807/1000000)⟩⟩, .regular ⟨.polynomial 45,[58, 27, 51],⟨areaIndex (2,4,9),true,(50581/125000)⟩⟩,
   .regular ⟨.polynomial 61,[58, 28, 51],⟨areaIndex (2,5,9),true,(215447/500000)⟩⟩, .regular ⟨.polynomial 46,[189, 29, 32],⟨areaIndex (2,8,9),true,(316961/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[26, 25, 176],⟨areaIndex (3,4,9),true,(13333/40000)⟩⟩, .regular ⟨.polynomial 49,[183, 26, 53],⟨areaIndex (3,5,9),true,(357371/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[226, 14, 225, 211, 176],⟨areaIndex (1,2,4),true,(102659/1000000)⟩⟩, .regular ⟨.polynomial 50,[227, 14, 225, 212, 177],⟨areaIndex (1,2,5),true,(52681/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(52681/500000)⟩, ⟨areaIndex (1,2,4),true,(102659/1000000)⟩, ⟨areaIndex (3,5,9),true,(357371/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(13333/40000)⟩, ⟨areaIndex (2,8,9),true,(316961/1000000)⟩, ⟨areaIndex (2,5,9),true,(215447/500000)⟩,
   ⟨areaIndex (2,4,9),true,(50581/125000)⟩, ⟨areaIndex (2,3,8),true,(333807/1000000)⟩, ⟨areaIndex (2,3,8),false,(14341/25000)⟩,
   ⟨areaIndex (3,4,7),false,(295417/500000)⟩, ⟨areaIndex (0,3,5),true,(65083/200000)⟩, ⟨areaIndex (0,3,4),true,(150247/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 2,[213, 41, 207, 14, 171],⟨areaIndex (2,3,7),true,(22189/200000)⟩⟩, .regular ⟨.polynomial 51,[214, 3, 16, 199, 125],⟨areaIndex (1,3,9),true,(56831/500000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 188, 9, 193, 126],⟨areaIndex (3,4,8),true,(106369/1000000)⟩⟩, .regular ⟨.polynomial 52,[226, 186, 220, 63, 46],⟨areaIndex (0,4,8),true,(879/8000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 184, 8, 1, 35],⟨areaIndex (3,8,9),true,(37513/250000)⟩⟩, .regular ⟨.polynomial 53,[21, 219, 8, 33, 3, 32, 171],⟨areaIndex (0,3,7),true,(74631/500000)⟩⟩,
   .regular ⟨.polynomial 54,[200, 18, 26, 219, 27, 213, 38],⟨areaIndex (0,2,7),true,(54997/500000)⟩⟩, .regular ⟨.polynomial 9,[45, 220, 201, 23, 67, 214, 39],⟨areaIndex (2,4,7),true,(149773/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[25, 221, 202, 23, 26, 215, 40],⟨areaIndex (2,5,7),true,(173479/1000000)⟩⟩, .regular ⟨.polynomial 62,[11, 221, 14, 216, 207, 34, 133],⟨areaIndex (1,7,9),true,(104021/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[36, 196, 48, 25, 69, 201, 43],⟨areaIndex (1,4,8),true,(10571/62500)⟩⟩, .regular ⟨.polynomial 15,[191, 24, 15, 202, 17, 197, 167],⟨areaIndex (2,4,8),true,(41147/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(41147/250000)⟩, ⟨areaIndex (1,4,8),true,(10571/62500)⟩, ⟨areaIndex (1,7,9),true,(104021/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(173479/1000000)⟩, ⟨areaIndex (2,4,7),true,(149773/1000000)⟩, ⟨areaIndex (0,2,7),true,(54997/500000)⟩,
   ⟨areaIndex (0,3,7),true,(74631/500000)⟩, ⟨areaIndex (3,8,9),true,(37513/250000)⟩, ⟨areaIndex (0,4,8),true,(879/8000)⟩,
   ⟨areaIndex (3,4,8),true,(106369/1000000)⟩, ⟨areaIndex (1,3,9),true,(56831/500000)⟩, ⟨areaIndex (2,3,7),true,(22189/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 56,[225, 29, 27, 206, 12, 51, 136],⟨areaIndex (1,7,8),true,(26657/250000)⟩⟩, .regular ⟨.polynomial 18,[29, 227, 24, 3, 240, 197, 191],⟨areaIndex (4,7,9),true,(14461/100000)⟩⟩,
   .regular ⟨.polynomial 19,[29, 228, 24, 4, 240, 198, 192],⟨areaIndex (5,7,9),true,(150793/1000000)⟩⟩, .regular ⟨.polynomial 20,[206, 19, 212, 10, 28, 195, 179],⟨areaIndex (5,8,9),true,(132367/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[44, 10, 223],⟨areaIndex (0,1,3),true,(389737/1000000)⟩⟩, .regular ⟨.polynomial 57,[45, 231, 7],⟨areaIndex (0,1,9),true,(21531/62500)⟩⟩,
   .regular ⟨.polynomial 22,[11, 12, 17],⟨areaIndex (0,2,3),true,(370201/1000000)⟩⟩, .regular ⟨.polynomial 58,[12, 233, 53],⟨areaIndex (0,2,9),true,(13139/40000)⟩⟩,
   .regular ⟨.polynomial 23,[238, 16, 17],⟨areaIndex (0,3,4),true,(77311/250000)⟩⟩, .regular ⟨.polynomial 60,[228, 8, 60],⟨areaIndex (1,3,8),true,(8247/25000)⟩⟩,
   .regular ⟨.polynomial 24,[47, 12, 7],⟨areaIndex (1,5,9),true,(6013/12500)⟩⟩, .regular ⟨.polynomial 26,[22, 217, 62],⟨areaIndex (2,3,8),true,(334197/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(334197/1000000)⟩, ⟨areaIndex (1,5,9),true,(6013/12500)⟩, ⟨areaIndex (1,3,8),true,(8247/25000)⟩,
   ⟨areaIndex (0,3,4),true,(77311/250000)⟩, ⟨areaIndex (0,2,9),true,(13139/40000)⟩, ⟨areaIndex (0,2,3),true,(370201/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(21531/62500)⟩, ⟨areaIndex (0,1,3),true,(389737/1000000)⟩, ⟨areaIndex (5,8,9),true,(132367/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(150793/1000000)⟩, ⟨areaIndex (4,7,9),true,(14461/100000)⟩, ⟨areaIndex (1,7,8),true,(26657/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[15, 58, 9],⟨areaIndex (2,5,9),true,(449753/1000000)⟩⟩, .regular ⟨.polynomial 29,[22, 20, 205],⟨areaIndex (3,4,9),true,(349421/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[212, 21, 10],⟨areaIndex (3,5,9),true,(375419/1000000)⟩⟩, .regular ⟨.polynomial 32,[41],⟨areaIndex (2,4,5),false,(59283/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[203, 18, 242, 56, 7, 44, 2],⟨areaIndex (3,4,7),true,(37137/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[204, 19, 243, 57, 247, 7, 24],⟨areaIndex (3,7,8),true,(68221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[205, 20, 244, 58, 53, 49, 14],⟨areaIndex (5,7,8),true,(5927/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, true⟩,[205, 65, 245, 24, 27, 19, 211],⟨areaIndex (4,7,8),true,(26411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[204, 218, 55, 250, 246, 216, 17],⟨areaIndex (7,8,9),true,(12411/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[204, 4, 59, 240, 259, 43, 250],⟨areaIndex (0,5,7),true,(5883/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[205, 5, 60, 241, 205],⟨areaIndex (1,4,7),false,(85363/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[206, 6, 61, 242, 248, 49],⟨areaIndex (2,3,7),true,(112177/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(112177/1000000)⟩, ⟨areaIndex (1,4,7),false,(85363/200000)⟩, ⟨areaIndex (0,5,7),true,(5883/40000)⟩,
   ⟨areaIndex (7,8,9),true,(12411/125000)⟩, ⟨areaIndex (4,7,8),true,(26411/250000)⟩, ⟨areaIndex (5,7,8),true,(5927/40000)⟩,
   ⟨areaIndex (3,7,8),true,(68221/500000)⟩, ⟨areaIndex (3,4,7),true,(37137/100000)⟩, ⟨areaIndex (2,4,5),false,(59283/200000)⟩,
   ⟨areaIndex (3,5,9),true,(375419/1000000)⟩, ⟨areaIndex (3,4,9),true,(349421/1000000)⟩, ⟨areaIndex (2,5,9),true,(449753/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[68, 6, 23, 243, 246, 234, 40],⟨areaIndex (2,7,9),true,(1273/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[201, 8, 29, 1, 161, 228],⟨areaIndex (3,5,7),false,(155209/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[202, 35, 26, 14, 251, 209],⟨areaIndex (1,3,8),false,(601163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[163, 225, 57, 15, 203, 236],⟨areaIndex (2,4,8),false,(83679/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[164, 226, 58, 16, 54, 231],⟨areaIndex (3,4,8),true,(106409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[49, 11, 235, 5, 269, 24, 63],⟨areaIndex (0,1,7),true,(31397/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[50, 12, 236, 6, 265, 21, 38],⟨areaIndex (0,4,7),true,(162229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[51, 13, 237, 7, 44, 59, 32],⟨areaIndex (1,4,7),true,(214717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[52, 14, 238, 8, 44, 59, 63],⟨areaIndex (1,5,7),true,(237091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[54, 13, 15, 4, 55, 262, 11],⟨areaIndex (0,5,8),true,(28859/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[203, 226, 41, 5, 29, 273, 28],⟨areaIndex (0,1,8),true,(45649/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[204, 227, 42, 6, 28, 270, 27],⟨areaIndex (0,2,8),true,(2383/10000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(2383/10000)⟩, ⟨areaIndex (0,1,8),true,(45649/250000)⟩, ⟨areaIndex (0,5,8),true,(28859/200000)⟩,
   ⟨areaIndex (1,5,7),true,(237091/1000000)⟩, ⟨areaIndex (1,4,7),true,(214717/1000000)⟩, ⟨areaIndex (0,4,7),true,(162229/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(31397/200000)⟩, ⟨areaIndex (3,4,8),true,(106409/1000000)⟩, ⟨areaIndex (2,4,8),false,(83679/200000)⟩,
   ⟨areaIndex (1,3,8),false,(601163/1000000)⟩, ⟨areaIndex (3,5,7),false,(155209/250000)⟩, ⟨areaIndex (2,7,9),true,(1273/10000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[205, 228, 43, 7, 42, 5, 262],⟨areaIndex (0,7,8),true,(115507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[206, 229, 44, 8, 64, 254, 26],⟨areaIndex (1,5,8),true,(125981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[207, 230, 45, 9, 63, 247, 25],⟨areaIndex (2,5,8),true,(122907/500000)⟩⟩, .regular ⟨.polynomial 33,[38, 19],⟨areaIndex (1,3,4),true,(359561/500000)⟩⟩,
   .regular ⟨.polynomial 34,[39, 21],⟨areaIndex (1,3,5),true,(761653/1000000)⟩⟩, .regular ⟨.polynomial 35,[247, 21],⟨areaIndex (2,3,4),true,(352747/500000)⟩⟩,
   .regular ⟨.polynomial 36,[248, 23],⟨areaIndex (2,3,5),true,(29921/40000)⟩⟩, .regular ⟨.polynomial 37,[13, 49, 262],⟨areaIndex (0,1,3),true,(399247/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[274, 52, 15],⟨areaIndex (0,3,4),true,(77321/250000)⟩⟩, .regular ⟨.polynomial 39,[275, 11, 243],⟨areaIndex (0,3,5),true,(66059/200000)⟩⟩,
   .regular ⟨.polynomial 40,[229, 265, 14],⟨areaIndex (3,4,7),false,(145867/250000)⟩⟩, .regular ⟨.polynomial 43,[183, 8, 245],⟨areaIndex (2,3,8),false,(284093/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(284093/500000)⟩, ⟨areaIndex (3,4,7),false,(145867/250000)⟩, ⟨areaIndex (0,3,5),true,(66059/200000)⟩,
   ⟨areaIndex (0,3,4),true,(77321/250000)⟩, ⟨areaIndex (0,1,3),true,(399247/1000000)⟩, ⟨areaIndex (2,3,5),true,(29921/40000)⟩,
   ⟨areaIndex (2,3,4),true,(352747/500000)⟩, ⟨areaIndex (1,3,5),true,(761653/1000000)⟩, ⟨areaIndex (1,3,4),true,(359561/500000)⟩,
   ⟨areaIndex (2,5,8),true,(122907/500000)⟩, ⟨areaIndex (1,5,8),true,(125981/500000)⟩, ⟨areaIndex (0,7,8),true,(115507/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 44,[24, 254, 30],⟨areaIndex (2,3,8),true,(341619/1000000)⟩⟩, .regular ⟨.polynomial 45,[53, 24, 47],⟨areaIndex (2,4,9),true,(421683/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[53, 25, 47],⟨areaIndex (2,5,9),true,(112893/250000)⟩⟩, .regular ⟨.polynomial 46,[257, 26, 30],⟨areaIndex (2,8,9),true,(79897/250000)⟩⟩,
   .regular ⟨.polynomial 47,[23, 59, 244],⟨areaIndex (3,4,9),true,(349461/1000000)⟩⟩, .regular ⟨.polynomial 1,[293, 13, 292, 278, 243],⟨areaIndex (1,2,4),true,(5167/50000)⟩⟩,
   .regular ⟨.polynomial 50,[294, 13, 292, 279, 244],⟨areaIndex (1,2,5),true,(53337/500000)⟩⟩, .regular ⟨.polynomial 64,[11, 272, 293, 15, 237],⟨areaIndex (0,1,4),true,(2229/20000)⟩⟩,
   .regular ⟨.polynomial 51,[281, 41, 15, 266, 192],⟨areaIndex (1,3,9),true,(11659/100000)⟩⟩, .regular ⟨.polynomial 4,[15, 255, 8, 260, 193],⟨areaIndex (3,4,8),true,(53683/500000)⟩⟩,
   .regular ⟨.polynomial 52,[293, 253, 287, 58, 42],⟨areaIndex (0,4,8),true,(112537/1000000)⟩⟩, .regular ⟨.polynomial 65,[268, 251, 9, 254, 31],⟨areaIndex (4,5,9),true,(58959/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(58959/500000)⟩, ⟨areaIndex (0,4,8),true,(112537/1000000)⟩, ⟨areaIndex (3,4,8),true,(53683/500000)⟩,
   ⟨areaIndex (1,3,9),true,(11659/100000)⟩, ⟨areaIndex (0,1,4),true,(2229/20000)⟩, ⟨areaIndex (1,2,5),true,(53337/500000)⟩,
   ⟨areaIndex (1,2,4),true,(5167/50000)⟩, ⟨areaIndex (3,4,9),true,(349461/1000000)⟩, ⟨areaIndex (2,8,9),true,(79897/250000)⟩,
   ⟨areaIndex (2,5,9),true,(112893/250000)⟩, ⟨areaIndex (2,4,9),true,(421683/1000000)⟩, ⟨areaIndex (2,3,8),true,(341619/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 66,[298, 17, 14, 5, 242],⟨areaIndex (0,2,5),true,(105871/1000000)⟩⟩, .regular ⟨.polynomial 67,[285, 44, 280, 65, 38],⟨areaIndex (2,3,7),true,(113553/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 254, 10, 4, 34],⟨areaIndex (3,8,9),true,(31589/200000)⟩⟩, .regular ⟨.polynomial 53,[23, 289, 10, 33, 6, 32, 241],⟨areaIndex (0,3,7),true,(78913/500000)⟩⟩,
   .regular ⟨.polynomial 54,[270, 20, 27, 289, 28, 283, 37],⟨areaIndex (0,2,7),true,(116497/1000000)⟩⟩, .regular ⟨.polynomial 9,[45, 290, 271, 25, 65, 284, 38],⟨areaIndex (2,4,7),true,(153053/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 291, 272, 25, 27, 285, 39],⟨areaIndex (2,5,7),true,(178777/1000000)⟩⟩, .regular ⟨.polynomial 62,[52, 291, 16, 286, 277, 34, 203],⟨areaIndex (1,7,9),true,(54553/500000)⟩⟩,
   .regular ⟨.polynomial 68,[263, 278, 260, 25, 8, 19, 244],⟨areaIndex (5,8,9),true,(68361/500000)⟩⟩, .regular ⟨.polynomial 63,[37, 267, 49, 28, 68, 272, 43],⟨areaIndex (1,4,8),true,(88871/500000)⟩⟩,
   .regular ⟨.polynomial 15,[262, 27, 18, 273, 20, 268, 238],⟨areaIndex (2,4,8),true,(5237/31250)⟩⟩, .regular ⟨.polynomial 56,[296, 52, 30, 277, 16, 53, 207],⟨areaIndex (1,7,8),true,(109337/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(109337/1000000)⟩, ⟨areaIndex (2,4,8),true,(5237/31250)⟩, ⟨areaIndex (1,4,8),true,(88871/500000)⟩,
   ⟨areaIndex (5,8,9),true,(68361/500000)⟩, ⟨areaIndex (1,7,9),true,(54553/500000)⟩, ⟨areaIndex (2,5,7),true,(178777/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(153053/1000000)⟩, ⟨areaIndex (0,2,7),true,(116497/1000000)⟩, ⟨areaIndex (0,3,7),true,(78913/500000)⟩,
   ⟨areaIndex (3,8,9),true,(31589/200000)⟩, ⟨areaIndex (2,3,7),true,(113553/1000000)⟩, ⟨areaIndex (0,2,5),true,(105871/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 18,[32, 298, 27, 4, 16, 268, 262],⟨areaIndex (4,7,9),true,(74479/500000)⟩⟩, .regular ⟨.polynomial 19,[32, 299, 27, 5, 311, 269, 263],⟨areaIndex (5,7,9),true,(969/6250)⟩⟩,
   .regular ⟨.polynomial 69,[30, 262, 256],⟨areaIndex (0,3,5),false,(105797/125000)⟩⟩, .regular ⟨.polynomial 21,[45, 11, 294],⟨areaIndex (0,1,3),true,(407811/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[46, 302, 8],⟨areaIndex (0,1,9),true,(359091/1000000)⟩⟩, .regular ⟨.polynomial 22,[12, 13, 15],⟨areaIndex (0,2,3),true,(96969/250000)⟩⟩,
   .regular ⟨.polynomial 58,[13, 304, 53],⟨areaIndex (0,2,9),true,(336797/1000000)⟩⟩, .regular ⟨.polynomial 23,[309, 20, 21],⟨areaIndex (0,3,4),true,(312903/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[299, 8, 62],⟨areaIndex (1,3,8),true,(338779/1000000)⟩⟩, .regular ⟨.polynomial 24,[48, 13, 7],⟨areaIndex (1,5,9),true,(501237/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[218, 20, 15],⟨areaIndex (3,5,7),false,(61467/100000)⟩⟩, .regular ⟨.polynomial 26,[21, 289, 65],⟨areaIndex (2,3,8),true,(68599/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(68599/200000)⟩, ⟨areaIndex (3,5,7),false,(61467/100000)⟩, ⟨areaIndex (1,5,9),true,(501237/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(338779/1000000)⟩, ⟨areaIndex (0,3,4),true,(312903/1000000)⟩, ⟨areaIndex (0,2,9),true,(336797/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(96969/250000)⟩, ⟨areaIndex (0,1,9),true,(359091/1000000)⟩, ⟨areaIndex (0,1,3),true,(407811/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(105797/125000)⟩, ⟨areaIndex (5,7,9),true,(969/6250)⟩, ⟨areaIndex (4,7,9),true,(74479/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 27,[18, 59, 11],⟨areaIndex (2,4,9),true,(429311/1000000)⟩⟩, .regular ⟨.polynomial 28,[18, 60, 11],⟨areaIndex (2,5,9),true,(461117/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[28, 23, 278],⟨areaIndex (3,4,9),true,(358311/1000000)⟩⟩, .regular ⟨.polynomial 30,[285, 24, 18],⟨areaIndex (3,5,9),true,(387667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[275, 20, 314, 58, 8, 48, 1],⟨areaIndex (3,4,7),true,(376983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[276, 21, 315, 59, 43, 48, 1],⟨areaIndex (3,5,7),true,(50049/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[277, 22, 316, 60, 320, 9, 27],⟨areaIndex (3,7,8),true,(28033/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[278, 23, 317, 61, 32, 21, 283],⟨areaIndex (4,7,8),true,(107287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[279, 24, 318, 62, 58, 54, 23],⟨areaIndex (5,7,8),true,(76597/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[18, 291, 59, 323, 319, 289, 19],⟨areaIndex (7,8,9),true,(12477/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[277, 5, 62, 313, 277],⟨areaIndex (1,4,7),false,(210601/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[278, 6, 63, 314, 317, 305, 10],⟨areaIndex (2,7,9),true,(25619/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(25619/200000)⟩, ⟨areaIndex (1,4,7),false,(210601/500000)⟩, ⟨areaIndex (7,8,9),true,(12477/125000)⟩,
   ⟨areaIndex (5,7,8),true,(76597/500000)⟩, ⟨areaIndex (4,7,8),true,(107287/1000000)⟩, ⟨areaIndex (3,7,8),true,(28033/200000)⟩,
   ⟨areaIndex (3,5,7),true,(50049/125000)⟩, ⟨areaIndex (3,4,7),true,(376983/1000000)⟩, ⟨areaIndex (3,5,9),true,(387667/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(358311/1000000)⟩, ⟨areaIndex (2,5,9),true,(461117/1000000)⟩, ⟨areaIndex (2,4,9),true,(429311/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[272, 38, 25, 12, 321, 279],⟨areaIndex (1,3,8),false,(11939/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[233, 7, 30, 35, 233],⟨areaIndex (2,5,7),false,(78611/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[234, 296, 59, 14, 234],⟨areaIndex (2,5,8),false,(94201/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[235, 297, 60, 15, 57, 302],⟨areaIndex (3,4,8),true,(107507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[52, 9, 306, 38, 340, 24, 65],⟨areaIndex (0,1,7),true,(162433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[53, 10, 307, 39, 336, 21, 42],⟨areaIndex (0,4,7),true,(41363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[54, 11, 308, 40, 41, 56, 68],⟨areaIndex (0,5,7),true,(150283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[55, 12, 309, 41, 49, 63, 33],⟨areaIndex (1,4,7),true,(218999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[56, 13, 310, 42, 49, 63, 66],⟨areaIndex (1,5,7),true,(60729/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[58, 13, 14, 5, 59, 334, 2],⟨areaIndex (0,5,8),true,(36797/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[275, 298, 43, 6, 30, 50, 29],⟨areaIndex (0,1,8),true,(7581/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[276, 299, 44, 7, 29, 342, 28],⟨areaIndex (0,2,8),true,(24217/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(24217/100000)⟩, ⟨areaIndex (0,1,8),true,(7581/40000)⟩, ⟨areaIndex (0,5,8),true,(36797/250000)⟩,
   ⟨areaIndex (1,5,7),true,(60729/250000)⟩, ⟨areaIndex (1,4,7),true,(218999/1000000)⟩, ⟨areaIndex (0,5,7),true,(150283/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(41363/250000)⟩, ⟨areaIndex (0,1,7),true,(162433/1000000)⟩, ⟨areaIndex (3,4,8),true,(107507/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(94201/200000)⟩, ⟨areaIndex (2,5,7),false,(78611/200000)⟩, ⟨areaIndex (1,3,8),false,(11939/20000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[277, 300, 45, 8, 44, 6, 334],⟨areaIndex (0,7,8),true,(3693/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[278, 301, 46, 9, 68, 326, 27],⟨areaIndex (1,5,8),true,(4017/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[279, 302, 47, 10, 67, 319, 24],⟨areaIndex (2,5,8),true,(249047/1000000)⟩⟩, .regular ⟨.polynomial 33,[39, 19],⟨areaIndex (1,3,4),true,(361737/500000)⟩⟩,
   .regular ⟨.polynomial 34,[40, 19],⟨areaIndex (1,3,5),true,(769381/1000000)⟩⟩, .regular ⟨.polynomial 35,[319, 21],⟨areaIndex (2,3,4),true,(707137/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[320, 21],⟨areaIndex (2,3,5),true,(188261/250000)⟩⟩, .regular ⟨.polynomial 37,[14, 51, 334],⟨areaIndex (0,1,3),true,(413259/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[346, 57, 16],⟨areaIndex (0,3,4),true,(78261/250000)⟩⟩, .regular ⟨.polynomial 39,[347, 11, 315],⟨areaIndex (0,3,5),true,(83297/250000)⟩⟩,
   .regular ⟨.polynomial 40,[301, 337, 14],⟨areaIndex (3,4,7),false,(289593/500000)⟩⟩, .regular ⟨.polynomial 43,[255, 8, 317],⟨areaIndex (2,3,8),false,(564953/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(564953/1000000)⟩, ⟨areaIndex (3,4,7),false,(289593/500000)⟩, ⟨areaIndex (0,3,5),true,(83297/250000)⟩,
   ⟨areaIndex (0,3,4),true,(78261/250000)⟩, ⟨areaIndex (0,1,3),true,(413259/1000000)⟩, ⟨areaIndex (2,3,5),true,(188261/250000)⟩,
   ⟨areaIndex (2,3,4),true,(707137/1000000)⟩, ⟨areaIndex (1,3,5),true,(769381/1000000)⟩, ⟨areaIndex (1,3,4),true,(361737/500000)⟩,
   ⟨areaIndex (2,5,8),true,(249047/1000000)⟩, ⟨areaIndex (1,5,8),true,(4017/15625)⟩, ⟨areaIndex (0,7,8),true,(3693/31250)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 44,[58, 326, 29],⟨areaIndex (2,3,8),true,(173359/500000)⟩⟩, .regular ⟨.polynomial 45,[55, 25, 48],⟨areaIndex (2,4,9),true,(215053/500000)⟩⟩,
   .regular ⟨.polynomial 61,[55, 26, 48],⟨areaIndex (2,5,9),true,(57739/125000)⟩⟩, .regular ⟨.polynomial 46,[329, 27, 29],⟨areaIndex (2,8,9),true,(320911/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[24, 61, 316],⟨areaIndex (3,4,9),true,(89613/250000)⟩⟩, .regular ⟨.polynomial 1,[365, 13, 69, 350, 315],⟨areaIndex (1,2,4),true,(26053/250000)⟩⟩,
   .regular ⟨.polynomial 50,[366, 13, 364, 351, 316],⟨areaIndex (1,2,5),true,(107639/1000000)⟩⟩, .regular ⟨.polynomial 64,[11, 344, 365, 15, 309],⟨areaIndex (0,1,4),true,(113399/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[353, 40, 15, 338, 264],⟨areaIndex (1,3,9),true,(59319/500000)⟩⟩, .regular ⟨.polynomial 4,[15, 327, 8, 332, 265],⟨areaIndex (3,4,8),true,(108057/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[368, 15, 12, 3, 312],⟨areaIndex (0,2,5),true,(106979/1000000)⟩⟩, .regular ⟨.polynomial 71,[340, 62, 8, 326, 32],⟨areaIndex (4,5,9),true,(122791/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(122791/1000000)⟩, ⟨areaIndex (0,2,5),true,(106979/1000000)⟩, ⟨areaIndex (3,4,8),true,(108057/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(59319/500000)⟩, ⟨areaIndex (0,1,4),true,(113399/1000000)⟩, ⟨areaIndex (1,2,5),true,(107639/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(26053/250000)⟩, ⟨areaIndex (3,4,9),true,(89613/250000)⟩, ⟨areaIndex (2,8,9),true,(320911/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(57739/125000)⟩, ⟨areaIndex (2,4,9),true,(215053/500000)⟩, ⟨areaIndex (2,3,8),true,(173359/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 67,[356, 43, 351, 66, 37],⟨areaIndex (2,3,7),true,(11703/100000)⟩⟩, .regular ⟨.polynomial 72,[0, 40, 339, 43, 35],⟨areaIndex (3,7,8),true,(35087/250000)⟩⟩,
   .regular ⟨.polynomial 73,[13, 65, 10, 332, 35],⟨areaIndex (3,8,9),true,(20501/125000)⟩⟩, .regular ⟨.polynomial 53,[23, 361, 10, 34, 6, 33, 313],⟨areaIndex (0,3,7),true,(162857/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[342, 20, 27, 361, 28, 355, 39],⟨areaIndex (0,2,7),true,(120521/1000000)⟩⟩, .regular ⟨.polynomial 9,[45, 362, 343, 25, 66, 356, 40],⟨areaIndex (2,4,7),true,(77767/500000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 363, 344, 25, 27, 357, 41],⟨areaIndex (2,5,7),true,(182529/1000000)⟩⟩, .regular ⟨.polynomial 62,[51, 363, 16, 358, 349, 34, 275],⟨areaIndex (1,7,9),true,(112019/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[335, 350, 332, 25, 8, 19, 316],⟨areaIndex (5,8,9),true,(139903/1000000)⟩⟩, .regular ⟨.polynomial 63,[37, 339, 49, 28, 69, 344, 58],⟨areaIndex (1,4,8),true,(5749/31250)⟩⟩,
   .regular ⟨.polynomial 15,[334, 27, 18, 345, 20, 340, 310],⟨areaIndex (2,4,8),true,(33849/200000)⟩⟩, .regular ⟨.polynomial 74,[65, 338, 25, 0, 12, 13, 279],⟨areaIndex (0,4,8),true,(1792/15625)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(1792/15625)⟩, ⟨areaIndex (2,4,8),true,(33849/200000)⟩, ⟨areaIndex (1,4,8),true,(5749/31250)⟩,
   ⟨areaIndex (5,8,9),true,(139903/1000000)⟩, ⟨areaIndex (1,7,9),true,(112019/1000000)⟩, ⟨areaIndex (2,5,7),true,(182529/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(77767/500000)⟩, ⟨areaIndex (0,2,7),true,(120521/1000000)⟩, ⟨areaIndex (0,3,7),true,(162857/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(20501/125000)⟩, ⟨areaIndex (3,7,8),true,(35087/250000)⟩, ⟨areaIndex (2,3,7),true,(11703/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 56,[369, 51, 31, 350, 17, 10, 280],⟨areaIndex (1,7,8),true,(27813/250000)⟩⟩, .regular ⟨.polynomial 18,[33, 371, 28, 5, 17, 341, 335],⟨areaIndex (4,7,9),true,(151519/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[33, 372, 28, 6, 384, 342, 336],⟨areaIndex (5,7,9),true,(157731/1000000)⟩⟩, .regular ⟨.polynomial 21,[46, 11, 366],⟨areaIndex (0,1,3),true,(41829/100000)⟩⟩,
   .regular ⟨.polynomial 57,[47, 374, 8],⟨areaIndex (0,1,9),true,(91863/250000)⟩⟩, .regular ⟨.polynomial 22,[12, 13, 16],⟨areaIndex (0,2,3),true,(50051/125000)⟩⟩,
   .regular ⟨.polynomial 58,[13, 376, 54],⟨areaIndex (0,2,9),true,(21351/62500)⟩⟩, .regular ⟨.polynomial 23,[381, 7, 21],⟨areaIndex (0,3,4),true,(63149/200000)⟩⟩,
   .regular ⟨.polynomial 60,[371, 7, 18],⟨areaIndex (1,3,8),true,(1723/5000)⟩⟩, .regular ⟨.polynomial 24,[48, 13, 6],⟨areaIndex (1,5,9),true,(256333/500000)⟩⟩,
   .regular ⟨.polynomial 70,[290, 21, 15],⟨areaIndex (3,5,7),false,(607441/1000000)⟩⟩, .regular ⟨.polynomial 26,[22, 361, 21],⟨areaIndex (2,3,8),true,(175189/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(175189/500000)⟩, ⟨areaIndex (3,5,7),false,(607441/1000000)⟩, ⟨areaIndex (1,5,9),true,(256333/500000)⟩,
   ⟨areaIndex (1,3,8),true,(1723/5000)⟩, ⟨areaIndex (0,3,4),true,(63149/200000)⟩, ⟨areaIndex (0,2,9),true,(21351/62500)⟩,
   ⟨areaIndex (0,2,3),true,(50051/125000)⟩, ⟨areaIndex (0,1,9),true,(91863/250000)⟩, ⟨areaIndex (0,1,3),true,(41829/100000)⟩,
   ⟨areaIndex (5,7,9),true,(157731/1000000)⟩, ⟨areaIndex (4,7,9),true,(151519/1000000)⟩, ⟨areaIndex (1,7,8),true,(27813/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 27,[18, 60, 10],⟨areaIndex (2,4,9),true,(108787/250000)⟩⟩, .regular ⟨.polynomial 28,[18, 61, 10],⟨areaIndex (2,5,9),true,(93671/200000)⟩⟩,
   .regular ⟨.polynomial 29,[28, 23, 350],⟨areaIndex (3,4,9),true,(73013/200000)⟩⟩, .regular ⟨.polynomial 30,[357, 24, 18],⟨areaIndex (3,5,9),true,(396911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[347, 20, 386, 59, 8, 48, 1],⟨areaIndex (3,4,7),true,(190643/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[348, 21, 387, 60, 43, 48, 1],⟨areaIndex (3,5,7),true,(101461/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[349, 22, 388, 61, 392, 9, 27],⟨areaIndex (3,7,8),true,(2232/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[350, 23, 389, 62, 19, 21, 355],⟨areaIndex (4,7,8),true,(108539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[351, 24, 390, 63, 58, 54, 23],⟨areaIndex (5,7,8),true,(78309/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[348, 4, 61, 384, 348],⟨areaIndex (1,4,7),false,(416899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[349, 5, 62, 385, 388, 376, 9],⟨areaIndex (2,7,9),true,(25741/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[343, 37, 24, 11, 392, 350],⟨areaIndex (1,3,8),false,(297229/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(297229/500000)⟩, ⟨areaIndex (2,7,9),true,(25741/200000)⟩, ⟨areaIndex (1,4,7),false,(416899/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(78309/500000)⟩, ⟨areaIndex (4,7,8),true,(108539/1000000)⟩, ⟨areaIndex (3,7,8),true,(2232/15625)⟩,
   ⟨areaIndex (3,5,7),true,(101461/250000)⟩, ⟨areaIndex (3,4,7),true,(190643/500000)⟩, ⟨areaIndex (3,5,9),true,(396911/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(73013/200000)⟩, ⟨areaIndex (2,5,9),true,(93671/200000)⟩, ⟨areaIndex (2,4,9),true,(108787/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[304, 6, 29, 35, 304],⟨areaIndex (2,5,7),false,(192063/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[305, 367, 58, 13, 305],⟨areaIndex (2,5,8),false,(231811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[306, 368, 59, 14, 56, 373],⟨areaIndex (3,4,8),true,(108433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[51, 8, 377, 38, 411, 23, 64],⟨areaIndex (0,1,7),true,(83271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[52, 9, 378, 39, 407, 20, 28],⟨areaIndex (0,4,7),true,(167863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[53, 10, 379, 40, 42, 55, 67],⟨areaIndex (0,5,7),true,(30509/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[54, 11, 380, 41, 48, 62, 32],⟨areaIndex (1,4,7),true,(222673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[55, 12, 381, 42, 48, 62, 65],⟨areaIndex (1,5,7),true,(24753/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[57, 12, 13, 5, 58, 405, 2],⟨areaIndex (0,5,8),true,(74579/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[346, 369, 42, 6, 29, 49, 28],⟨areaIndex (0,1,8),true,(3879/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[347, 370, 43, 7, 28, 413, 27],⟨areaIndex (0,2,8),true,(244793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[348, 371, 44, 8, 43, 6, 405],⟨areaIndex (0,7,8),true,(120053/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(120053/1000000)⟩, ⟨areaIndex (0,2,8),true,(244793/1000000)⟩, ⟨areaIndex (0,1,8),true,(3879/20000)⟩,
   ⟨areaIndex (0,5,8),true,(74579/500000)⟩, ⟨areaIndex (1,5,7),true,(24753/100000)⟩, ⟨areaIndex (1,4,7),true,(222673/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(30509/200000)⟩, ⟨areaIndex (0,4,7),true,(167863/1000000)⟩, ⟨areaIndex (0,1,7),true,(83271/500000)⟩,
   ⟨areaIndex (3,4,8),true,(108433/1000000)⟩, ⟨areaIndex (2,5,8),false,(231811/500000)⟩, ⟨areaIndex (2,5,7),false,(192063/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[349, 372, 45, 9, 67, 397, 26],⟨areaIndex (1,5,8),true,(260433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[350, 373, 46, 10, 66, 390, 23],⟨areaIndex (2,5,8),true,(251321/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[37, 18],⟨areaIndex (1,3,4),true,(726641/1000000)⟩⟩, .regular ⟨.polynomial 34,[38, 18],⟨areaIndex (1,3,5),true,(2421/3125)⟩⟩,
   .regular ⟨.polynomial 35,[390, 20],⟨areaIndex (2,3,4),true,(708389/1000000)⟩⟩, .regular ⟨.polynomial 36,[391, 20],⟨areaIndex (2,3,5),true,(189117/250000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 50, 405],⟨areaIndex (0,1,3),true,(422399/1000000)⟩⟩, .regular ⟨.polynomial 38,[417, 43, 16],⟨areaIndex (0,3,4),true,(316121/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[418, 11, 386],⟨areaIndex (0,3,5),true,(167579/500000)⟩⟩, .regular ⟨.polynomial 40,[372, 408, 14],⟨areaIndex (3,4,7),false,(71939/125000)⟩⟩,
   .regular ⟨.polynomial 43,[326, 8, 388],⟨areaIndex (2,3,8),false,(562679/1000000)⟩⟩, .regular ⟨.polynomial 44,[58, 397, 28],⟨areaIndex (2,3,8),true,(176439/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(176439/500000)⟩, ⟨areaIndex (2,3,8),false,(562679/1000000)⟩, ⟨areaIndex (3,4,7),false,(71939/125000)⟩,
   ⟨areaIndex (0,3,5),true,(167579/500000)⟩, ⟨areaIndex (0,3,4),true,(316121/1000000)⟩, ⟨areaIndex (0,1,3),true,(422399/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(189117/250000)⟩, ⟨areaIndex (2,3,4),true,(708389/1000000)⟩, ⟨areaIndex (1,3,5),true,(2421/3125)⟩,
   ⟨areaIndex (1,3,4),true,(726641/1000000)⟩, ⟨areaIndex (2,5,8),true,(251321/1000000)⟩, ⟨areaIndex (1,5,8),true,(260433/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 61,[53, 25, 45],⟨areaIndex (2,5,9),true,(93793/200000)⟩⟩, .regular ⟨.polynomial 47,[22, 58, 385],⟨areaIndex (3,4,9),true,(365441/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[434, 11, 66, 419, 384],⟨areaIndex (1,2,4),true,(2097/20000)⟩⟩, .regular ⟨.polynomial 50,[435, 11, 433, 420, 385],⟨areaIndex (1,2,5),true,(21661/200000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 413, 434, 13, 378],⟨areaIndex (0,1,4),true,(114701/1000000)⟩⟩, .regular ⟨.polynomial 51,[422, 37, 13, 407, 333],⟨areaIndex (1,3,9),true,(60067/500000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 396, 6, 401, 334],⟨areaIndex (3,4,8),true,(108817/1000000)⟩⟩, .regular ⟨.polynomial 66,[437, 13, 10, 3, 381],⟨areaIndex (0,2,5),true,(107741/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[409, 59, 7, 395, 30],⟨areaIndex (4,5,9),true,(126907/1000000)⟩⟩, .regular ⟨.polynomial 67,[425, 40, 420, 63, 35],⟨areaIndex (2,3,7),true,(119751/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[0, 37, 408, 40, 33],⟨areaIndex (3,7,8),true,(147083/1000000)⟩⟩, .regular ⟨.polynomial 53,[20, 429, 9, 31, 5, 30, 381],⟨areaIndex (0,3,7),true,(166749/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(166749/1000000)⟩, ⟨areaIndex (3,7,8),true,(147083/1000000)⟩, ⟨areaIndex (2,3,7),true,(119751/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(126907/1000000)⟩, ⟨areaIndex (0,2,5),true,(107741/1000000)⟩, ⟨areaIndex (3,4,8),true,(108817/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(60067/500000)⟩, ⟨areaIndex (0,1,4),true,(114701/1000000)⟩, ⟨areaIndex (1,2,5),true,(21661/200000)⟩,
   ⟨areaIndex (1,2,4),true,(2097/20000)⟩, ⟨areaIndex (3,4,9),true,(365441/1000000)⟩, ⟨areaIndex (2,5,9),true,(93793/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 54,[410, 17, 24, 429, 25, 423, 36],⟨areaIndex (0,2,7),true,(3079/25000)⟩⟩, .regular ⟨.polynomial 9,[41, 430, 411, 22, 62, 424, 37],⟨areaIndex (2,4,7),true,(157137/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[41, 431, 412, 22, 24, 425, 38],⟨areaIndex (2,5,7),true,(185021/1000000)⟩⟩, .regular ⟨.polynomial 62,[47, 431, 14, 426, 417, 31, 343],⟨areaIndex (1,7,9),true,(28541/250000)⟩⟩,
   .regular ⟨.polynomial 68,[403, 418, 400, 22, 7, 16, 384],⟨areaIndex (5,8,9),true,(142819/1000000)⟩⟩, .regular ⟨.polynomial 75,[407, 42, 0, 7, 49, 415, 40],⟨areaIndex (3,8,9),true,(171779/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[35, 408, 46, 26, 65, 413, 55],⟨areaIndex (1,4,8),true,(189553/1000000)⟩⟩, .regular ⟨.polynomial 76,[5, 409, 47, 25, 417, 414, 56],⟨areaIndex (2,4,8),true,(173463/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[62, 407, 23, 0, 12, 13, 348],⟨areaIndex (0,4,8),true,(118081/1000000)⟩⟩, .regular ⟨.polynomial 77,[11, 4, 46, 411, 423, 48, 43],⟨areaIndex (3,7,9),true,(94123/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[439, 49, 30, 420, 18, 11, 350],⟨areaIndex (1,7,8),true,(56529/500000)⟩⟩, .regular ⟨.polynomial 18,[32, 441, 27, 7, 18, 1, 405],⟨areaIndex (4,7,9),true,(76811/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(76811/500000)⟩, ⟨areaIndex (1,7,8),true,(56529/500000)⟩, ⟨areaIndex (3,7,9),true,(94123/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(118081/1000000)⟩, ⟨areaIndex (2,4,8),true,(173463/1000000)⟩, ⟨areaIndex (1,4,8),true,(189553/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(171779/1000000)⟩, ⟨areaIndex (5,8,9),true,(142819/1000000)⟩, ⟨areaIndex (1,7,9),true,(28541/250000)⟩,
   ⟨areaIndex (2,5,7),true,(185021/1000000)⟩, ⟨areaIndex (2,4,7),true,(157137/1000000)⟩, ⟨areaIndex (0,2,7),true,(3079/25000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 19,[32, 442, 27, 8, 454, 2, 406],⟨areaIndex (5,7,9),true,(79899/500000)⟩⟩, .regular ⟨.polynomial 78,[30, 406, 400],⟨areaIndex (0,3,4),false,(768019/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[46, 14, 437],⟨areaIndex (0,1,3),true,(426291/1000000)⟩⟩, .regular ⟨.polynomial 57,[47, 445, 11],⟨areaIndex (0,1,9),true,(186853/500000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 16, 18],⟨areaIndex (0,2,3),true,(20483/50000)⟩⟩, .regular ⟨.polynomial 23,[451, 8, 22],⟨areaIndex (0,3,4),true,(159949/500000)⟩⟩,
   .regular ⟨.polynomial 60,[441, 7, 19],⟨areaIndex (1,3,8),true,(353141/1000000)⟩⟩, .regular ⟨.polynomial 24,[47, 15, 6],⟨areaIndex (1,5,9),true,(130373/250000)⟩⟩,
   .regular ⟨.polynomial 70,[360, 22, 17],⟨areaIndex (3,5,7),false,(150557/250000)⟩⟩, .regular ⟨.polynomial 26,[23, 431, 22],⟨areaIndex (2,3,8),true,(179917/500000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 59, 10],⟨areaIndex (2,4,9),true,(54933/125000)⟩⟩, .regular ⟨.polynomial 28,[20, 60, 10],⟨areaIndex (2,5,9),true,(118381/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(118381/250000)⟩, ⟨areaIndex (2,4,9),true,(54933/125000)⟩, ⟨areaIndex (2,3,8),true,(179917/500000)⟩,
   ⟨areaIndex (3,5,7),false,(150557/250000)⟩, ⟨areaIndex (1,5,9),true,(130373/250000)⟩, ⟨areaIndex (1,3,8),true,(353141/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(159949/500000)⟩, ⟨areaIndex (0,2,3),true,(20483/50000)⟩, ⟨areaIndex (0,1,9),true,(186853/500000)⟩,
   ⟨areaIndex (0,1,3),true,(426291/1000000)⟩, ⟨areaIndex (0,3,4),false,(768019/1000000)⟩, ⟨areaIndex (5,7,9),true,(79899/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 29,[29, 18, 420],⟨areaIndex (3,4,9),true,(93399/250000)⟩⟩, .regular ⟨.polynomial 30,[427, 19, 20],⟨areaIndex (3,5,9),true,(203799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[417, 22, 456, 58, 8, 47, 1],⟨areaIndex (3,4,7),true,(386637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[418, 23, 457, 59, 42, 47, 1],⟨areaIndex (3,5,7),true,(410707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[419, 24, 458, 60, 19, 21, 424],⟨areaIndex (4,7,8),true,(109899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[420, 25, 459, 61, 56, 52, 24],⟨areaIndex (5,7,8),true,(7973/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[417, 3, 59, 453, 417],⟨areaIndex (1,4,7),false,(102887/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[418, 4, 60, 454, 457, 445, 8],⟨areaIndex (2,7,9),true,(25831/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[412, 37, 24, 10, 461, 419],⟨areaIndex (1,3,8),false,(589257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[373, 5, 30, 35, 373],⟨areaIndex (2,5,7),false,(188271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[374, 436, 56, 12, 374],⟨areaIndex (2,5,8),false,(227083/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[375, 437, 57, 13, 54, 442],⟨areaIndex (3,4,8),true,(109531/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(109531/1000000)⟩, ⟨areaIndex (2,5,8),false,(227083/500000)⟩, ⟨areaIndex (2,5,7),false,(188271/500000)⟩,
   ⟨areaIndex (1,3,8),false,(589257/1000000)⟩, ⟨areaIndex (2,7,9),true,(25831/200000)⟩, ⟨areaIndex (1,4,7),false,(102887/250000)⟩,
   ⟨areaIndex (5,7,8),true,(7973/50000)⟩, ⟨areaIndex (4,7,8),true,(109899/1000000)⟩, ⟨areaIndex (3,5,7),true,(410707/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(386637/1000000)⟩, ⟨areaIndex (3,5,9),true,(203799/500000)⟩, ⟨areaIndex (3,4,9),true,(93399/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[49, 37, 446, 38, 480, 21, 62],⟨areaIndex (0,1,7),true,(169571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[50, 38, 447, 39, 476, 19, 28],⟨areaIndex (0,4,7),true,(171307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[51, 39, 448, 40, 42, 53, 65],⟨areaIndex (0,5,7),true,(154143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[52, 40, 449, 41, 48, 60, 32],⟨areaIndex (1,4,7),true,(112823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[53, 41, 450, 42, 48, 60, 63],⟨areaIndex (1,5,7),true,(125413/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[55, 12, 42, 5, 56, 474, 2],⟨areaIndex (0,5,8),true,(75439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[415, 438, 36, 6, 27, 49, 26],⟨areaIndex (0,1,8),true,(197333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[416, 439, 37, 7, 63, 464, 23],⟨areaIndex (1,5,8),true,(263181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[417, 440, 38, 8, 62, 457, 20],⟨areaIndex (2,5,8),true,(63291/250000)⟩⟩, .regular ⟨.polynomial 33,[34, 16],⟨areaIndex (1,3,4),true,(729807/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[35, 16],⟨areaIndex (1,3,5),true,(97421/125000)⟩⟩, .regular ⟨.polynomial 35,[457, 18],⟨areaIndex (2,3,4),true,(709749/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(709749/1000000)⟩, ⟨areaIndex (1,3,5),true,(97421/125000)⟩, ⟨areaIndex (1,3,4),true,(729807/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(63291/250000)⟩, ⟨areaIndex (1,5,8),true,(263181/1000000)⟩, ⟨areaIndex (0,1,8),true,(197333/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(75439/500000)⟩, ⟨areaIndex (1,5,7),true,(125413/500000)⟩, ⟨areaIndex (1,4,7),true,(112823/500000)⟩,
   ⟨areaIndex (0,5,7),true,(154143/1000000)⟩, ⟨areaIndex (0,4,7),true,(171307/1000000)⟩, ⟨areaIndex (0,1,7),true,(169571/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 36,[458, 18],⟨areaIndex (2,3,5),true,(75931/100000)⟩⟩, .regular ⟨.polynomial 37,[12, 49, 472],⟨areaIndex (0,1,3),true,(10733/25000)⟩⟩,
   .regular ⟨.polynomial 38,[484, 41, 14],⟨areaIndex (0,3,4),true,(80153/250000)⟩⟩, .regular ⟨.polynomial 39,[485, 9, 453],⟨areaIndex (0,3,5),true,(168439/500000)⟩⟩,
   .regular ⟨.polynomial 40,[439, 475, 12],⟨areaIndex (3,4,7),false,(572539/1000000)⟩⟩, .regular ⟨.polynomial 43,[393, 8, 455],⟨areaIndex (2,3,8),false,(140209/250000)⟩⟩,
   .regular ⟨.polynomial 61,[51, 22, 41],⟨areaIndex (2,5,9),true,(236987/500000)⟩⟩, .regular ⟨.polynomial 47,[19, 49, 451],⟨areaIndex (3,4,9),true,(37431/100000)⟩⟩,
   .regular ⟨.polynomial 1,[500, 10, 63, 485, 450],⟨areaIndex (1,2,4),true,(1647/15625)⟩⟩, .regular ⟨.polynomial 50,[501, 10, 499, 486, 451],⟨areaIndex (1,2,5),true,(21777/200000)⟩⟩,
   .regular ⟨.polynomial 64,[8, 479, 500, 12, 444],⟨areaIndex (0,1,4),true,(115759/1000000)⟩⟩, .regular ⟨.polynomial 51,[488, 33, 12, 473, 399],⟨areaIndex (1,3,9),true,(60853/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(60853/500000)⟩, ⟨areaIndex (0,1,4),true,(115759/1000000)⟩, ⟨areaIndex (1,2,5),true,(21777/200000)⟩,
   ⟨areaIndex (1,2,4),true,(1647/15625)⟩, ⟨areaIndex (3,4,9),true,(37431/100000)⟩, ⟨areaIndex (2,5,9),true,(236987/500000)⟩,
   ⟨areaIndex (2,3,8),false,(140209/250000)⟩, ⟨areaIndex (3,4,7),false,(572539/1000000)⟩, ⟨areaIndex (0,3,5),true,(168439/500000)⟩,
   ⟨areaIndex (0,3,4),true,(80153/250000)⟩, ⟨areaIndex (0,1,3),true,(10733/25000)⟩, ⟨areaIndex (2,3,5),true,(75931/100000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 4,[12, 462, 38, 467, 400],⟨areaIndex (3,4,8),true,(10967/100000)⟩⟩, .regular ⟨.polynomial 79,[500, 468, 494, 13, 47],⟨areaIndex (2,4,5),true,(109447/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[504, 13, 10, 4, 448],⟨areaIndex (0,2,5),true,(108393/1000000)⟩⟩, .regular ⟨.polynomial 71,[1, 58, 8, 462, 28],⟨areaIndex (4,5,9),true,(131473/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[492, 37, 487, 62, 33],⟨areaIndex (2,3,7),true,(122879/1000000)⟩⟩, .regular ⟨.polynomial 72,[0, 35, 475, 37, 31],⟨areaIndex (3,7,8),true,(6139/40000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 496, 10, 29, 6, 28, 448],⟨areaIndex (0,3,7),true,(21347/125000)⟩⟩, .regular ⟨.polynomial 9,[38, 496, 477, 21, 59, 490, 34],⟨areaIndex (2,4,7),true,(4997/31250)⟩⟩,
   .regular ⟨.polynomial 10,[38, 497, 478, 21, 23, 491, 35],⟨areaIndex (2,5,7),true,(188127/1000000)⟩⟩, .regular ⟨.polynomial 80,[468, 9, 465, 22, 5, 50, 456],⟨areaIndex (5,8,9),true,(146129/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[44, 498, 15, 493, 484, 29, 410],⟨areaIndex (1,7,9),true,(116111/1000000)⟩⟩, .regular ⟨.polynomial 81,[21, 3, 20, 499, 12, 6, 458],⟨areaIndex (0,2,7),true,(126451/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(126451/1000000)⟩, ⟨areaIndex (1,7,9),true,(116111/1000000)⟩, ⟨areaIndex (5,8,9),true,(146129/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(188127/1000000)⟩, ⟨areaIndex (2,4,7),true,(4997/31250)⟩, ⟨areaIndex (0,3,7),true,(21347/125000)⟩,
   ⟨areaIndex (3,7,8),true,(6139/40000)⟩, ⟨areaIndex (2,3,7),true,(122879/1000000)⟩, ⟨areaIndex (4,5,9),true,(131473/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(108393/1000000)⟩, ⟨areaIndex (2,4,5),true,(109447/1000000)⟩, ⟨areaIndex (3,4,8),true,(10967/100000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 75,[474, 40, 2, 7, 46, 482, 38],⟨areaIndex (3,8,9),true,(5633/31250)⟩⟩, .regular ⟨.polynomial 63,[33, 475, 44, 26, 62, 480, 52],⟨areaIndex (1,4,8),true,(194529/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[6, 476, 45, 25, 484, 481, 53],⟨areaIndex (2,4,8),true,(177619/1000000)⟩⟩, .regular ⟨.polynomial 74,[58, 474, 23, 0, 12, 14, 415],⟨areaIndex (0,4,8),true,(60541/500000)⟩⟩,
   .regular ⟨.polynomial 77,[11, 6, 44, 478, 490, 46, 41],⟨areaIndex (3,7,9),true,(24659/250000)⟩⟩, .regular ⟨.polynomial 56,[506, 47, 30, 487, 19, 11, 417],⟨areaIndex (1,7,8),true,(1792/15625)⟩⟩,
   .regular ⟨.polynomial 18,[32, 508, 27, 7, 19, 1, 472],⟨areaIndex (4,7,9),true,(78189/500000)⟩⟩, .regular ⟨.polynomial 19,[32, 509, 27, 8, 521, 2, 473],⟨areaIndex (5,7,9),true,(81043/500000)⟩⟩,
   .regular ⟨.polynomial 78,[30, 473, 467],⟨areaIndex (0,3,4),false,(380549/500000)⟩⟩, .regular ⟨.polynomial 21,[44, 14, 504],⟨areaIndex (0,1,3),true,(433347/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[45, 512, 11],⟨areaIndex (0,1,9),true,(189341/500000)⟩⟩, .regular ⟨.polynomial 22,[11, 16, 18],⟨areaIndex (0,2,3),true,(210053/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(210053/500000)⟩, ⟨areaIndex (0,1,9),true,(189341/500000)⟩, ⟨areaIndex (0,1,3),true,(433347/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(380549/500000)⟩, ⟨areaIndex (5,7,9),true,(81043/500000)⟩, ⟨areaIndex (4,7,9),true,(78189/500000)⟩,
   ⟨areaIndex (1,7,8),true,(1792/15625)⟩, ⟨areaIndex (3,7,9),true,(24659/250000)⟩, ⟨areaIndex (0,4,8),true,(60541/500000)⟩,
   ⟨areaIndex (2,4,8),true,(177619/1000000)⟩, ⟨areaIndex (1,4,8),true,(194529/1000000)⟩, ⟨areaIndex (3,8,9),true,(5633/31250)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 23,[518, 8, 23],⟨areaIndex (0,3,4),true,(40469/125000)⟩⟩, .regular ⟨.polynomial 60,[508, 7, 19],⟨areaIndex (1,3,8),true,(361163/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[426, 21, 17],⟨areaIndex (3,5,7),false,(297997/500000)⟩⟩, .regular ⟨.polynomial 26,[22, 497, 21],⟨areaIndex (2,3,8),true,(184677/500000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 56, 9],⟨areaIndex (2,4,9),true,(445437/1000000)⟩⟩, .regular ⟨.polynomial 28,[20, 57, 9],⟨areaIndex (2,5,9),true,(59921/125000)⟩⟩,
   .regular ⟨.polynomial 29,[29, 17, 486],⟨areaIndex (3,4,9),true,(191463/500000)⟩⟩, .regular ⟨.polynomial 30,[493, 18, 21],⟨areaIndex (3,5,9),true,(83877/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[483, 21, 522, 55, 7, 46, 1],⟨areaIndex (3,4,7),true,(391957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[484, 22, 523, 56, 41, 46, 1],⟨areaIndex (3,5,7),true,(103891/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[485, 23, 524, 57, 18, 20, 490],⟨areaIndex (4,7,8),true,(55563/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[486, 24, 525, 58, 53, 51, 25],⟨areaIndex (5,7,8),true,(162449/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(162449/1000000)⟩, ⟨areaIndex (4,7,8),true,(55563/500000)⟩, ⟨areaIndex (3,5,7),true,(103891/250000)⟩,
   ⟨areaIndex (3,4,7),true,(391957/1000000)⟩, ⟨areaIndex (3,5,9),true,(83877/200000)⟩, ⟨areaIndex (3,4,9),true,(191463/500000)⟩,
   ⟨areaIndex (2,5,9),true,(59921/125000)⟩, ⟨areaIndex (2,4,9),true,(445437/1000000)⟩, ⟨areaIndex (2,3,8),true,(184677/500000)⟩,
   ⟨areaIndex (3,5,7),false,(297997/500000)⟩, ⟨areaIndex (1,3,8),true,(361163/1000000)⟩, ⟨areaIndex (0,3,4),true,(40469/125000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[483, 3, 56, 519, 483],⟨areaIndex (1,4,7),false,(101557/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[484, 4, 57, 520, 523, 511, 8],⟨areaIndex (2,7,9),true,(64889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[478, 37, 23, 10, 527, 485],⟨areaIndex (1,3,8),false,(116803/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[439, 5, 30, 34, 439],⟨areaIndex (2,5,7),false,(368557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[440, 502, 55, 12, 440],⟨areaIndex (2,5,8),false,(222323/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[441, 503, 56, 13, 53, 508],⟨areaIndex (3,4,8),true,(55323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[442, 504, 57, 14, 516, 10],⟨areaIndex (3,8,9),true,(1127/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[49, 37, 513, 38, 547, 21, 60],⟨areaIndex (0,1,7),true,(21537/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[50, 38, 514, 39, 543, 19, 28],⟨areaIndex (0,4,7),true,(17467/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[51, 39, 515, 40, 42, 53, 63],⟨areaIndex (0,5,7),true,(155589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[52, 40, 516, 41, 49, 60, 32],⟨areaIndex (1,4,7),true,(114237/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[53, 41, 517, 42, 49, 60, 63],⟨areaIndex (1,5,7),true,(253873/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(253873/1000000)⟩, ⟨areaIndex (1,4,7),true,(114237/500000)⟩, ⟨areaIndex (0,5,7),true,(155589/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(17467/100000)⟩, ⟨areaIndex (0,1,7),true,(21537/125000)⟩, ⟨areaIndex (3,8,9),true,(1127/6250)⟩,
   ⟨areaIndex (3,4,8),true,(55323/500000)⟩, ⟨areaIndex (2,5,8),false,(222323/500000)⟩, ⟨areaIndex (2,5,7),false,(368557/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(116803/200000)⟩, ⟨areaIndex (2,7,9),true,(64889/500000)⟩, ⟨areaIndex (1,4,7),false,(101557/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[55, 13, 42, 6, 56, 541, 2],⟨areaIndex (0,5,8),true,(15243/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[56, 14, 43, 7, 62, 530, 1],⟨areaIndex (1,5,8),true,(133499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[483, 506, 7, 8, 28, 51, 27],⟨areaIndex (0,1,8),true,(50059/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[484, 507, 8, 9, 62, 49, 21],⟨areaIndex (2,5,8),true,(255509/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[34, 17],⟨areaIndex (1,3,4),true,(91583/125000)⟩⟩, .regular ⟨.polynomial 34,[35, 17],⟨areaIndex (1,3,5),true,(783987/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[524, 19],⟨areaIndex (2,3,4),true,(11109/15625)⟩⟩, .regular ⟨.polynomial 36,[525, 19],⟨areaIndex (2,3,5),true,(762299/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 49, 539],⟨areaIndex (0,1,3),true,(54509/125000)⟩⟩, .regular ⟨.polynomial 38,[551, 41, 15],⟨areaIndex (0,3,4),true,(40591/125000)⟩⟩,
   .regular ⟨.polynomial 39,[552, 9, 520],⟨areaIndex (0,3,5),true,(33843/100000)⟩⟩, .regular ⟨.polynomial 40,[506, 542, 12],⟨areaIndex (3,4,7),false,(569711/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(569711/1000000)⟩, ⟨areaIndex (0,3,5),true,(33843/100000)⟩, ⟨areaIndex (0,3,4),true,(40591/125000)⟩,
   ⟨areaIndex (0,1,3),true,(54509/125000)⟩, ⟨areaIndex (2,3,5),true,(762299/1000000)⟩, ⟨areaIndex (2,3,4),true,(11109/15625)⟩,
   ⟨areaIndex (1,3,5),true,(783987/1000000)⟩, ⟨areaIndex (1,3,4),true,(91583/125000)⟩, ⟨areaIndex (2,5,8),true,(255509/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(50059/250000)⟩, ⟨areaIndex (1,5,8),true,(133499/500000)⟩, ⟨areaIndex (0,5,8),true,(15243/100000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 43,[460, 8, 522],⟨areaIndex (2,3,8),false,(558491/1000000)⟩⟩, .regular ⟨.polynomial 61,[52, 23, 41],⟨areaIndex (2,5,9),true,(479991/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 19, 518],⟨areaIndex (3,4,9),true,(191983/500000)⟩⟩, .regular ⟨.polynomial 49,[525, 20, 53],⟨areaIndex (3,5,9),true,(419449/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[568, 11, 65, 553, 518],⟨areaIndex (1,2,4),true,(105897/1000000)⟩⟩, .regular ⟨.polynomial 50,[569, 11, 567, 554, 519],⟨areaIndex (1,2,5),true,(54731/500000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 547, 568, 13, 512],⟨areaIndex (0,1,4),true,(11677/100000)⟩⟩, .regular ⟨.polynomial 51,[556, 3, 13, 541, 467],⟨areaIndex (1,3,9),true,(24679/200000)⟩⟩,
   .regular ⟨.polynomial 79,[567, 535, 561, 13, 47],⟨areaIndex (2,4,5),true,(1728/15625)⟩⟩, .regular ⟨.polynomial 66,[571, 13, 10, 3, 515],⟨areaIndex (0,2,5),true,(54521/500000)⟩⟩,
   .regular ⟨.polynomial 71,[1, 60, 8, 529, 29],⟨areaIndex (4,5,9),true,(136737/1000000)⟩⟩, .regular ⟨.polynomial 67,[559, 38, 554, 63, 34],⟨areaIndex (2,3,7),true,(6317/50000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(6317/50000)⟩, ⟨areaIndex (4,5,9),true,(136737/1000000)⟩, ⟨areaIndex (0,2,5),true,(54521/500000)⟩,
   ⟨areaIndex (2,4,5),true,(1728/15625)⟩, ⟨areaIndex (1,3,9),true,(24679/200000)⟩, ⟨areaIndex (0,1,4),true,(11677/100000)⟩,
   ⟨areaIndex (1,2,5),true,(54731/500000)⟩, ⟨areaIndex (1,2,4),true,(105897/1000000)⟩, ⟨areaIndex (3,5,9),true,(419449/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(191983/500000)⟩, ⟨areaIndex (2,5,9),true,(479991/1000000)⟩, ⟨areaIndex (2,3,8),false,(558491/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 72,[0, 36, 542, 38, 32],⟨areaIndex (3,7,8),true,(40137/250000)⟩⟩, .regular ⟨.polynomial 82,[45, 532, 58, 535, 32],⟨areaIndex (3,4,8),true,(57201/500000)⟩⟩,
   .regular ⟨.polynomial 53,[21, 564, 11, 30, 6, 29, 516],⟨areaIndex (0,3,7),true,(43719/250000)⟩⟩, .regular ⟨.polynomial 9,[40, 564, 545, 22, 60, 558, 36],⟨areaIndex (2,4,7),true,(162651/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 565, 546, 22, 24, 559, 37],⟨areaIndex (2,5,7),true,(957/5000)⟩⟩, .regular ⟨.polynomial 80,[536, 9, 533, 23, 6, 51, 524],⟨areaIndex (5,8,9),true,(18763/125000)⟩⟩,
   .regular ⟨.polynomial 62,[14, 566, 16, 561, 552, 30, 478],⟨areaIndex (1,7,9),true,(23651/200000)⟩⟩, .regular ⟨.polynomial 83,[43, 553, 1, 7, 59, 51, 479],⟨areaIndex (7,8,9),true,(103571/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[23, 4, 22, 568, 13, 8, 527],⟨areaIndex (0,2,7),true,(130029/1000000)⟩⟩, .regular ⟨.polynomial 75,[543, 43, 3, 9, 17, 551, 41],⟨areaIndex (3,8,9),true,(47511/250000)⟩⟩,
   .regular ⟨.polynomial 63,[35, 544, 47, 28, 64, 549, 55],⟨areaIndex (1,4,8),true,(7989/40000)⟩⟩, .regular ⟨.polynomial 76,[7, 545, 48, 27, 553, 550, 56],⟨areaIndex (2,4,8),true,(91013/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(91013/500000)⟩, ⟨areaIndex (1,4,8),true,(7989/40000)⟩, ⟨areaIndex (3,8,9),true,(47511/250000)⟩,
   ⟨areaIndex (0,2,7),true,(130029/1000000)⟩, ⟨areaIndex (7,8,9),true,(103571/1000000)⟩, ⟨areaIndex (1,7,9),true,(23651/200000)⟩,
   ⟨areaIndex (5,8,9),true,(18763/125000)⟩, ⟨areaIndex (2,5,7),true,(957/5000)⟩, ⟨areaIndex (2,4,7),true,(162651/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(43719/250000)⟩, ⟨areaIndex (3,4,8),true,(57201/500000)⟩, ⟨areaIndex (3,7,8),true,(40137/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 74,[60, 543, 25, 0, 14, 10, 484],⟨areaIndex (0,4,8),true,(124749/1000000)⟩⟩, .regular ⟨.polynomial 77,[13, 7, 47, 547, 559, 49, 44],⟨areaIndex (3,7,9),true,(10377/100000)⟩⟩,
   .regular ⟨.polynomial 56,[575, 50, 32, 556, 20, 13, 486],⟨areaIndex (1,7,8),true,(116419/1000000)⟩⟩, .regular ⟨.polynomial 19,[33, 577, 28, 8, 589, 1, 541],⟨areaIndex (5,7,9),true,(164519/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[31, 541, 535],⟨areaIndex (0,3,4),false,(377173/500000)⟩⟩, .regular ⟨.polynomial 21,[45, 14, 572],⟨areaIndex (0,1,3),true,(110043/250000)⟩⟩,
   .regular ⟨.polynomial 57,[46, 580, 11],⟨areaIndex (0,1,9),true,(383551/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 16, 19],⟨areaIndex (0,2,3),true,(86249/200000)⟩⟩,
   .regular ⟨.polynomial 23,[586, 7, 18],⟨areaIndex (0,3,4),true,(332151/1000000)⟩⟩, .regular ⟨.polynomial 59,[540, 67, 19],⟨areaIndex (1,4,8),false,(20781/50000)⟩⟩,
   .regular ⟨.polynomial 59,[541, 11, 20],⟨areaIndex (1,3,8),false,(288529/500000)⟩⟩, .regular ⟨.polynomial 60,[578, 8, 22],⟨areaIndex (1,3,8),true,(369967/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(369967/1000000)⟩, ⟨areaIndex (1,3,8),false,(288529/500000)⟩, ⟨areaIndex (1,4,8),false,(20781/50000)⟩,
   ⟨areaIndex (0,3,4),true,(332151/1000000)⟩, ⟨areaIndex (0,2,3),true,(86249/200000)⟩, ⟨areaIndex (0,1,9),true,(383551/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(110043/250000)⟩, ⟨areaIndex (0,3,4),false,(377173/500000)⟩, ⟨areaIndex (5,7,9),true,(164519/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(116419/1000000)⟩, ⟨areaIndex (3,7,9),true,(10377/100000)⟩, ⟨areaIndex (0,4,8),true,(124749/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 70,[496, 24, 19],⟨areaIndex (3,5,7),false,(29463/50000)⟩⟩, .regular ⟨.polynomial 26,[25, 567, 24],⟨areaIndex (2,3,8),true,(23743/62500)⟩⟩,
   .regular ⟨.polynomial 28,[21, 60, 10],⟨areaIndex (2,5,9),true,(485697/1000000)⟩⟩, .regular ⟨.polynomial 84,[569, 61, 19],⟨areaIndex (2,8,9),true,(326349/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[26, 533, 556],⟨areaIndex (3,8,9),false,(243299/500000)⟩⟩, .regular ⟨.polynomial 29,[27, 19, 557],⟨areaIndex (3,4,9),true,(198723/500000)⟩⟩,
   .regular ⟨.polynomial 30,[564, 20, 24],⟨areaIndex (3,5,9),true,(108287/250000)⟩⟩, .support 85 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [52, 9] ⟨areaIndex (0,1,4),true,(29721/250000)⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[555, 25, 594, 60, 11, 51, 2],⟨areaIndex (3,4,7),true,(100339/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[556, 26, 595, 61, 46, 51, 2],⟨areaIndex (3,5,7),true,(420847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[557, 27, 596, 62, 21, 23, 562],⟨areaIndex (4,7,8),true,(2813/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[558, 28, 597, 63, 58, 57, 29],⟨areaIndex (5,7,8),true,(166009/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(166009/1000000)⟩, ⟨areaIndex (4,7,8),true,(2813/25000)⟩, ⟨areaIndex (3,5,7),true,(420847/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(100339/250000)⟩, ⟨areaIndex (0,1,4),true,(29721/250000)⟩, ⟨areaIndex (3,5,9),true,(108287/250000)⟩,
   ⟨areaIndex (3,4,9),true,(198723/500000)⟩, ⟨areaIndex (3,8,9),false,(243299/500000)⟩, ⟨areaIndex (2,8,9),true,(326349/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(485697/1000000)⟩, ⟨areaIndex (2,3,8),true,(23743/62500)⟩, ⟨areaIndex (3,5,7),false,(29463/50000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[555, 3, 61, 591, 555],⟨areaIndex (1,4,7),false,(396829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[14, 36, 22, 592, 595, 583, 9],⟨areaIndex (2,7,9),true,(130607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[550, 36, 26, 12, 599, 557],⟨areaIndex (1,3,8),false,(574111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[511, 5, 34, 39, 511],⟨areaIndex (2,5,7),false,(359813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[512, 574, 60, 14, 512],⟨areaIndex (2,5,8),false,(6783/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[513, 575, 61, 15, 587, 10],⟨areaIndex (3,8,9),true,(38191/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[53, 41, 584, 42, 618, 24, 63],⟨areaIndex (0,1,7),true,(175069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[54, 42, 585, 43, 614, 22, 30],⟨areaIndex (0,4,7),true,(179221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[55, 43, 586, 44, 46, 57, 67],⟨areaIndex (0,5,7),true,(78527/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[56, 44, 587, 45, 52, 64, 34],⟨areaIndex (1,4,7),true,(231491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[57, 45, 588, 46, 52, 64, 68],⟨areaIndex (1,5,7),true,(257421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[58, 46, 589, 47, 556, 18],⟨areaIndex (3,7,9),false,(410089/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(410089/1000000)⟩, ⟨areaIndex (1,5,7),true,(257421/1000000)⟩, ⟨areaIndex (1,4,7),true,(231491/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(78527/500000)⟩, ⟨areaIndex (0,4,7),true,(179221/1000000)⟩, ⟨areaIndex (0,1,7),true,(175069/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(38191/200000)⟩, ⟨areaIndex (2,5,8),false,(6783/15625)⟩, ⟨areaIndex (2,5,7),false,(359813/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(574111/1000000)⟩, ⟨areaIndex (2,7,9),true,(130607/1000000)⟩, ⟨areaIndex (1,4,7),false,(396829/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[59, 47, 590, 48, 556, 18, 576],⟨areaIndex (4,7,9),false,(51929/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,8, false⟩,[60, 48, 591, 49, 8, 583],⟨areaIndex (5,7,8),false,(124067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[62, 15, 49, 48, 63, 615, 5],⟨areaIndex (0,5,8),true,(30867/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[63, 16, 50, 49, 69, 604, 4],⟨areaIndex (1,5,8),true,(54401/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,7,9, true⟩,[64, 17, 51, 50, 4, 3],⟨areaIndex (7,8,9),false,(82739/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[558, 581, 11, 51, 35, 21, 34],⟨areaIndex (0,1,8),true,(205567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[559, 582, 12, 52, 70, 57, 27],⟨areaIndex (2,5,8),true,(129879/500000)⟩⟩, .regular ⟨.polynomial 33,[40, 20],⟨areaIndex (1,3,4),true,(735789/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[41, 20],⟨areaIndex (1,3,5),true,(394639/500000)⟩⟩, .regular ⟨.polynomial 35,[599, 22],⟨areaIndex (2,3,4),true,(71237/100000)⟩⟩,
   .regular ⟨.polynomial 36,[600, 22],⟨areaIndex (2,3,5),true,(765859/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 56, 614],⟨areaIndex (0,1,3),true,(88589/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(88589/200000)⟩, ⟨areaIndex (2,3,5),true,(765859/1000000)⟩, ⟨areaIndex (2,3,4),true,(71237/100000)⟩,
   ⟨areaIndex (1,3,5),true,(394639/500000)⟩, ⟨areaIndex (1,3,4),true,(735789/1000000)⟩, ⟨areaIndex (2,5,8),true,(129879/500000)⟩,
   ⟨areaIndex (0,1,8),true,(205567/1000000)⟩, ⟨areaIndex (7,8,9),false,(82739/250000)⟩, ⟨areaIndex (1,5,8),true,(54401/200000)⟩,
   ⟨areaIndex (0,5,8),true,(30867/200000)⟩, ⟨areaIndex (5,7,8),false,(124067/500000)⟩, ⟨areaIndex (4,7,9),false,(51929/125000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 39,[626, 9, 594],⟨areaIndex (0,3,5),true,(68067/200000)⟩⟩, .regular ⟨.polynomial 40,[580, 616, 15],⟨areaIndex (3,4,7),false,(283347/500000)⟩⟩,
   .regular ⟨.polynomial 43,[534, 7, 596],⟨areaIndex (2,3,8),false,(277121/500000)⟩⟩, .regular ⟨.polynomial 61,[58, 25, 47],⟨areaIndex (2,5,9),true,(243263/500000)⟩⟩,
   .regular ⟨.polynomial 47,[62, 22, 592],⟨areaIndex (3,4,9),true,(398357/1000000)⟩⟩, .regular ⟨.polynomial 49,[599, 23, 59],⟨areaIndex (3,5,9),true,(434059/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[642, 10, 34, 627, 592],⟨areaIndex (1,2,4),true,(106677/1000000)⟩⟩, .regular ⟨.polynomial 50,[643, 10, 641, 628, 593],⟨areaIndex (1,2,5),true,(55061/500000)⟩⟩,
   .regular ⟨.polynomial 51,[629, 2, 11, 614, 540],⟨areaIndex (1,3,9),true,(25087/200000)⟩⟩, .regular ⟨.polynomial 79,[640, 608, 634, 11, 52],⟨areaIndex (2,4,5),true,(55877/500000)⟩⟩,
   .regular ⟨.polynomial 66,[644, 11, 9, 2, 588],⟨areaIndex (0,2,5),true,(54907/500000)⟩⟩, .regular ⟨.polynomial 71,[1, 65, 7, 602, 30],⟨areaIndex (4,5,9),true,(14287/100000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(14287/100000)⟩, ⟨areaIndex (0,2,5),true,(54907/500000)⟩, ⟨areaIndex (2,4,5),true,(55877/500000)⟩,
   ⟨areaIndex (1,3,9),true,(25087/200000)⟩, ⟨areaIndex (1,2,5),true,(55061/500000)⟩, ⟨areaIndex (1,2,4),true,(106677/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(434059/1000000)⟩, ⟨areaIndex (3,4,9),true,(398357/1000000)⟩, ⟨areaIndex (2,5,9),true,(243263/500000)⟩,
   ⟨areaIndex (2,3,8),false,(277121/500000)⟩, ⟨areaIndex (3,4,7),false,(283347/500000)⟩, ⟨areaIndex (0,3,5),true,(68067/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 67,[632, 39, 627, 68, 35],⟨areaIndex (2,3,7),true,(132179/1000000)⟩⟩, .regular ⟨.polynomial 72,[0, 37, 615, 39, 33],⟨areaIndex (3,7,8),true,(169759/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[48, 605, 62, 608, 33],⟨areaIndex (3,4,8),true,(120379/1000000)⟩⟩, .regular ⟨.polynomial 53,[19, 637, 10, 32, 6, 31, 589],⟨areaIndex (0,3,7),true,(22533/125000)⟩⟩,
   .regular ⟨.polynomial 9,[41, 637, 618, 20, 64, 631, 37],⟨areaIndex (2,4,7),true,(166903/1000000)⟩⟩, .regular ⟨.polynomial 10,[41, 638, 619, 20, 22, 632, 38],⟨areaIndex (2,5,7),true,(24603/125000)⟩⟩,
   .regular ⟨.polynomial 62,[12, 638, 14, 633, 624, 31, 550],⟨areaIndex (1,7,9),true,(120787/1000000)⟩⟩, .regular ⟨.polynomial 68,[610, 625, 607, 20, 7, 53, 591],⟨areaIndex (5,8,9),true,(154779/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[44, 626, 0, 7, 64, 54, 552],⟨areaIndex (7,8,9),true,(21697/200000)⟩⟩, .regular ⟨.polynomial 81,[21, 4, 60, 641, 49, 8, 600],⟨areaIndex (0,2,7),true,(541/4000)⟩⟩,
   .regular ⟨.polynomial 75,[616, 44, 2, 9, 16, 624, 42],⟨areaIndex (3,8,9),true,(101403/500000)⟩⟩, .regular ⟨.polynomial 63,[37, 617, 48, 26, 68, 622, 58],⟨areaIndex (1,4,8),true,(102811/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(102811/500000)⟩, ⟨areaIndex (3,8,9),true,(101403/500000)⟩, ⟨areaIndex (0,2,7),true,(541/4000)⟩,
   ⟨areaIndex (7,8,9),true,(21697/200000)⟩, ⟨areaIndex (5,8,9),true,(154779/1000000)⟩, ⟨areaIndex (1,7,9),true,(120787/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(24603/125000)⟩, ⟨areaIndex (2,4,7),true,(166903/1000000)⟩, ⟨areaIndex (0,3,7),true,(22533/125000)⟩,
   ⟨areaIndex (3,4,8),true,(120379/1000000)⟩, ⟨areaIndex (3,7,8),true,(169759/1000000)⟩, ⟨areaIndex (2,3,7),true,(132179/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 76,[7, 618, 49, 25, 626, 623, 59],⟨areaIndex (2,4,8),true,(187261/1000000)⟩⟩, .regular ⟨.polynomial 74,[65, 616, 24, 0, 14, 10, 557],⟨areaIndex (0,4,8),true,(129059/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[13, 6, 48, 620, 632, 50, 45],⟨areaIndex (3,7,9),true,(110671/1000000)⟩⟩, .regular ⟨.polynomial 56,[648, 51, 30, 629, 19, 13, 559],⟨areaIndex (1,7,8),true,(59281/500000)⟩⟩,
   .regular ⟨.polynomial 18,[32, 650, 67, 9, 56, 1, 614],⟨areaIndex (4,7,9),true,(163341/1000000)⟩⟩, .regular ⟨.polynomial 19,[32, 651, 28, 10, 663, 2, 615],⟨areaIndex (5,7,9),true,(167499/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[30, 615, 609],⟨areaIndex (0,3,4),false,(747473/1000000)⟩⟩, .regular ⟨.polynomial 69,[31, 615, 609],⟨areaIndex (0,3,5),false,(401339/500000)⟩⟩,
   .regular ⟨.polynomial 21,[49, 16, 647],⟨areaIndex (0,1,3),true,(448333/1000000)⟩⟩, .regular ⟨.polynomial 57,[50, 655, 14],⟨areaIndex (0,1,9),true,(48607/125000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 18, 21],⟨areaIndex (0,2,3),true,(447693/1000000)⟩⟩, .regular ⟨.polynomial 23,[661, 9, 20],⟨areaIndex (0,3,4),true,(171219/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(171219/500000)⟩, ⟨areaIndex (0,2,3),true,(447693/1000000)⟩, ⟨areaIndex (0,1,9),true,(48607/125000)⟩,
   ⟨areaIndex (0,1,3),true,(448333/1000000)⟩, ⟨areaIndex (0,3,5),false,(401339/500000)⟩, ⟨areaIndex (0,3,4),false,(747473/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(167499/1000000)⟩, ⟨areaIndex (4,7,9),true,(163341/1000000)⟩, ⟨areaIndex (1,7,8),true,(59281/500000)⟩,
   ⟨areaIndex (3,7,9),true,(110671/1000000)⟩, ⟨areaIndex (0,4,8),true,(129059/1000000)⟩, ⟨areaIndex (2,4,8),true,(187261/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 59,[615, 72, 21],⟨areaIndex (1,4,8),false,(400839/1000000)⟩⟩, .regular ⟨.polynomial 59,[616, 13, 22],⟨areaIndex (1,3,8),false,(8831/15625)⟩⟩,
   .regular ⟨.polynomial 60,[653, 10, 24],⟨areaIndex (1,3,8),true,(381321/1000000)⟩⟩, .regular ⟨.polynomial 70,[571, 26, 21],⟨areaIndex (3,5,7),false,(577997/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[27, 642, 26],⟨areaIndex (2,3,8),true,(197469/500000)⟩⟩, .regular ⟨.polynomial 28,[23, 63, 11],⟨areaIndex (2,5,9),true,(49493/100000)⟩⟩,
   .regular ⟨.polynomial 84,[644, 64, 21],⟨areaIndex (2,8,9),true,(83023/250000)⟩⟩, .regular ⟨.polynomial 29,[28, 608, 631],⟨areaIndex (3,8,9),false,(480621/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[29, 21, 632],⟨areaIndex (3,4,9),true,(83237/200000)⟩⟩, .regular ⟨.polynomial 86,[639, 31, 69],⟨areaIndex (3,5,7),true,(13399/31250)⟩⟩,
   .regular ⟨.polynomial 87,[6, 58, 16],⟨areaIndex (3,5,9),false,(820587/1000000)⟩⟩, .regular ⟨.polynomial 30,[641, 24, 27],⟨areaIndex (3,5,9),true,(90117/200000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(90117/200000)⟩, ⟨areaIndex (3,5,9),false,(820587/1000000)⟩, ⟨areaIndex (3,5,7),true,(13399/31250)⟩,
   ⟨areaIndex (3,4,9),true,(83237/200000)⟩, ⟨areaIndex (3,8,9),false,(480621/1000000)⟩, ⟨areaIndex (2,8,9),true,(83023/250000)⟩,
   ⟨areaIndex (2,5,9),true,(49493/100000)⟩, ⟨areaIndex (2,3,8),true,(197469/500000)⟩, ⟨areaIndex (3,5,7),false,(577997/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(381321/1000000)⟩, ⟨areaIndex (1,3,8),false,(8831/15625)⟩, ⟨areaIndex (1,4,8),false,(400839/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.support 85 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [54, 11] ⟨areaIndex (0,1,4),true,(6251/50000)⟩, .support 88 ⟨areaIndex (5,7,9), areaIndex (7,8,9), areaIndex (5,7,8), (1023/1000)⟩ [59, 56] ⟨areaIndex (5,7,9),false,(917/2500)⟩,
   .regular ⟨.polynomial 31,[51],⟨areaIndex (3,4,5),false,(234141/1000000)⟩⟩, .regular ⟨.polynomial 32,[53],⟨areaIndex (2,4,5),false,(28763/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[635, 33, 674, 69, 16, 56, 7],⟨areaIndex (3,4,7),true,(206531/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[636, 34, 675, 70, 27, 29, 641],⟨areaIndex (4,7,8),true,(114161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[637, 35, 676, 71, 63, 62, 34],⟨areaIndex (5,7,8),true,(170061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[634, 2, 69, 670, 641, 19],⟨areaIndex (0,3,7),false,(219031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[635, 3, 70, 671, 641, 25],⟨areaIndex (0,4,7),false,(461713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[636, 4, 71, 672, 636],⟨areaIndex (1,4,7),false,(385123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, false⟩,[637, 5, 72, 673, 636, 633],⟨areaIndex (1,5,7),false,(459001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,5, false⟩,[637, 13, 72, 674, 643, 27],⟨areaIndex (0,5,7),false,(490361/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(490361/1000000)⟩, ⟨areaIndex (1,5,7),false,(459001/1000000)⟩, ⟨areaIndex (1,4,7),false,(385123/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(461713/1000000)⟩, ⟨areaIndex (0,3,7),false,(219031/500000)⟩, ⟨areaIndex (5,7,8),true,(170061/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(114161/1000000)⟩, ⟨areaIndex (3,4,7),true,(206531/500000)⟩, ⟨areaIndex (2,4,5),false,(28763/100000)⟩,
   ⟨areaIndex (3,4,5),false,(234141/1000000)⟩, ⟨areaIndex (5,7,9),false,(917/2500)⟩, ⟨areaIndex (0,1,4),true,(6251/50000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[22, 46, 32, 675, 678, 666, 17],⟨areaIndex (2,7,9),true,(66171/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,9, true⟩,[633, 8, 44, 48, 679, 637, 635],⟨areaIndex (1,7,9),false,(48191/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[634, 47, 37, 21, 683, 641],⟨areaIndex (1,3,8),false,(561941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[635, 48, 38, 22, 635],⟨areaIndex (2,4,8),false,(10981/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[636, 49, 39, 23, 12, 13],⟨areaIndex (4,5,8),false,(9063/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[597, 19, 47, 52, 597],⟨areaIndex (2,3,7),false,(4397/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[598, 20, 48, 53, 598],⟨areaIndex (2,5,7),false,(346053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[599, 661, 72, 26, 599],⟨areaIndex (2,5,8),false,(209531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[600, 662, 73, 27, 674, 20],⟨areaIndex (3,8,9),true,(41147/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, true⟩,[601, 663, 74, 28, 27, 22],⟨areaIndex (5,8,9),false,(328389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[67, 56, 672, 57, 706, 37, 76],⟨areaIndex (0,1,7),true,(179469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[68, 57, 673, 58, 702, 35, 45],⟨areaIndex (0,4,7),true,(184783/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(184783/1000000)⟩, ⟨areaIndex (0,1,7),true,(179469/1000000)⟩, ⟨areaIndex (5,8,9),false,(328389/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(41147/200000)⟩, ⟨areaIndex (2,5,8),false,(209531/500000)⟩, ⟨areaIndex (2,5,7),false,(346053/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(4397/15625)⟩, ⟨areaIndex (4,5,8),false,(9063/62500)⟩, ⟨areaIndex (2,4,8),false,(10981/31250)⟩,
   ⟨areaIndex (1,3,8),false,(561941/1000000)⟩, ⟨areaIndex (1,7,9),false,(48191/125000)⟩, ⟨areaIndex (2,7,9),true,(66171/500000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[69, 58, 674, 59, 61, 71, 81],⟨areaIndex (0,5,7),true,(19889/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[70, 59, 675, 60, 66, 77, 49],⟨areaIndex (1,4,7),true,(58959/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[71, 60, 676, 61, 66, 77, 82],⟨areaIndex (1,5,7),true,(262689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[72, 61, 677, 62, 644, 31],⟨areaIndex (3,7,9),false,(407941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[73, 62, 678, 63, 644, 31, 664],⟨areaIndex (4,7,9),false,(399427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,8, false⟩,[74, 63, 679, 64, 9, 671],⟨areaIndex (5,7,8),false,(583/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[76, 24, 64, 63, 77, 703, 5],⟨areaIndex (0,5,8),true,(156869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,7,9, true⟩,[77, 25, 65, 64, 3, 2],⟨areaIndex (7,8,9),false,(63747/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[645, 668, 11, 65, 47, 31, 46],⟨areaIndex (0,1,8),true,(214109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[646, 669, 12, 66, 82, 71, 39],⟨areaIndex (2,5,8),true,(16617/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[42, 27, 68, 676, 614, 16],⟨areaIndex (2,3,8),false,(539481/1000000)⟩⟩, .regular ⟨.polynomial 34,[55, 28],⟨areaIndex (1,3,5),true,(795473/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(795473/1000000)⟩, ⟨areaIndex (2,3,8),false,(539481/1000000)⟩, ⟨areaIndex (2,5,8),true,(16617/62500)⟩,
   ⟨areaIndex (0,1,8),true,(214109/1000000)⟩, ⟨areaIndex (7,8,9),false,(63747/200000)⟩, ⟨areaIndex (0,5,8),true,(156869/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(583/2500)⟩, ⟨areaIndex (4,7,9),false,(399427/1000000)⟩, ⟨areaIndex (3,7,9),false,(407941/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(262689/1000000)⟩, ⟨areaIndex (1,4,7),true,(58959/250000)⟩, ⟨areaIndex (0,5,7),true,(19889/125000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 35,[686, 30],⟨areaIndex (2,3,4),true,(714011/1000000)⟩⟩, .regular ⟨.polynomial 36,[687, 30],⟨areaIndex (2,3,5),true,(769911/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 70, 701],⟨areaIndex (0,1,3),true,(452733/1000000)⟩⟩, .regular ⟨.polynomial 89,[65, 709, 26],⟨areaIndex (0,2,9),true,(22537/62500)⟩⟩,
   .regular ⟨.polynomial 39,[714, 9, 682],⟨areaIndex (0,3,5),true,(342869/1000000)⟩⟩, .regular ⟨.polynomial 40,[704, 15, 36],⟨areaIndex (1,3,4),true,(370949/500000)⟩⟩,
   .regular ⟨.polynomial 40,[669, 705, 16],⟨areaIndex (3,4,7),false,(562349/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 693, 77],⟨areaIndex (2,3,7),false,(138361/500000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 79, 694],⟨areaIndex (3,7,8),false,(157151/500000)⟩⟩, .regular ⟨.polynomial 45,[76, 32, 64],⟨areaIndex (2,4,9),true,(231293/500000)⟩⟩,
   .regular ⟨.polynomial 61,[76, 33, 64],⟨areaIndex (2,5,9),true,(99333/200000)⟩⟩, .regular ⟨.polynomial 46,[697, 34, 74],⟨areaIndex (2,8,9),true,(333827/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(333827/1000000)⟩, ⟨areaIndex (2,5,9),true,(99333/200000)⟩, ⟨areaIndex (2,4,9),true,(231293/500000)⟩,
   ⟨areaIndex (3,7,8),false,(157151/500000)⟩, ⟨areaIndex (2,3,7),false,(138361/500000)⟩, ⟨areaIndex (3,4,7),false,(562349/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(370949/500000)⟩, ⟨areaIndex (0,3,5),true,(342869/1000000)⟩, ⟨areaIndex (0,2,9),true,(22537/62500)⟩,
   ⟨areaIndex (0,1,3),true,(452733/1000000)⟩, ⟨areaIndex (2,3,5),true,(769911/1000000)⟩, ⟨areaIndex (2,3,4),true,(714011/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 47,[81, 27, 684],⟨areaIndex (3,4,9),true,(209557/500000)⟩⟩, .regular ⟨.polynomial 48,[691, 83, 42],⟨areaIndex (3,5,7),true,(21641/50000)⟩⟩,
   .regular ⟨.polynomial 49,[692, 29, 78],⟨areaIndex (3,5,9),true,(226757/500000)⟩⟩, .regular ⟨.polynomial 1,[735, 9, 50, 720, 685],⟨areaIndex (1,2,4),true,(21641/200000)⟩⟩,
   .regular ⟨.polynomial 50,[736, 16, 734, 721, 686],⟨areaIndex (1,2,5),true,(22179/200000)⟩⟩, .regular ⟨.polynomial 90,[0, 703, 721, 19, 34],⟨areaIndex (1,2,8),true,(50627/500000)⟩⟩,
   .regular ⟨.polynomial 91,[17, 704, 89, 77, 19],⟨areaIndex (2,4,7),true,(168967/1000000)⟩⟩, .regular ⟨.polynomial 51,[724, 4, 19, 709, 635],⟨areaIndex (1,3,9),true,(25613/200000)⟩⟩,
   .regular ⟨.polynomial 79,[735, 703, 729, 19, 73],⟨areaIndex (2,4,5),true,(56493/500000)⟩⟩, .regular ⟨.polynomial 65,[0, 693, 11, 696, 41],⟨areaIndex (4,5,9),true,(152331/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[740, 20, 17, 5, 684],⟨areaIndex (0,2,5),true,(13843/125000)⟩⟩, .regular ⟨.polynomial 92,[0, 8, 18, 12, 639],⟨areaIndex (0,5,9),true,(389/1600)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(389/1600)⟩, ⟨areaIndex (0,2,5),true,(13843/125000)⟩, ⟨areaIndex (4,5,9),true,(152331/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(56493/500000)⟩, ⟨areaIndex (1,3,9),true,(25613/200000)⟩, ⟨areaIndex (2,4,7),true,(168967/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(50627/500000)⟩, ⟨areaIndex (1,2,5),true,(22179/200000)⟩, ⟨areaIndex (1,2,4),true,(21641/200000)⟩,
   ⟨areaIndex (3,5,9),true,(226757/500000)⟩, ⟨areaIndex (3,5,7),true,(21641/50000)⟩, ⟨areaIndex (3,4,9),true,(209557/500000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 67,[728, 55, 723, 5, 50],⟨areaIndex (2,3,7),true,(140549/1000000)⟩⟩, .regular ⟨.polynomial 67,[51, 17, 724, 6, 56],⟨areaIndex (1,2,7),false,(219963/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[1, 56, 712, 57, 17],⟨areaIndex (2,4,7),true,(21659/125000)⟩⟩, .regular ⟨.polynomial 72,[2, 56, 713, 13, 18],⟨areaIndex (2,5,7),true,(51029/250000)⟩⟩,
   .regular ⟨.polynomial 72,[3, 57, 714, 14, 45],⟨areaIndex (3,7,8),true,(46347/250000)⟩⟩, .regular ⟨.polynomial 82,[72, 704, 88, 707, 45],⟨areaIndex (3,4,8),true,(32301/250000)⟩⟩,
   .regular ⟨.polynomial 6,[73, 702, 18, 0, 50],⟨areaIndex (3,8,9),true,(22727/100000)⟩⟩, .regular ⟨.polynomial 53,[25, 737, 18, 44, 11, 43, 689],⟨areaIndex (0,3,7),true,(23547/125000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 736, 21, 731, 722, 41, 648],⟨areaIndex (1,7,9),true,(62181/500000)⟩⟩, .regular ⟨.polynomial 68,[708, 723, 705, 31, 11, 76, 689],⟨areaIndex (5,8,9),true,(32401/200000)⟩⟩,
   .regular ⟨.polynomial 83,[63, 724, 0, 9, 88, 77, 650],⟨areaIndex (7,8,9),true,(28869/250000)⟩⟩, .regular ⟨.polynomial 94,[32, 721, 745, 739, 38, 10, 56],⟨areaIndex (0,2,7),true,(143869/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(143869/1000000)⟩, ⟨areaIndex (7,8,9),true,(28869/250000)⟩, ⟨areaIndex (5,8,9),true,(32401/200000)⟩,
   ⟨areaIndex (1,7,9),true,(62181/500000)⟩, ⟨areaIndex (0,3,7),true,(23547/125000)⟩, ⟨areaIndex (3,8,9),true,(22727/100000)⟩,
   ⟨areaIndex (3,4,8),true,(32301/250000)⟩, ⟨areaIndex (3,7,8),true,(46347/250000)⟩, ⟨areaIndex (2,5,7),true,(51029/250000)⟩,
   ⟨areaIndex (2,4,7),true,(21659/125000)⟩, ⟨areaIndex (1,2,7),false,(219963/1000000)⟩, ⟨areaIndex (2,3,7),true,(140549/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 12,[62, 37, 30, 722, 735, 95, 67],⟨areaIndex (1,2,8),false,(146897/500000)⟩⟩, .regular ⟨.polynomial 12,[31, 723, 68, 19, 736, 96, 38],⟨areaIndex (1,4,7),true,(118851/500000)⟩⟩,
   .regular ⟨.polynomial 13,[38, 724, 24, 20, 737, 40, 39],⟨areaIndex (1,5,7),true,(132099/500000)⟩⟩, .regular ⟨.polynomial 63,[1, 717, 69, 39, 95, 722, 83],⟨areaIndex (1,4,8),true,(107219/500000)⟩⟩,
   .regular ⟨.polynomial 76,[13, 718, 70, 38, 726, 723, 84],⟨areaIndex (2,4,8),true,(194909/1000000)⟩⟩, .regular ⟨.polynomial 74,[90, 716, 36, 0, 18, 11, 657],⟨areaIndex (0,4,8),true,(423/3125)⟩⟩,
   .regular ⟨.polynomial 95,[91, 8, 732, 47, 38, 720, 58],⟨areaIndex (0,3,9),true,(28791/100000)⟩⟩, .regular ⟨.polynomial 96,[758, 9, 33, 48, 39, 718, 59],⟨areaIndex (0,4,9),true,(328221/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[38, 73, 6, 722, 743, 719, 37],⟨areaIndex (1,5,8),true,(279049/1000000)⟩⟩, .regular ⟨.polynomial 98,[44, 74, 18, 723, 20, 720, 38],⟨areaIndex (2,5,8),true,(16739/62500)⟩⟩,
   .regular ⟨.polynomial 77,[21, 12, 69, 724, 736, 75, 62],⟨areaIndex (3,7,9),true,(24289/200000)⟩⟩, .regular ⟨.polynomial 56,[752, 76, 47, 733, 30, 18, 663],⟨areaIndex (1,7,8),true,(30417/250000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(30417/250000)⟩, ⟨areaIndex (3,7,9),true,(24289/200000)⟩, ⟨areaIndex (2,5,8),true,(16739/62500)⟩,
   ⟨areaIndex (1,5,8),true,(279049/1000000)⟩, ⟨areaIndex (0,4,9),true,(328221/1000000)⟩, ⟨areaIndex (0,3,9),true,(28791/100000)⟩,
   ⟨areaIndex (0,4,8),true,(423/3125)⟩, ⟨areaIndex (2,4,8),true,(194909/1000000)⟩, ⟨areaIndex (1,4,8),true,(107219/500000)⟩,
   ⟨areaIndex (1,5,7),true,(132099/500000)⟩, ⟨areaIndex (1,4,7),true,(118851/500000)⟩, ⟨areaIndex (1,2,8),false,(146897/500000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 18,[42, 754, 96, 15, 83, 1, 718],⟨areaIndex (4,7,9),true,(170133/1000000)⟩⟩, .regular ⟨.polynomial 19,[49, 755, 44, 16, 767, 2, 719],⟨areaIndex (5,7,9),true,(171673/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[99, 16, 45, 38, 27, 19, 666],⟨areaIndex (0,8,9),true,(233909/1000000)⟩⟩, .regular ⟨.polynomial 78,[48, 720, 714],⟨areaIndex (0,3,4),false,(147537/200000)⟩⟩,
   .regular ⟨.polynomial 21,[65, 20, 751],⟨areaIndex (0,1,3),true,(92169/200000)⟩⟩, .regular ⟨.polynomial 57,[66, 759, 20],⟨areaIndex (0,1,9),true,(396831/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[18, 760, 77],⟨areaIndex (0,2,9),true,(369211/1000000)⟩⟩, .regular ⟨.polynomial 23,[765, 13, 25],⟨areaIndex (0,3,4),true,(89391/250000)⟩⟩,
   .regular ⟨.polynomial 100,[84, 762, 64],⟨areaIndex (0,3,9),false,(753003/1000000)⟩⟩, .regular ⟨.polynomial 101,[84, 763, 64],⟨areaIndex (0,4,9),false,(38407/50000)⟩⟩,
   .regular ⟨.polynomial 102,[82, 764, 92],⟨areaIndex (0,5,9),false,(764161/1000000)⟩⟩, .regular ⟨.polynomial 103,[33, 758, 51],⟨areaIndex (1,2,3),false,(80737/200000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(80737/200000)⟩, ⟨areaIndex (0,5,9),false,(764161/1000000)⟩, ⟨areaIndex (0,4,9),false,(38407/50000)⟩,
   ⟨areaIndex (0,3,9),false,(753003/1000000)⟩, ⟨areaIndex (0,3,4),true,(89391/250000)⟩, ⟨areaIndex (0,2,9),true,(369211/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(396831/1000000)⟩, ⟨areaIndex (0,1,3),true,(92169/200000)⟩, ⟨areaIndex (0,3,4),false,(147537/200000)⟩,
   ⟨areaIndex (0,8,9),true,(233909/1000000)⟩, ⟨areaIndex (5,7,9),true,(171673/1000000)⟩, ⟨areaIndex (4,7,9),true,(170133/1000000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 104,[34, 85, 32],⟨areaIndex (1,2,5),false,(14839/31250)⟩⟩, .regular ⟨.polynomial 105,[760, 23, 92],⟨areaIndex (1,3,4),true,(185941/250000)⟩⟩,
   .regular ⟨.polynomial 59,[725, 107, 32],⟨areaIndex (1,4,8),false,(19033/50000)⟩⟩, .regular ⟨.polynomial 59,[726, 23, 33],⟨areaIndex (1,3,8),false,(547543/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[763, 16, 35],⟨areaIndex (1,3,8),true,(50007/125000)⟩⟩, .regular ⟨.polynomial 106,[764, 87, 73],⟨areaIndex (1,3,9),false,(700469/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[28, 33, 17],⟨areaIndex (1,4,9),true,(532197/1000000)⟩⟩, .regular ⟨.polynomial 24,[28, 34, 17],⟨areaIndex (1,5,9),true,(560233/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[43, 41, 99],⟨areaIndex (2,3,4),true,(726883/1000000)⟩⟩, .regular ⟨.polynomial 108,[725, 44, 42],⟨areaIndex (3,4,7),false,(69111/125000)⟩⟩,
   .regular ⟨.polynomial 70,[45, 42, 56],⟨areaIndex (2,3,5),true,(155497/200000)⟩⟩, .regular ⟨.polynomial 70,[687, 46, 43],⟨areaIndex (3,5,7),false,(112467/200000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(112467/200000)⟩, ⟨areaIndex (2,3,5),true,(155497/200000)⟩, ⟨areaIndex (3,4,7),false,(69111/125000)⟩,
   ⟨areaIndex (2,3,4),true,(726883/1000000)⟩, ⟨areaIndex (1,5,9),true,(560233/1000000)⟩, ⟨areaIndex (1,4,9),true,(532197/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(700469/1000000)⟩, ⟨areaIndex (1,3,8),true,(50007/125000)⟩, ⟨areaIndex (1,3,8),false,(547543/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(19033/50000)⟩, ⟨areaIndex (1,3,4),true,(185941/250000)⟩, ⟨areaIndex (1,2,5),false,(14839/31250)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 26,[47, 758, 43],⟨areaIndex (2,3,8),true,(418937/1000000)⟩⟩, .regular ⟨.polynomial 27,[46, 96, 24],⟨areaIndex (2,4,9),true,(475747/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[46, 97, 24],⟨areaIndex (2,5,9),true,(508131/1000000)⟩⟩, .regular ⟨.polynomial 109,[91, 725, 41],⟨areaIndex (2,5,9),false,(874323/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[762, 99, 41],⟨areaIndex (2,8,9),true,(170409/500000)⟩⟩, .regular ⟨.polynomial 29,[47, 726, 749],⟨areaIndex (3,8,9),false,(117949/250000)⟩⟩,
   .regular ⟨.polynomial 29,[48, 47, 750],⟨areaIndex (3,4,9),true,(224737/500000)⟩⟩, .regular ⟨.polynomial 86,[757, 50, 108],⟨areaIndex (3,5,7),true,(448449/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[8, 88, 30],⟨areaIndex (3,5,9),false,(798603/1000000)⟩⟩, .regular ⟨.polynomial 30,[759, 50, 47],⟨areaIndex (3,5,9),true,(19291/40000)⟩⟩,
   .regular ⟨.polynomial 110,[101, 754, 96],⟨areaIndex (4,5,9),false,(380397/1000000)⟩⟩, .support 85 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [86, 20] ⟨areaIndex (0,1,4),true,(67219/500000)⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(67219/500000)⟩, ⟨areaIndex (4,5,9),false,(380397/1000000)⟩, ⟨areaIndex (3,5,9),true,(19291/40000)⟩,
   ⟨areaIndex (3,5,9),false,(798603/1000000)⟩, ⟨areaIndex (3,5,7),true,(448449/1000000)⟩, ⟨areaIndex (3,4,9),true,(224737/500000)⟩,
   ⟨areaIndex (3,8,9),false,(117949/250000)⟩, ⟨areaIndex (2,8,9),true,(170409/500000)⟩, ⟨areaIndex (2,5,9),false,(874323/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(508131/1000000)⟩, ⟨areaIndex (2,4,9),true,(475747/1000000)⟩, ⟨areaIndex (2,3,8),true,(418937/1000000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.support 88 ⟨areaIndex (5,7,9), areaIndex (7,8,9), areaIndex (5,7,8), (1023/1000)⟩ [90, 88] ⟨areaIndex (5,7,9),false,(169371/500000)⟩, .regular ⟨.polynomial 31,[14],⟨areaIndex (3,4,5),false,(44503/200000)⟩⟩,
   .regular ⟨.polynomial 32,[17],⟨areaIndex (2,4,5),false,(273117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[754, 54, 793, 100, 31, 25, 8],⟨areaIndex (3,4,7),true,(216177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[755, 55, 794, 101, 797, 785, 66],⟨areaIndex (4,5,7),true,(110293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[756, 56, 795, 102, 47, 49, 761],⟨areaIndex (4,7,8),true,(116633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[757, 57, 796, 103, 95, 45, 56],⟨areaIndex (5,7,8),true,(87199/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[754, 3, 53, 790, 760, 39],⟨areaIndex (0,4,7),false,(447991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[755, 4, 54, 791, 755],⟨areaIndex (1,4,7),false,(365831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, false⟩,[756, 5, 55, 792, 755, 752],⟨areaIndex (1,5,7),false,(109393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[757, 64, 54, 29, 757],⟨areaIndex (1,4,8),false,(14477/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[31, 66, 47, 794, 797, 785, 18],⟨areaIndex (2,7,9),true,(135091/1000000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(135091/1000000)⟩, ⟨areaIndex (1,4,8),false,(14477/40000)⟩, ⟨areaIndex (1,5,7),false,(109393/250000)⟩,
   ⟨areaIndex (1,4,7),false,(365831/1000000)⟩, ⟨areaIndex (0,4,7),false,(447991/1000000)⟩, ⟨areaIndex (5,7,8),true,(87199/500000)⟩,
   ⟨areaIndex (4,7,8),true,(116633/1000000)⟩, ⟨areaIndex (4,5,7),true,(110293/1000000)⟩, ⟨areaIndex (3,4,7),true,(216177/500000)⟩,
   ⟨areaIndex (2,4,5),false,(273117/1000000)⟩, ⟨areaIndex (3,4,5),false,(44503/200000)⟩, ⟨areaIndex (5,7,9),false,(169371/500000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,9, true⟩,[752, 8, 69, 71, 749, 748],⟨areaIndex (2,7,9),false,(348111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[753, 9, 70, 72, 10, 11],⟨areaIndex (4,5,7),false,(218711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[754, 68, 57, 25, 754],⟨areaIndex (2,4,8),false,(39821/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[715, 19, 71, 74, 715],⟨areaIndex (2,3,7),false,(50887/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[716, 20, 72, 75, 716],⟨areaIndex (2,5,7),false,(159001/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[717, 779, 55, 28, 717],⟨areaIndex (2,5,8),false,(395063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[718, 780, 56, 29, 792, 20],⟨areaIndex (3,8,9),true,(46459/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, true⟩,[719, 781, 57, 30, 28, 22],⟨areaIndex (5,8,9),false,(295747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[105, 75, 790, 79, 819, 48, 62],⟨areaIndex (0,4,7),true,(193849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[106, 76, 791, 80, 82, 100, 110],⟨areaIndex (0,5,7),true,(20347/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[107, 77, 792, 81, 90, 44, 66],⟨areaIndex (1,4,7),true,(61361/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[108, 78, 793, 82, 38, 66],⟨areaIndex (2,4,7),true,(44021/250000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(44021/250000)⟩, ⟨areaIndex (1,4,7),true,(61361/250000)⟩, ⟨areaIndex (0,5,7),true,(20347/125000)⟩,
   ⟨areaIndex (0,4,7),true,(193849/1000000)⟩, ⟨areaIndex (5,8,9),false,(295747/1000000)⟩, ⟨areaIndex (3,8,9),true,(46459/200000)⟩,
   ⟨areaIndex (2,5,8),false,(395063/1000000)⟩, ⟨areaIndex (2,5,7),false,(159001/500000)⟩, ⟨areaIndex (2,3,7),false,(50887/200000)⟩,
   ⟨areaIndex (2,4,8),false,(39821/125000)⟩, ⟨areaIndex (4,5,7),false,(218711/1000000)⟩, ⟨areaIndex (2,7,9),false,(348111/1000000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[109, 79, 794, 83, 761, 30],⟨areaIndex (3,7,9),false,(201539/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,8, false⟩,[110, 80, 795, 84, 10, 79],⟨areaIndex (4,7,8),false,(158383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[40, 20, 81, 80, 105, 819, 4],⟨areaIndex (0,5,8),true,(5063/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,9, true⟩,[41, 21, 82, 81, 54, 53, 817],⟨areaIndex (0,8,9),false,(140927/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[761, 784, 9, 82, 59, 28, 58],⟨areaIndex (0,1,8),true,(56757/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[762, 785, 10, 83, 42, 92, 38],⟨areaIndex (2,5,8),true,(275597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[42, 23, 85, 792, 730, 14],⟨areaIndex (2,3,8),false,(129447/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,7, false⟩,[43, 24, 86, 793, 43],⟨areaIndex (3,7,8),false,(294937/1000000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(294937/1000000)⟩, ⟨areaIndex (2,3,8),false,(129447/250000)⟩, ⟨areaIndex (2,5,8),true,(275597/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(56757/250000)⟩, ⟨areaIndex (0,8,9),false,(140927/250000)⟩, ⟨areaIndex (0,5,8),true,(5063/31250)⟩,
   ⟨areaIndex (4,7,8),false,(158383/1000000)⟩, ⟨areaIndex (3,7,9),false,(201539/500000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(1164210613/1562500000)⟩, ⟨areaIndex (0,1,4),false,(299233/1000000)⟩, ⟨areaIndex (0,1,8),true,(56757/250000)⟩,
   ⟨areaIndex (0,2,4),true,(970487337/5000000000)⟩, ⟨areaIndex (0,2,9),true,(369211/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(147537/200000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(28791/100000)⟩,
   ⟨areaIndex (0,3,9),false,(753003/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(193849/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(447991/1000000)⟩, ⟨areaIndex (0,4,8),true,(423/3125)⟩, ⟨areaIndex (0,4,9),true,(328221/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(20347/125000)⟩, ⟨areaIndex (0,5,8),true,(5063/31250)⟩, ⟨areaIndex (0,5,9),true,(389/1600)⟩,
   ⟨areaIndex (0,5,9),false,(764161/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(233909/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(140927/250000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (1,2,3),false,(80737/200000)⟩,
   ⟨areaIndex (1,2,4),true,(21641/200000)⟩, ⟨areaIndex (1,2,5),true,(22179/200000)⟩, ⟨areaIndex (1,2,5),false,(14839/31250)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(50627/500000)⟩, ⟨areaIndex (1,2,8),false,(146897/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(185941/250000)⟩, ⟨areaIndex (1,3,4),false,(178237/200000)⟩,
   ⟨areaIndex (1,3,5),true,(795473/1000000)⟩, ⟨areaIndex (1,3,5),false,(197976041/200000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(50007/125000)⟩, ⟨areaIndex (1,3,9),true,(25613/200000)⟩, ⟨areaIndex (1,3,9),false,(700469/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(61361/250000)⟩, ⟨areaIndex (1,4,7),false,(365831/1000000)⟩, ⟨areaIndex (1,4,8),false,(14477/40000)⟩,
   ⟨areaIndex (1,4,9),true,(532197/1000000)⟩, ⟨areaIndex (1,4,9),false,(178237/200000)⟩, ⟨areaIndex (1,5,7),false,(109393/250000)⟩,
   ⟨areaIndex (1,5,9),true,(560233/1000000)⟩, ⟨areaIndex (1,5,9),false,(30576248687/31400000000)⟩, ⟨areaIndex (2,3,4),true,(726883/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(155497/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(140549/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(418937/1000000)⟩, ⟨areaIndex (2,3,8),false,(129447/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(56493/500000)⟩, ⟨areaIndex (2,4,7),true,(44021/250000)⟩, ⟨areaIndex (2,4,8),true,(194909/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(39821/125000)⟩, ⟨areaIndex (2,4,9),true,(475747/1000000)⟩, ⟨areaIndex (2,4,9),false,(25990845913/31400000000)⟩,
   ⟨areaIndex (2,5,7),false,(159001/500000)⟩, ⟨areaIndex (2,5,8),true,(275597/1000000)⟩, ⟨areaIndex (2,5,8),false,(395063/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(508131/1000000)⟩, ⟨areaIndex (2,5,9),false,(874323/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(135091/1000000)⟩, ⟨areaIndex (2,7,9),false,(348111/1000000)⟩, ⟨areaIndex (2,8,9),true,(170409/500000)⟩,
   ⟨areaIndex (2,8,9),false,(96910607907/157000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(216177/500000)⟩,
   ⟨areaIndex (3,4,8),true,(32301/250000)⟩, ⟨areaIndex (3,4,9),true,(224737/500000)⟩, ⟨areaIndex (3,5,7),true,(448449/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(19291/40000)⟩, ⟨areaIndex (3,5,9),false,(798603/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(46347/250000)⟩, ⟨areaIndex (3,7,8),false,(294937/1000000)⟩, ⟨areaIndex (3,7,9),true,(24289/200000)⟩,
   ⟨areaIndex (3,7,9),false,(201539/500000)⟩, ⟨areaIndex (4,5,7),true,(110293/1000000)⟩, ⟨areaIndex (4,5,7),false,(218711/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(152331/1000000)⟩, ⟨areaIndex (4,5,9),false,(380397/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(158383/1000000)⟩, ⟨areaIndex (4,7,9),true,(170133/1000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(87199/500000)⟩, ⟨areaIndex (5,7,9),true,(171673/1000000)⟩, ⟨areaIndex (5,7,9),false,(169371/500000)⟩,
   ⟨areaIndex (5,8,9),true,(32401/200000)⟩, ⟨areaIndex (5,8,9),false,(295747/1000000)⟩]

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
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hb64 := replay_sound hs hx hr hb63 steps63_checked
  have hsub : exported.all (state63.contains) = true := by decide +kernel
  intro e he
  exact hb64 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppppmStage0
