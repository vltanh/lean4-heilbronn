module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((19781/125000),(156331/250000)), ((110483/1000000),(201211/500000)), ((125291/250000),(881577/1000000)), ((609323/1000000),(907/1000)), ((110483/1000000),(4247/6250)), ((152309/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((17497/50000),(190093/250000)), ((139613/1000000),(99049/200000)), ((322387/1000000),(907/1000)), ((25813/62500),(877021/1000000)), ((71/100),(1)), ((120607/1000000),(129841/250000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(813363/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(47445158731/62500000000)⟩,
   ⟨areaIndex (2,4,5),false,(189619150387/250000000000)⟩, ⟨areaIndex (2,3,4),false,(853183667/1000000000)⟩, ⟨areaIndex (1,5,9),false,(236724473203/250000000000)⟩,
   ⟨areaIndex (1,3,9),false,(699509942181/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(989725081/1000000000)⟩, ⟨areaIndex (1,2,4),false,(385547/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(105219/125000)⟩, ⟨areaIndex (0,3,9),false,(786393/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(105219/125000)⟩, ⟨areaIndex (0,2,9),false,(3576379141/6250000000)⟩, ⟨areaIndex (0,2,3),false,(218410770763/250000000000)⟩,
   ⟨areaIndex (0,1,9),false,(15340430533/25000000000)⟩, ⟨areaIndex (0,1,3),false,(92334577409/125000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(609245612021/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(173125057/500000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(6943168467/25000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(3843105513/10000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(110483/1000000)⟩, ⟨areaIndex (0,1,3),true,(8323364769/40000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (813363/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (47445158731/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (189619150387/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (853183667/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (236724473203/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (699509942181/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989725081/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (385547/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (105219/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (786393/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (105219/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (3576379141/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (218410770763/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (15340430533/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (92334577409/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (609245612021/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (173125057/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (6943168467/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (3843105513/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (110483/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (8323364769/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 3 0 2 4 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 2 4 5 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 7 0 3 4 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 9 0 2 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 8 1 3 5 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 8 2 3 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 9 0 1 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 8 9 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,2,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,5,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,5,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,1,9) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,2,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,2,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,3,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,5,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (2,3,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (3,4,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 4 0 3 5 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 5 1 3 4 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 3 5 0 2 4 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 9 0 2 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,2,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,2,4) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,5,8) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 3 8 0 1 5 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (1,3,4,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,4,5) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,2,3,4,7⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,2,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[59, 47, 56, 49, 16],⟨areaIndex (0,5,9),true,(117087/1000000)⟩⟩, .regular ⟨.polynomial 1,[63, 38, 60, 42, 17],⟨areaIndex (1,2,5),true,(11183/100000)⟩⟩,
   .regular ⟨.polynomial 2,[35, 30, 34, 31, 5],⟨areaIndex (2,3,7),true,(119303/1000000)⟩⟩, .regular ⟨.polynomial 3,[58, 24, 51, 35, 15],⟨areaIndex (2,3,8),true,(23827/200000)⟩⟩,
   .regular ⟨.polynomial 4,[63, 36, 53, 2, 11],⟨areaIndex (0,2,5),true,(3023/31250)⟩⟩, .regular ⟨.polynomial 5,[59, 41, 34, 66, 58, 43, 14],⟨areaIndex (0,4,7),true,(111671/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 42, 34, 44, 35, 43, 15],⟨areaIndex (4,5,7),true,(165429/1000000)⟩⟩, .regular ⟨.polynomial 7,[57, 41, 29, 65, 51, 43, 18],⟨areaIndex (1,4,7),true,(49417/500000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 64, 57, 47, 3, 43, 22],⟨areaIndex (1,5,9),true,(282223/1000000)⟩⟩, .regular ⟨.polynomial 9,[46, 26, 0, 32, 44, 27, 9],⟨areaIndex (1,4,8),true,(133831/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 27, 37, 33, 41, 28, 10],⟨areaIndex (2,4,8),true,(60943/500000)⟩⟩, .regular ⟨.polynomial 11,[48, 53, 60, 45, 70, 31, 27],⟨areaIndex (5,7,9),true,(123539/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(123539/1000000)⟩, ⟨areaIndex (2,4,8),true,(60943/500000)⟩, ⟨areaIndex (1,4,8),true,(133831/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(282223/1000000)⟩, ⟨areaIndex (1,4,7),true,(49417/500000)⟩, ⟨areaIndex (4,5,7),true,(165429/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(111671/1000000)⟩, ⟨areaIndex (0,2,5),true,(3023/31250)⟩, ⟨areaIndex (2,3,8),true,(23827/200000)⟩,
   ⟨areaIndex (2,3,7),true,(119303/1000000)⟩, ⟨areaIndex (1,2,5),true,(11183/100000)⟩, ⟨areaIndex (0,5,9),true,(117087/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[36, 37, 42, 31, 44, 29, 16],⟨areaIndex (5,8,9),true,(116197/1000000)⟩⟩, .regular ⟨.polynomial 13,[66, 7, 42],⟨areaIndex (0,2,4),true,(297671/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[54, 50, 11],⟨areaIndex (1,2,3),true,(305303/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 4, 38],⟨areaIndex (2,3,4),true,(334021/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[45, 44, 9],⟨areaIndex (2,4,5),true,(351429/1000000)⟩⟩, .regular ⟨.polynomial 17,[45, 43, 5],⟨areaIndex (2,5,9),true,(309539/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[39, 37, 5],⟨areaIndex (3,5,9),true,(302197/1000000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (1,2,5),true,(305303/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[44],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 20,[53],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (2,4,5),false,(665979/1000000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (2,3,4),false,(648571/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(648571/1000000)⟩, ⟨areaIndex (2,4,5),false,(665979/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(305303/1000000)⟩, ⟨areaIndex (3,5,9),true,(302197/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(309539/1000000)⟩, ⟨areaIndex (2,4,5),true,(351429/1000000)⟩, ⟨areaIndex (2,3,4),true,(334021/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(305303/1000000)⟩, ⟨areaIndex (0,2,4),true,(297671/1000000)⟩, ⟨areaIndex (5,8,9),true,(116197/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[39, 58, 66, 82, 69, 14, 41],⟨areaIndex (4,7,8),true,(24797/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[38, 51, 67, 78, 74, 57, 6],⟨areaIndex (3,5,7),true,(350217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[39, 52, 68, 79, 74, 22, 45],⟨areaIndex (3,7,8),true,(97247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[39, 48, 70, 75, 78, 58, 9],⟨areaIndex (2,8,9),true,(68737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[37, 25, 64, 68, 88, 14, 78],⟨areaIndex (0,4,7),true,(158149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[38, 26, 65, 69, 86, 81, 77],⟨areaIndex (0,7,8),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[38, 59, 22, 70, 65, 61, 52],⟨areaIndex (3,7,9),true,(68933/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[37, 0, 65, 67, 90, 80, 30],⟨areaIndex (0,5,7),true,(120931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[11, 6, 60, 29, 12, 69],⟨areaIndex (1,5,7),true,(36071/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 26, 61, 62, 17, 65],⟨areaIndex (2,3,7),true,(143557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 27, 62, 63, 10, 12],⟨areaIndex (3,4,7),false,(127541/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 28, 63, 64, 14, 59],⟨areaIndex (3,5,7),false,(640699/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(640699/1000000)⟩, ⟨areaIndex (3,4,7),false,(127541/250000)⟩, ⟨areaIndex (2,3,7),true,(143557/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(36071/200000)⟩, ⟨areaIndex (0,5,7),true,(120931/1000000)⟩, ⟨areaIndex (3,7,9),true,(68933/500000)⟩,
   ⟨areaIndex (0,7,8),true,(4717/40000)⟩, ⟨areaIndex (0,4,7),true,(158149/1000000)⟩, ⟨areaIndex (2,8,9),true,(68737/500000)⟩,
   ⟨areaIndex (3,7,8),true,(97247/1000000)⟩, ⟨areaIndex (3,5,7),true,(350217/1000000)⟩, ⟨areaIndex (4,7,8),true,(24797/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 29, 64, 65, 67, 58, 17],⟨areaIndex (3,7,9),true,(74093/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[39, 25, 63, 65, 99, 96, 93],⟨areaIndex (0,1,7),true,(57893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 13, 11, 61, 87, 84, 6],⟨areaIndex (0,5,8),true,(67127/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[40, 56, 58, 62, 100, 99, 95],⟨areaIndex (0,1,8),true,(4567/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[41, 57, 59, 63, 72, 23, 22],⟨areaIndex (2,5,8),true,(22917/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[42, 58, 60, 64, 7, 70, 67],⟨areaIndex (2,7,8),true,(49887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[43, 59, 61, 65, 16, 35, 30],⟨areaIndex (5,7,8),true,(19941/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[7, 0, 16, 64, 75, 9],⟨areaIndex (2,3,8),true,(5047/40000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 17],⟨areaIndex (2,3,5),true,(703871/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 87, 79],⟨areaIndex (0,1,9),true,(150893/500000)⟩⟩,
   .regular ⟨.polynomial 24,[99, 17, 75],⟨areaIndex (0,2,4),true,(344149/1000000)⟩⟩, .regular ⟨.polynomial 25,[100, 17, 5],⟨areaIndex (0,2,8),true,(310699/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(310699/1000000)⟩, ⟨areaIndex (0,2,4),true,(344149/1000000)⟩, ⟨areaIndex (0,1,9),true,(150893/500000)⟩,
   ⟨areaIndex (2,3,5),true,(703871/1000000)⟩, ⟨areaIndex (2,3,8),true,(5047/40000)⟩, ⟨areaIndex (5,7,8),true,(19941/125000)⟩,
   ⟨areaIndex (2,7,8),true,(49887/500000)⟩, ⟨areaIndex (2,5,8),true,(22917/62500)⟩, ⟨areaIndex (0,1,8),true,(4567/31250)⟩,
   ⟨areaIndex (0,5,8),true,(67127/500000)⟩, ⟨areaIndex (0,1,7),true,(57893/500000)⟩, ⟨areaIndex (3,7,9),true,(74093/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[96, 9, 69],⟨areaIndex (0,3,5),true,(160127/500000)⟩⟩, .regular ⟨.polynomial 27,[85, 83, 12],⟨areaIndex (1,3,9),true,(167093/500000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 84, 38],⟨areaIndex (1,5,9),true,(198447/500000)⟩⟩, .regular ⟨.polynomial 29,[7, 40, 74],⟨areaIndex (2,3,4),true,(341061/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[75, 25, 27],⟨areaIndex (3,4,7),true,(57887/200000)⟩⟩, .regular ⟨.polynomial 31,[112, 3, 7, 90, 58],⟨areaIndex (0,1,3),true,(45399/200000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 82, 9, 83, 31],⟨areaIndex (2,3,7),true,(72959/500000)⟩⟩, .regular ⟨.polynomial 32,[10, 28, 0, 76, 19],⟨areaIndex (2,3,8),true,(25603/200000)⟩⟩,
   .regular ⟨.polynomial 4,[115, 11, 7, 36, 63],⟨areaIndex (0,2,5),true,(164929/1000000)⟩⟩, .regular ⟨.polynomial 6,[40, 93, 85, 95, 86, 94, 66],⟨areaIndex (4,5,7),true,(35027/200000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 47, 79, 11, 106, 41, 34],⟨areaIndex (0,5,8),true,(6397/40000)⟩⟩, .regular ⟨.polynomial 34,[97, 87, 6, 39, 95, 42, 38],⟨areaIndex (1,4,7),true,(168963/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(168963/1000000)⟩, ⟨areaIndex (0,5,8),true,(6397/40000)⟩, ⟨areaIndex (4,5,7),true,(35027/200000)⟩,
   ⟨areaIndex (0,2,5),true,(164929/1000000)⟩, ⟨areaIndex (2,3,8),true,(25603/200000)⟩, ⟨areaIndex (2,3,7),true,(72959/500000)⟩,
   ⟨areaIndex (0,1,3),true,(45399/200000)⟩, ⟨areaIndex (3,4,7),true,(57887/200000)⟩, ⟨areaIndex (2,3,4),true,(341061/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(198447/500000)⟩, ⟨areaIndex (1,3,9),true,(167093/500000)⟩, ⟨areaIndex (0,3,5),true,(160127/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[13, 81, 49, 11, 12, 84, 39],⟨areaIndex (0,4,8),true,(55091/500000)⟩⟩, .regular ⟨.polynomial 9,[98, 78, 10, 84, 11, 79, 61],⟨areaIndex (1,4,8),true,(38313/250000)⟩⟩,
   .regular ⟨.polynomial 10,[17, 79, 44, 85, 93, 80, 62],⟨areaIndex (2,4,8),true,(126507/1000000)⟩⟩, .regular ⟨.polynomial 36,[18, 105, 14, 89, 6, 26, 77],⟨areaIndex (5,7,9),true,(136993/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[88, 36, 47, 83, 19, 81, 40],⟨areaIndex (5,8,9),true,(85517/500000)⟩⟩, .regular ⟨.polynomial 37,[113, 4, 88],⟨areaIndex (0,3,4),true,(148091/500000)⟩⟩,
   .regular ⟨.polynomial 38,[114, 7, 87],⟨areaIndex (0,3,5),true,(13837/40000)⟩⟩, .regular ⟨.polynomial 14,[107, 103, 12],⟨areaIndex (1,2,3),true,(165959/500000)⟩⟩,
   .regular ⟨.polynomial 39,[108, 8, 97],⟨areaIndex (1,2,4),true,(354963/1000000)⟩⟩, .regular ⟨.polynomial 15,[13, 6, 92],⟨areaIndex (2,3,4),true,(173761/500000)⟩⟩,
   .regular ⟨.polynomial 16,[99, 98, 12],⟨areaIndex (2,4,5),true,(72227/200000)⟩⟩, .regular ⟨.polynomial 17,[99, 97, 7],⟨areaIndex (2,5,9),true,(322993/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(322993/1000000)⟩, ⟨areaIndex (2,4,5),true,(72227/200000)⟩, ⟨areaIndex (2,3,4),true,(173761/500000)⟩,
   ⟨areaIndex (1,2,4),true,(354963/1000000)⟩, ⟨areaIndex (1,2,3),true,(165959/500000)⟩, ⟨areaIndex (0,3,5),true,(13837/40000)⟩,
   ⟨areaIndex (0,3,4),true,(148091/500000)⟩, ⟨areaIndex (5,8,9),true,(85517/500000)⟩, ⟨areaIndex (5,7,9),true,(136993/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(126507/1000000)⟩, ⟨areaIndex (1,4,8),true,(38313/250000)⟩, ⟨areaIndex (0,4,8),true,(55091/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[93, 91, 7],⟨areaIndex (3,5,9),true,(178517/500000)⟩⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (1,2,5),true,(165959/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(326239/500000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(127773/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[91, 110, 118, 38, 15, 14, 93],⟨areaIndex (4,7,8),true,(20947/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[90, 103, 119, 130, 10, 32, 4],⟨areaIndex (3,5,7),true,(81181/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[91, 104, 120, 131, 126, 22, 97],⟨areaIndex (3,7,8),true,(9869/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[92, 105, 121, 132, 20, 38, 14],⟨areaIndex (5,7,8),true,(195331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[92, 101, 21, 128, 131, 111, 8],⟨areaIndex (2,8,9),true,(1737/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[90, 26, 117, 121, 141, 34, 15],⟨areaIndex (0,4,7),true,(4167/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[91, 27, 118, 122, 42, 34, 130],⟨areaIndex (0,7,8),true,(66673/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[62, 5, 111, 28, 9, 120],⟨areaIndex (1,5,7),true,(211011/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(211011/1000000)⟩, ⟨areaIndex (0,7,8),true,(66673/500000)⟩, ⟨areaIndex (0,4,7),true,(4167/25000)⟩,
   ⟨areaIndex (2,8,9),true,(1737/12500)⟩, ⟨areaIndex (5,7,8),true,(195331/1000000)⟩, ⟨areaIndex (3,7,8),true,(9869/100000)⟩,
   ⟨areaIndex (3,5,7),true,(81181/200000)⟩, ⟨areaIndex (4,7,8),true,(20947/200000)⟩, ⟨areaIndex (2,3,4),false,(127773/200000)⟩,
   ⟨areaIndex (2,4,5),false,(326239/500000)⟩, ⟨areaIndex (1,2,5),true,(165959/500000)⟩, ⟨areaIndex (3,5,9),true,(178517/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[9, 26, 112, 113, 15, 10],⟨areaIndex (1,2,7),true,(97903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 27, 113, 114, 15, 40],⟨areaIndex (2,3,7),true,(74929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 28, 114, 115, 65, 110],⟨areaIndex (3,5,7),false,(635189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 29, 115, 116, 118, 109, 14],⟨areaIndex (3,7,9),true,(19643/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[90, 24, 114, 116, 150, 147, 42],⟨areaIndex (0,1,7),true,(59289/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[90, 106, 108, 112, 35, 149, 43],⟨areaIndex (0,1,8),true,(151731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[91, 107, 109, 113, 4, 119, 116],⟨areaIndex (2,7,8),true,(100619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 11, 12, 112, 46, 5],⟨areaIndex (2,3,8),true,(65651/500000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 13],⟨areaIndex (2,3,5),true,(706159/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 135, 127],⟨areaIndex (0,1,9),true,(152289/500000)⟩⟩,
   .regular ⟨.polynomial 24,[147, 12, 123],⟨areaIndex (0,2,4),true,(8817/25000)⟩⟩, .regular ⟨.polynomial 25,[148, 12, 4],⟨areaIndex (0,2,8),true,(65393/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(65393/200000)⟩, ⟨areaIndex (0,2,4),true,(8817/25000)⟩, ⟨areaIndex (0,1,9),true,(152289/500000)⟩,
   ⟨areaIndex (2,3,5),true,(706159/1000000)⟩, ⟨areaIndex (2,3,8),true,(65651/500000)⟩, ⟨areaIndex (2,7,8),true,(100619/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(151731/1000000)⟩, ⟨areaIndex (0,1,7),true,(59289/500000)⟩, ⟨areaIndex (3,7,9),true,(19643/125000)⟩,
   ⟨areaIndex (3,5,7),false,(635189/1000000)⟩, ⟨areaIndex (2,3,7),true,(74929/500000)⟩, ⟨areaIndex (1,2,7),true,(97903/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 40,[11, 36, 125],⟨areaIndex (1,2,4),true,(179933/500000)⟩⟩, .regular ⟨.polynomial 27,[133, 131, 9],⟨areaIndex (1,3,9),true,(42893/125000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 132, 34],⟨areaIndex (1,5,9),true,(110251/250000)⟩⟩, .regular ⟨.polynomial 29,[7, 36, 122],⟨areaIndex (2,3,4),true,(350809/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[128, 9, 20],⟨areaIndex (2,5,8),true,(7779/20000)⟩⟩, .regular ⟨.polynomial 30,[124, 22, 24],⟨areaIndex (3,4,7),true,(11857/40000)⟩⟩,
   .regular ⟨.polynomial 31,[161, 4, 8, 139, 107],⟨areaIndex (0,1,3),true,(229671/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 131, 29, 132, 28],⟨areaIndex (1,2,7),true,(49301/500000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 132, 11, 133, 29],⟨areaIndex (2,3,7),true,(150653/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 26, 0, 126, 18],⟨areaIndex (2,3,8),true,(65887/500000)⟩⟩,
   .regular ⟨.polynomial 4,[165, 13, 39, 32, 113],⟨areaIndex (0,2,5),true,(36473/200000)⟩⟩, .regular ⟨.polynomial 6,[36, 143, 135, 145, 136, 144, 116],⟨areaIndex (4,5,7),true,(44109/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(44109/250000)⟩, ⟨areaIndex (0,2,5),true,(36473/200000)⟩, ⟨areaIndex (2,3,8),true,(65887/500000)⟩,
   ⟨areaIndex (2,3,7),true,(150653/1000000)⟩, ⟨areaIndex (1,2,7),true,(49301/500000)⟩, ⟨areaIndex (0,1,3),true,(229671/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(11857/40000)⟩, ⟨areaIndex (2,5,8),true,(7779/20000)⟩, ⟨areaIndex (2,3,4),true,(350809/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(110251/250000)⟩, ⟨areaIndex (1,3,9),true,(42893/125000)⟩, ⟨areaIndex (1,2,4),true,(179933/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[41, 45, 129, 13, 156, 37, 32],⟨areaIndex (0,5,8),true,(17241/100000)⟩⟩, .regular ⟨.polynomial 34,[147, 137, 7, 35, 145, 38, 88],⟨areaIndex (1,4,7),true,(181009/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 131, 47, 43, 14, 134, 89],⟨areaIndex (0,4,8),true,(117937/1000000)⟩⟩, .regular ⟨.polynomial 9,[148, 128, 12, 134, 13, 129, 111],⟨areaIndex (1,4,8),true,(3983/25000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 129, 40, 135, 143, 130, 112],⟨areaIndex (2,4,8),true,(64153/500000)⟩⟩, .regular ⟨.polynomial 36,[20, 155, 46, 139, 6, 25, 127],⟨areaIndex (5,7,9),true,(144797/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[138, 33, 43, 133, 21, 131, 38],⟨areaIndex (5,8,9),true,(35119/200000)⟩⟩, .regular ⟨.polynomial 37,[163, 4, 138],⟨areaIndex (0,3,4),true,(303937/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[164, 7, 137],⟨areaIndex (0,3,5),true,(35841/100000)⟩⟩, .regular ⟨.polynomial 14,[13, 153, 12],⟨areaIndex (1,2,3),true,(68451/200000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 8, 147],⟨areaIndex (1,2,4),true,(372611/1000000)⟩⟩, .regular ⟨.polynomial 15,[13, 6, 142],⟨areaIndex (2,3,4),true,(8827/25000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(8827/25000)⟩, ⟨areaIndex (1,2,4),true,(372611/1000000)⟩, ⟨areaIndex (1,2,3),true,(68451/200000)⟩,
   ⟨areaIndex (0,3,5),true,(35841/100000)⟩, ⟨areaIndex (0,3,4),true,(303937/1000000)⟩, ⟨areaIndex (5,8,9),true,(35119/200000)⟩,
   ⟨areaIndex (5,7,9),true,(144797/1000000)⟩, ⟨areaIndex (2,4,8),true,(64153/500000)⟩, ⟨areaIndex (1,4,8),true,(3983/25000)⟩,
   ⟨areaIndex (0,4,8),true,(117937/1000000)⟩, ⟨areaIndex (1,4,7),true,(181009/1000000)⟩, ⟨areaIndex (0,5,8),true,(17241/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 16,[149, 148, 12],⟨areaIndex (2,4,5),true,(90609/250000)⟩⟩, .regular ⟨.polynomial 17,[149, 147, 7],⟨areaIndex (2,5,9),true,(330797/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[143, 141, 7],⟨areaIndex (3,5,9),true,(72319/200000)⟩⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (1,2,5),true,(68451/200000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(16173/25000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(159391/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[141, 160, 168, 37, 15, 14, 143],⟨areaIndex (4,7,8),true,(10683/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[140, 153, 169, 180, 10, 34, 4],⟨areaIndex (3,5,7),true,(83089/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[141, 154, 170, 181, 176, 22, 147],⟨areaIndex (3,7,8),true,(99301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[142, 155, 171, 182, 20, 28, 14],⟨areaIndex (5,7,8),true,(5203/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[142, 151, 21, 178, 181, 161, 8],⟨areaIndex (2,8,9),true,(69911/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[140, 26, 167, 27, 191, 36, 15],⟨areaIndex (0,4,7),true,(21303/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(21303/125000)⟩, ⟨areaIndex (2,8,9),true,(69911/500000)⟩, ⟨areaIndex (5,7,8),true,(5203/25000)⟩,
   ⟨areaIndex (3,7,8),true,(99301/1000000)⟩, ⟨areaIndex (3,5,7),true,(83089/200000)⟩, ⟨areaIndex (4,7,8),true,(10683/100000)⟩,
   ⟨areaIndex (2,3,4),false,(159391/250000)⟩, ⟨areaIndex (2,4,5),false,(16173/25000)⟩, ⟨areaIndex (1,2,5),true,(68451/200000)⟩,
   ⟨areaIndex (3,5,9),true,(72319/200000)⟩, ⟨areaIndex (2,5,9),true,(330797/1000000)⟩, ⟨areaIndex (2,4,5),true,(90609/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[141, 27, 168, 28, 42, 36, 180],⟨areaIndex (0,7,8),true,(137101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[112, 5, 161, 28, 9, 170],⟨areaIndex (1,5,7),true,(219237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[9, 26, 162, 163, 15, 10],⟨areaIndex (1,2,7),true,(102767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 27, 163, 164, 15, 42],⟨areaIndex (2,3,7),true,(76137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 28, 164, 165, 115, 160],⟨areaIndex (3,5,7),false,(316427/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 29, 165, 166, 168, 159, 14],⟨areaIndex (3,7,9),true,(158351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[140, 24, 164, 166, 200, 197, 44],⟨areaIndex (0,1,7),true,(2973/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[140, 156, 158, 162, 36, 199, 45],⟨areaIndex (0,1,8),true,(9529/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[141, 157, 159, 163, 4, 169, 166],⟨areaIndex (2,7,8),true,(100943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 11, 12, 162, 48, 5],⟨areaIndex (2,3,8),true,(6659/50000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 13],⟨areaIndex (2,3,5),true,(353547/500000)⟩⟩, .regular ⟨.polynomial 23,[4, 185, 177],⟨areaIndex (0,1,9),true,(7623/25000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(7623/25000)⟩, ⟨areaIndex (2,3,5),true,(353547/500000)⟩, ⟨areaIndex (2,3,8),true,(6659/50000)⟩,
   ⟨areaIndex (2,7,8),true,(100943/1000000)⟩, ⟨areaIndex (0,1,8),true,(9529/62500)⟩, ⟨areaIndex (0,1,7),true,(2973/25000)⟩,
   ⟨areaIndex (3,7,9),true,(158351/1000000)⟩, ⟨areaIndex (3,5,7),false,(316427/500000)⟩, ⟨areaIndex (2,3,7),true,(76137/500000)⟩,
   ⟨areaIndex (1,2,7),true,(102767/1000000)⟩, ⟨areaIndex (1,5,7),true,(219237/1000000)⟩, ⟨areaIndex (0,7,8),true,(137101/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 24,[197, 12, 173],⟨areaIndex (0,2,4),true,(44553/125000)⟩⟩, .regular ⟨.polynomial 25,[198, 12, 4],⟨areaIndex (0,2,8),true,(82761/250000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 36, 175],⟨areaIndex (1,2,4),true,(47097/125000)⟩⟩, .regular ⟨.polynomial 27,[183, 181, 9],⟨areaIndex (1,3,9),true,(344351/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 182, 34],⟨areaIndex (1,5,9),true,(228517/500000)⟩⟩, .regular ⟨.polynomial 29,[7, 36, 172],⟨areaIndex (2,3,4),true,(177243/500000)⟩⟩,
   .regular ⟨.polynomial 41,[178, 9, 20],⟨areaIndex (2,5,8),true,(402063/1000000)⟩⟩, .regular ⟨.polynomial 30,[174, 22, 24],⟨areaIndex (3,4,7),true,(299131/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[211, 4, 8, 189, 157],⟨areaIndex (0,1,3),true,(230009/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 181, 29, 182, 28],⟨areaIndex (1,2,7),true,(51683/500000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 182, 11, 183, 29],⟨areaIndex (2,3,7),true,(15261/100000)⟩⟩, .regular ⟨.polynomial 32,[12, 26, 0, 176, 18],⟨areaIndex (2,3,8),true,(2084/15625)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(2084/15625)⟩, ⟨areaIndex (2,3,7),true,(15261/100000)⟩, ⟨areaIndex (1,2,7),true,(51683/500000)⟩,
   ⟨areaIndex (0,1,3),true,(230009/1000000)⟩, ⟨areaIndex (3,4,7),true,(299131/1000000)⟩, ⟨areaIndex (2,5,8),true,(402063/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(177243/500000)⟩, ⟨areaIndex (1,5,9),true,(228517/500000)⟩, ⟨areaIndex (1,3,9),true,(344351/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(47097/125000)⟩, ⟨areaIndex (0,2,8),true,(82761/250000)⟩, ⟨areaIndex (0,2,4),true,(44553/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 4,[215, 13, 39, 32, 163],⟨areaIndex (0,2,5),true,(190383/1000000)⟩⟩, .regular ⟨.polynomial 43,[0, 178, 40, 6, 136],⟨areaIndex (0,5,8),true,(223/1250)⟩⟩,
   .regular ⟨.polynomial 6,[37, 194, 186, 196, 187, 195, 167],⟨areaIndex (4,5,7),true,(17661/100000)⟩⟩, .regular ⟨.polynomial 34,[197, 187, 7, 35, 195, 38, 138],⟨areaIndex (1,4,7),true,(92771/500000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 181, 47, 43, 14, 184, 139],⟨areaIndex (0,4,8),true,(121191/1000000)⟩⟩, .regular ⟨.polynomial 44,[220, 180, 12, 209, 17, 182, 171],⟨areaIndex (1,3,8),true,(47229/500000)⟩⟩,
   .regular ⟨.polynomial 9,[199, 179, 13, 185, 14, 180, 162],⟨areaIndex (1,4,8),true,(161291/1000000)⟩⟩, .regular ⟨.polynomial 10,[20, 180, 41, 186, 194, 181, 163],⟨areaIndex (2,4,8),true,(64653/500000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 206, 47, 190, 7, 26, 178],⟨areaIndex (5,7,9),true,(147931/1000000)⟩⟩, .regular ⟨.polynomial 12,[189, 34, 44, 184, 22, 182, 39],⟨areaIndex (5,8,9),true,(35281/200000)⟩⟩,
   .regular ⟨.polynomial 37,[214, 5, 189],⟨areaIndex (0,3,4),true,(307191/1000000)⟩⟩, .regular ⟨.polynomial 38,[215, 9, 188],⟨areaIndex (0,3,5),true,(911/2500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(911/2500)⟩, ⟨areaIndex (0,3,4),true,(307191/1000000)⟩, ⟨areaIndex (5,8,9),true,(35281/200000)⟩,
   ⟨areaIndex (5,7,9),true,(147931/1000000)⟩, ⟨areaIndex (2,4,8),true,(64653/500000)⟩, ⟨areaIndex (1,4,8),true,(161291/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(47229/500000)⟩, ⟨areaIndex (0,4,8),true,(121191/1000000)⟩, ⟨areaIndex (1,4,7),true,(92771/500000)⟩,
   ⟨areaIndex (4,5,7),true,(17661/100000)⟩, ⟨areaIndex (0,5,8),true,(223/1250)⟩, ⟨areaIndex (0,2,5),true,(190383/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 14,[14, 204, 13],⟨areaIndex (1,2,3),true,(21811/62500)⟩⟩, .regular ⟨.polynomial 39,[15, 9, 198],⟨areaIndex (1,2,4),true,(95477/250000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 7, 193],⟨areaIndex (1,3,4),true,(348749/1000000)⟩⟩, .regular ⟨.polynomial 15,[15, 7, 194],⟨areaIndex (2,3,4),true,(177841/500000)⟩⟩,
   .regular ⟨.polynomial 16,[201, 200, 13],⟨areaIndex (2,4,5),true,(36261/100000)⟩⟩, .regular ⟨.polynomial 17,[201, 199, 8],⟨areaIndex (2,5,9),true,(333931/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[195, 193, 8],⟨areaIndex (3,5,9),true,(72481/200000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(21811/62500)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(322159/500000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(63739/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[193, 212, 220, 39, 17, 15, 195],⟨areaIndex (4,7,8),true,(53811/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[192, 205, 221, 232, 11, 36, 4],⟨areaIndex (3,5,7),true,(418749/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(418749/1000000)⟩, ⟨areaIndex (4,7,8),true,(53811/500000)⟩, ⟨areaIndex (2,3,4),false,(63739/100000)⟩,
   ⟨areaIndex (2,4,5),false,(322159/500000)⟩, ⟨areaIndex (1,2,5),true,(21811/62500)⟩, ⟨areaIndex (3,5,9),true,(72481/200000)⟩,
   ⟨areaIndex (2,5,9),true,(333931/1000000)⟩, ⟨areaIndex (2,4,5),true,(36261/100000)⟩, ⟨areaIndex (2,3,4),true,(177841/500000)⟩,
   ⟨areaIndex (1,3,4),true,(348749/1000000)⟩, ⟨areaIndex (1,2,4),true,(95477/250000)⟩, ⟨areaIndex (1,2,3),true,(21811/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[193, 206, 222, 233, 228, 24, 199],⟨areaIndex (3,7,8),true,(49781/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[194, 207, 223, 234, 23, 30, 15],⟨areaIndex (5,7,8),true,(53351/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[194, 203, 24, 230, 233, 213, 8],⟨areaIndex (2,8,9),true,(17521/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[192, 28, 219, 29, 243, 38, 16],⟨areaIndex (0,4,7),true,(86369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[193, 29, 220, 30, 44, 38, 232],⟨areaIndex (0,7,8),true,(5519/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[164, 5, 213, 30, 9, 222],⟨areaIndex (1,5,7),true,(111793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[165, 6, 214, 31, 13, 210],⟨areaIndex (4,5,7),true,(176947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[166, 208, 36, 31, 249, 34, 246],⟨areaIndex (0,1,8),true,(76867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[167, 209, 37, 32, 31, 20],⟨areaIndex (0,5,8),true,(36211/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[12, 2, 217, 218, 19, 13],⟨areaIndex (1,2,7),true,(52747/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[13, 3, 218, 219, 18, 47],⟨areaIndex (2,3,7),true,(153399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 4, 219, 220, 170, 215],⟨areaIndex (3,5,7),false,(631747/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(631747/1000000)⟩, ⟨areaIndex (2,3,7),true,(153399/1000000)⟩, ⟨areaIndex (1,2,7),true,(52747/500000)⟩,
   ⟨areaIndex (0,5,8),true,(36211/200000)⟩, ⟨areaIndex (0,1,8),true,(76867/500000)⟩, ⟨areaIndex (4,5,7),true,(176947/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(111793/500000)⟩, ⟨areaIndex (0,7,8),true,(5519/40000)⟩, ⟨areaIndex (0,4,7),true,(86369/500000)⟩,
   ⟨areaIndex (2,8,9),true,(17521/125000)⟩, ⟨areaIndex (5,7,8),true,(53351/250000)⟩, ⟨areaIndex (3,7,8),true,(49781/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 5, 220, 221, 223, 214, 17],⟨areaIndex (3,7,9),true,(39683/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[195, 28, 219, 221, 255, 252, 49],⟨areaIndex (0,1,7),true,(59481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[195, 211, 213, 217, 3, 223, 220],⟨areaIndex (2,7,8),true,(101093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 13, 14, 216, 52, 4],⟨areaIndex (2,3,8),true,(67009/500000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 15],⟨areaIndex (2,3,5),true,(141501/200000)⟩⟩, .regular ⟨.polynomial 23,[3, 239, 231],⟨areaIndex (0,1,9),true,(152481/500000)⟩⟩,
   .regular ⟨.polynomial 24,[251, 14, 227],⟨areaIndex (0,2,4),true,(179369/500000)⟩⟩, .regular ⟨.polynomial 25,[252, 14, 4],⟨areaIndex (0,2,8),true,(83017/250000)⟩⟩,
   .regular ⟨.polynomial 26,[248, 11, 221],⟨areaIndex (0,3,5),true,(73411/200000)⟩⟩, .regular ⟨.polynomial 40,[11, 41, 230],⟨areaIndex (1,2,4),true,(96009/250000)⟩⟩,
   .regular ⟨.polynomial 27,[238, 236, 9],⟨areaIndex (1,3,9),true,(86183/250000)⟩⟩, .regular ⟨.polynomial 28,[17, 237, 38],⟨areaIndex (1,5,9),true,(464517/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(464517/1000000)⟩, ⟨areaIndex (1,3,9),true,(86183/250000)⟩, ⟨areaIndex (1,2,4),true,(96009/250000)⟩,
   ⟨areaIndex (0,3,5),true,(73411/200000)⟩, ⟨areaIndex (0,2,8),true,(83017/250000)⟩, ⟨areaIndex (0,2,4),true,(179369/500000)⟩,
   ⟨areaIndex (0,1,9),true,(152481/500000)⟩, ⟨areaIndex (2,3,5),true,(141501/200000)⟩, ⟨areaIndex (2,3,8),true,(67009/500000)⟩,
   ⟨areaIndex (2,7,8),true,(101093/1000000)⟩, ⟨areaIndex (0,1,7),true,(59481/500000)⟩, ⟨areaIndex (3,7,9),true,(39683/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 29,[8, 40, 227],⟨areaIndex (2,3,4),true,(89081/250000)⟩⟩, .regular ⟨.polynomial 46,[234, 233, 18],⟨areaIndex (2,4,5),true,(362947/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[234, 11, 24],⟨areaIndex (2,5,8),true,(407497/1000000)⟩⟩, .regular ⟨.polynomial 30,[230, 26, 28],⟨areaIndex (3,4,7),true,(37523/125000)⟩⟩,
   .regular ⟨.polynomial 31,[267, 5, 10, 245, 213],⟨areaIndex (0,1,3),true,(115037/500000)⟩⟩, .regular ⟨.polynomial 42,[7, 237, 33, 238, 32],⟨areaIndex (1,2,7),true,(105801/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 238, 13, 239, 33],⟨areaIndex (2,3,7),true,(153551/1000000)⟩⟩, .regular ⟨.polynomial 32,[14, 30, 0, 232, 19],⟨areaIndex (2,3,8),true,(26821/200000)⟩⟩,
   .regular ⟨.polynomial 4,[271, 15, 11, 36, 219],⟨areaIndex (0,2,5),true,(3061/15625)⟩⟩, .regular ⟨.polynomial 43,[0, 234, 12, 6, 192],⟨areaIndex (0,5,8),true,(184997/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 34, 242, 238, 193],⟨areaIndex (4,5,7),true,(177103/1000000)⟩⟩, .regular ⟨.polynomial 34,[44, 243, 7, 39, 251, 9, 194],⟨areaIndex (1,4,7),true,(23559/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(23559/125000)⟩, ⟨areaIndex (4,5,7),true,(177103/1000000)⟩, ⟨areaIndex (0,5,8),true,(184997/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(3061/15625)⟩, ⟨areaIndex (2,3,8),true,(26821/200000)⟩, ⟨areaIndex (2,3,7),true,(153551/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(105801/1000000)⟩, ⟨areaIndex (0,1,3),true,(115037/500000)⟩, ⟨areaIndex (3,4,7),true,(37523/125000)⟩,
   ⟨areaIndex (2,5,8),true,(407497/1000000)⟩, ⟨areaIndex (2,4,5),true,(362947/1000000)⟩, ⟨areaIndex (2,3,4),true,(89081/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[17, 237, 52, 15, 16, 240, 195],⟨areaIndex (0,4,8),true,(123161/1000000)⟩⟩, .regular ⟨.polynomial 44,[276, 236, 13, 265, 19, 238, 227],⟨areaIndex (1,3,8),true,(95289/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[255, 235, 14, 241, 15, 236, 218],⟨areaIndex (1,4,8),true,(16219/100000)⟩⟩, .regular ⟨.polynomial 10,[22, 236, 45, 242, 250, 237, 219],⟨areaIndex (2,4,8),true,(129711/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[23, 262, 19, 246, 7, 27, 234],⟨areaIndex (5,7,9),true,(149981/1000000)⟩⟩, .regular ⟨.polynomial 12,[245, 38, 15, 240, 24, 238, 43],⟨areaIndex (5,8,9),true,(88319/500000)⟩⟩,
   .regular ⟨.polynomial 37,[270, 5, 245],⟨areaIndex (0,3,4),true,(309161/1000000)⟩⟩, .regular ⟨.polynomial 38,[271, 9, 244],⟨areaIndex (0,3,5),true,(370997/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 260, 13],⟨areaIndex (1,2,3),true,(11011/31250)⟩⟩, .regular ⟨.polynomial 39,[15, 9, 254],⟨areaIndex (1,2,4),true,(387273/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 7, 249],⟨areaIndex (1,3,4),true,(350479/1000000)⟩⟩, .regular ⟨.polynomial 15,[15, 7, 250],⟨areaIndex (2,3,4),true,(22301/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(22301/62500)⟩, ⟨areaIndex (1,3,4),true,(350479/1000000)⟩, ⟨areaIndex (1,2,4),true,(387273/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(11011/31250)⟩, ⟨areaIndex (0,3,5),true,(370997/1000000)⟩, ⟨areaIndex (0,3,4),true,(309161/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(88319/500000)⟩, ⟨areaIndex (5,7,9),true,(149981/1000000)⟩, ⟨areaIndex (2,4,8),true,(129711/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(16219/100000)⟩, ⟨areaIndex (1,3,8),true,(95289/1000000)⟩, ⟨areaIndex (0,4,8),true,(123161/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 16,[257, 256, 13],⟨areaIndex (2,4,5),true,(363103/1000000)⟩⟩, .regular ⟨.polynomial 17,[257, 255, 8],⟨areaIndex (2,5,9),true,(335981/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[251, 249, 8],⟨areaIndex (3,5,9),true,(181319/500000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(11011/31250)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(40199/62500)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(636897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[249, 268, 276, 40, 17, 15, 251],⟨areaIndex (4,7,8),true,(108057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[248, 261, 277, 288, 11, 38, 4],⟨areaIndex (3,5,7),true,(84009/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[249, 262, 278, 289, 284, 24, 255],⟨areaIndex (3,7,8),true,(623/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[250, 263, 279, 290, 23, 30, 15],⟨areaIndex (5,7,8),true,(53879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[250, 259, 24, 286, 289, 269, 8],⟨areaIndex (2,8,9),true,(28079/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[248, 28, 275, 29, 299, 40, 16],⟨areaIndex (0,4,7),true,(174039/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(174039/1000000)⟩, ⟨areaIndex (2,8,9),true,(28079/200000)⟩, ⟨areaIndex (5,7,8),true,(53879/250000)⟩,
   ⟨areaIndex (3,7,8),true,(623/6250)⟩, ⟨areaIndex (3,5,7),true,(84009/200000)⟩, ⟨areaIndex (4,7,8),true,(108057/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(636897/1000000)⟩, ⟨areaIndex (2,4,5),false,(40199/62500)⟩, ⟨areaIndex (1,2,5),true,(11011/31250)⟩,
   ⟨areaIndex (3,5,9),true,(181319/500000)⟩, ⟨areaIndex (2,5,9),true,(335981/1000000)⟩, ⟨areaIndex (2,4,5),true,(363103/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[249, 29, 276, 30, 52, 40, 288],⟨areaIndex (0,7,8),true,(69237/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[220, 5, 269, 30, 9, 278],⟨areaIndex (1,5,7),true,(14103/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[221, 6, 270, 31, 13, 266],⟨areaIndex (4,5,7),true,(88847/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[222, 264, 36, 31, 305, 34, 302],⟨areaIndex (0,1,8),true,(19323/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[223, 265, 37, 32, 31, 20],⟨areaIndex (0,5,8),true,(11673/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[12, 2, 273, 274, 19, 13],⟨areaIndex (1,2,7),true,(1671/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[13, 3, 274, 275, 18, 49],⟨areaIndex (2,3,7),true,(153893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 4, 275, 276, 226, 271],⟨areaIndex (3,5,7),false,(631261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 5, 276, 277, 279, 270, 17],⟨areaIndex (3,7,9),true,(79441/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[251, 28, 275, 277, 311, 308, 51],⟨areaIndex (0,1,7),true,(118967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[251, 267, 269, 273, 3, 279, 276],⟨areaIndex (2,7,8),true,(2529/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 13, 14, 272, 54, 4],⟨areaIndex (2,3,8),true,(134391/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(134391/1000000)⟩, ⟨areaIndex (2,7,8),true,(2529/25000)⟩, ⟨areaIndex (0,1,7),true,(118967/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(79441/500000)⟩, ⟨areaIndex (3,5,7),false,(631261/1000000)⟩, ⟨areaIndex (2,3,7),true,(153893/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(1671/15625)⟩, ⟨areaIndex (0,5,8),true,(11673/62500)⟩, ⟨areaIndex (0,1,8),true,(19323/125000)⟩,
   ⟨areaIndex (4,5,7),true,(88847/500000)⟩, ⟨areaIndex (1,5,7),true,(14103/62500)⟩, ⟨areaIndex (0,7,8),true,(69237/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 22,[1, 15],⟨areaIndex (2,3,5),true,(70769/100000)⟩⟩, .regular ⟨.polynomial 23,[3, 295, 287],⟨areaIndex (0,1,9),true,(304967/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[307, 14, 283],⟨areaIndex (0,2,4),true,(360039/1000000)⟩⟩, .regular ⟨.polynomial 25,[308, 14, 4],⟨areaIndex (0,2,8),true,(166317/500000)⟩⟩,
   .regular ⟨.polynomial 26,[304, 11, 277],⟨areaIndex (0,3,5),true,(11649/31250)⟩⟩, .regular ⟨.polynomial 40,[11, 41, 286],⟨areaIndex (1,2,4),true,(6069/15625)⟩⟩,
   .regular ⟨.polynomial 27,[294, 292, 9],⟨areaIndex (1,3,9),true,(172441/500000)⟩⟩, .regular ⟨.polynomial 28,[17, 293, 38],⟨areaIndex (1,5,9),true,(468629/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 40, 283],⟨areaIndex (2,3,4),true,(178551/500000)⟩⟩, .regular ⟨.polynomial 46,[290, 289, 18],⟨areaIndex (2,4,5),true,(181847/500000)⟩⟩,
   .regular ⟨.polynomial 41,[290, 11, 24],⟨areaIndex (2,5,8),true,(102419/250000)⟩⟩, .regular ⟨.polynomial 30,[286, 26, 28],⟨areaIndex (3,4,7),true,(300737/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(300737/1000000)⟩, ⟨areaIndex (2,5,8),true,(102419/250000)⟩, ⟨areaIndex (2,4,5),true,(181847/500000)⟩,
   ⟨areaIndex (2,3,4),true,(178551/500000)⟩, ⟨areaIndex (1,5,9),true,(468629/1000000)⟩, ⟨areaIndex (1,3,9),true,(172441/500000)⟩,
   ⟨areaIndex (1,2,4),true,(6069/15625)⟩, ⟨areaIndex (0,3,5),true,(11649/31250)⟩, ⟨areaIndex (0,2,8),true,(166317/500000)⟩,
   ⟨areaIndex (0,2,4),true,(360039/1000000)⟩, ⟨areaIndex (0,1,9),true,(304967/1000000)⟩, ⟨areaIndex (2,3,5),true,(70769/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[323, 5, 10, 301, 269],⟨areaIndex (0,1,3),true,(57523/250000)⟩⟩, .regular ⟨.polynomial 42,[7, 293, 33, 294, 32],⟨areaIndex (1,2,7),true,(107109/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 294, 13, 295, 33],⟨areaIndex (2,3,7),true,(153961/1000000)⟩⟩, .regular ⟨.polynomial 32,[14, 30, 0, 288, 19],⟨areaIndex (2,3,8),true,(13443/100000)⟩⟩,
   .regular ⟨.polynomial 4,[327, 15, 11, 36, 275],⟨areaIndex (0,2,5),true,(199207/1000000)⟩⟩, .regular ⟨.polynomial 43,[0, 290, 12, 6, 248],⟨areaIndex (0,5,8),true,(94399/500000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 34, 298, 294, 249],⟨areaIndex (4,5,7),true,(177967/1000000)⟩⟩, .regular ⟨.polynomial 34,[44, 299, 7, 39, 307, 9, 250],⟨areaIndex (1,4,7),true,(95029/500000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 293, 52, 15, 16, 296, 251],⟨areaIndex (0,4,8),true,(124333/1000000)⟩⟩, .regular ⟨.polynomial 44,[332, 292, 13, 321, 19, 294, 283],⟨areaIndex (1,3,8),true,(1496/15625)⟩⟩,
   .regular ⟨.polynomial 9,[311, 291, 14, 297, 15, 292, 274],⟨areaIndex (1,4,8),true,(81339/500000)⟩⟩, .regular ⟨.polynomial 10,[22, 292, 45, 298, 306, 293, 275],⟨areaIndex (2,4,8),true,(129967/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(129967/1000000)⟩, ⟨areaIndex (1,4,8),true,(81339/500000)⟩, ⟨areaIndex (1,3,8),true,(1496/15625)⟩,
   ⟨areaIndex (0,4,8),true,(124333/1000000)⟩, ⟨areaIndex (1,4,7),true,(95029/500000)⟩, ⟨areaIndex (4,5,7),true,(177967/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(94399/500000)⟩, ⟨areaIndex (0,2,5),true,(199207/1000000)⟩, ⟨areaIndex (2,3,8),true,(13443/100000)⟩,
   ⟨areaIndex (2,3,7),true,(153961/1000000)⟩, ⟨areaIndex (1,2,7),true,(107109/1000000)⟩, ⟨areaIndex (0,1,3),true,(57523/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 36,[23, 318, 19, 302, 7, 27, 290],⟨areaIndex (5,7,9),true,(151243/1000000)⟩⟩, .regular ⟨.polynomial 12,[301, 38, 15, 296, 24, 294, 43],⟨areaIndex (5,8,9),true,(11059/62500)⟩⟩,
   .regular ⟨.polynomial 37,[326, 5, 301],⟨areaIndex (0,3,4),true,(310333/1000000)⟩⟩, .regular ⟨.polynomial 38,[327, 9, 300],⟨areaIndex (0,3,5),true,(187399/500000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 316, 13],⟨areaIndex (1,2,3),true,(35407/100000)⟩⟩, .regular ⟨.polynomial 39,[15, 9, 310],⟨areaIndex (1,2,4),true,(390167/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 7, 305],⟨areaIndex (1,3,4),true,(175711/500000)⟩⟩, .regular ⟨.polynomial 15,[15, 7, 306],⟨areaIndex (2,3,4),true,(357397/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[313, 312, 13],⟨areaIndex (2,4,5),true,(363967/1000000)⟩⟩, .regular ⟨.polynomial 17,[313, 311, 8],⟨areaIndex (2,5,9),true,(337243/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[307, 305, 8],⟨areaIndex (3,5,9),true,(5671/15625)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(35407/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(35407/100000)⟩, ⟨areaIndex (3,5,9),true,(5671/15625)⟩, ⟨areaIndex (2,5,9),true,(337243/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(363967/1000000)⟩, ⟨areaIndex (2,3,4),true,(357397/1000000)⟩, ⟨areaIndex (1,3,4),true,(175711/500000)⟩,
   ⟨areaIndex (1,2,4),true,(390167/1000000)⟩, ⟨areaIndex (1,2,3),true,(35407/100000)⟩, ⟨areaIndex (0,3,5),true,(187399/500000)⟩,
   ⟨areaIndex (0,3,4),true,(310333/1000000)⟩, ⟨areaIndex (5,8,9),true,(11059/62500)⟩, ⟨areaIndex (5,7,9),true,(151243/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(642603/1000000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(636033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[305, 324, 332, 40, 17, 15, 307],⟨areaIndex (4,7,8),true,(108309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[304, 317, 333, 344, 11, 38, 4],⟨areaIndex (3,5,7),true,(4209/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[305, 318, 334, 345, 340, 24, 311],⟨areaIndex (3,7,8),true,(99733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[306, 319, 335, 346, 23, 30, 15],⟨areaIndex (5,7,8),true,(43339/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[306, 315, 24, 342, 345, 325, 8],⟨areaIndex (2,8,9),true,(70267/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[304, 28, 331, 29, 355, 40, 16],⟨areaIndex (0,4,7),true,(10923/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[305, 29, 332, 30, 52, 40, 344],⟨areaIndex (0,7,8),true,(69387/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[276, 5, 325, 30, 9, 334],⟨areaIndex (1,5,7),true,(113389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[277, 6, 326, 31, 13, 322],⟨areaIndex (4,5,7),true,(178437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[278, 320, 36, 31, 361, 34, 358],⟨areaIndex (0,1,8),true,(77461/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(77461/500000)⟩, ⟨areaIndex (4,5,7),true,(178437/1000000)⟩, ⟨areaIndex (1,5,7),true,(113389/500000)⟩,
   ⟨areaIndex (0,7,8),true,(69387/500000)⟩, ⟨areaIndex (0,4,7),true,(10923/62500)⟩, ⟨areaIndex (2,8,9),true,(70267/500000)⟩,
   ⟨areaIndex (5,7,8),true,(43339/200000)⟩, ⟨areaIndex (3,7,8),true,(99733/1000000)⟩, ⟨areaIndex (3,5,7),true,(4209/10000)⟩,
   ⟨areaIndex (4,7,8),true,(108309/1000000)⟩, ⟨areaIndex (2,3,4),false,(636033/1000000)⟩, ⟨areaIndex (2,4,5),false,(642603/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[279, 321, 37, 32, 31, 20],⟨areaIndex (0,5,8),true,(37943/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[12, 2, 329, 330, 19, 13],⟨areaIndex (1,2,7),true,(26927/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[13, 3, 330, 331, 18, 49],⟨areaIndex (2,3,7),true,(154143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 4, 331, 332, 282, 327],⟨areaIndex (3,5,7),false,(157753/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 5, 332, 333, 335, 326, 17],⟨areaIndex (3,7,9),true,(31797/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[307, 28, 331, 333, 367, 364, 51],⟨areaIndex (0,1,7),true,(14871/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[307, 323, 325, 329, 3, 335, 332],⟨areaIndex (2,7,8),true,(101193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 13, 14, 328, 54, 4],⟨areaIndex (2,3,8),true,(13457/100000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 15],⟨areaIndex (2,3,5),true,(11059/15625)⟩⟩, .regular ⟨.polynomial 23,[3, 351, 343],⟨areaIndex (0,1,9),true,(38121/125000)⟩⟩,
   .regular ⟨.polynomial 24,[363, 14, 339],⟨areaIndex (0,2,4),true,(5637/15625)⟩⟩, .regular ⟨.polynomial 25,[364, 14, 4],⟨areaIndex (0,2,8),true,(332967/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(332967/1000000)⟩, ⟨areaIndex (0,2,4),true,(5637/15625)⟩, ⟨areaIndex (0,1,9),true,(38121/125000)⟩,
   ⟨areaIndex (2,3,5),true,(11059/15625)⟩, ⟨areaIndex (2,3,8),true,(13457/100000)⟩, ⟨areaIndex (2,7,8),true,(101193/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(14871/125000)⟩, ⟨areaIndex (3,7,9),true,(31797/200000)⟩, ⟨areaIndex (3,5,7),false,(157753/250000)⟩,
   ⟨areaIndex (2,3,7),true,(154143/1000000)⟩, ⟨areaIndex (1,2,7),true,(26927/250000)⟩, ⟨areaIndex (0,5,8),true,(37943/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 26,[360, 11, 333],⟨areaIndex (0,3,5),true,(75143/200000)⟩⟩, .regular ⟨.polynomial 40,[11, 41, 342],⟨areaIndex (1,2,4),true,(195383/500000)⟩⟩,
   .regular ⟨.polynomial 27,[350, 348, 9],⟨areaIndex (1,3,9),true,(68997/200000)⟩⟩, .regular ⟨.polynomial 28,[17, 349, 38],⟨areaIndex (1,5,9),true,(471021/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 40, 339],⟨areaIndex (2,3,4),true,(357537/1000000)⟩⟩, .regular ⟨.polynomial 46,[346, 345, 18],⟨areaIndex (2,4,5),true,(364437/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[346, 11, 24],⟨areaIndex (2,5,8),true,(51361/125000)⟩⟩, .regular ⟨.polynomial 30,[342, 26, 28],⟨areaIndex (3,4,7),true,(150521/500000)⟩⟩,
   .regular ⟨.polynomial 31,[379, 5, 10, 357, 325],⟨areaIndex (0,1,3),true,(115051/500000)⟩⟩, .regular ⟨.polynomial 42,[7, 349, 33, 350, 32],⟨areaIndex (1,2,7),true,(21559/200000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 350, 13, 351, 33],⟨areaIndex (2,3,7),true,(2409/15625)⟩⟩, .regular ⟨.polynomial 32,[14, 30, 0, 344, 19],⟨areaIndex (2,3,8),true,(33647/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(33647/250000)⟩, ⟨areaIndex (2,3,7),true,(2409/15625)⟩, ⟨areaIndex (1,2,7),true,(21559/200000)⟩,
   ⟨areaIndex (0,1,3),true,(115051/500000)⟩, ⟨areaIndex (3,4,7),true,(150521/500000)⟩, ⟨areaIndex (2,5,8),true,(51361/125000)⟩,
   ⟨areaIndex (2,4,5),true,(364437/1000000)⟩, ⟨areaIndex (2,3,4),true,(357537/1000000)⟩, ⟨areaIndex (1,5,9),true,(471021/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(68997/200000)⟩, ⟨areaIndex (1,2,4),true,(195383/500000)⟩, ⟨areaIndex (0,3,5),true,(75143/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 4,[383, 15, 11, 36, 331],⟨areaIndex (0,2,5),true,(50229/250000)⟩⟩, .regular ⟨.polynomial 43,[0, 346, 12, 6, 304],⟨areaIndex (0,5,8),true,(190807/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 34, 354, 350, 305],⟨areaIndex (4,5,7),true,(35731/200000)⟩⟩, .regular ⟨.polynomial 34,[44, 355, 7, 39, 363, 9, 306],⟨areaIndex (1,4,7),true,(4773/25000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 349, 52, 15, 16, 352, 307],⟨areaIndex (0,4,8),true,(12497/100000)⟩⟩, .regular ⟨.polynomial 44,[388, 348, 13, 377, 19, 350, 339],⟨areaIndex (1,3,8),true,(96009/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[367, 347, 14, 353, 15, 348, 330],⟨areaIndex (1,4,8),true,(162963/1000000)⟩⟩, .regular ⟨.polynomial 10,[22, 348, 45, 354, 362, 349, 331],⟨areaIndex (2,4,8),true,(130121/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[23, 374, 19, 358, 7, 27, 346],⟨areaIndex (5,7,9),true,(151901/1000000)⟩⟩, .regular ⟨.polynomial 12,[357, 38, 15, 352, 24, 350, 43],⟨areaIndex (5,8,9),true,(88663/500000)⟩⟩,
   .regular ⟨.polynomial 37,[382, 5, 357],⟨areaIndex (0,3,4),true,(31097/100000)⟩⟩, .regular ⟨.polynomial 38,[383, 9, 356],⟨areaIndex (0,3,5),true,(376807/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(376807/1000000)⟩, ⟨areaIndex (0,3,4),true,(31097/100000)⟩, ⟨areaIndex (5,8,9),true,(88663/500000)⟩,
   ⟨areaIndex (5,7,9),true,(151901/1000000)⟩, ⟨areaIndex (2,4,8),true,(130121/1000000)⟩, ⟨areaIndex (1,4,8),true,(162963/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(96009/1000000)⟩, ⟨areaIndex (0,4,8),true,(12497/100000)⟩, ⟨areaIndex (1,4,7),true,(4773/25000)⟩,
   ⟨areaIndex (4,5,7),true,(35731/200000)⟩, ⟨areaIndex (0,5,8),true,(190807/1000000)⟩, ⟨areaIndex (0,2,5),true,(50229/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 14,[14, 372, 13],⟨areaIndex (1,2,3),true,(354971/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 9, 366],⟨areaIndex (1,2,4),true,(78343/200000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 7, 361],⟨areaIndex (1,3,4),true,(87993/250000)⟩⟩, .regular ⟨.polynomial 15,[15, 7, 362],⟨areaIndex (2,3,4),true,(357709/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[369, 368, 13],⟨areaIndex (2,4,5),true,(72931/200000)⟩⟩, .regular ⟨.polynomial 17,[369, 367, 8],⟨areaIndex (2,5,9),true,(337901/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[363, 361, 8],⟨areaIndex (3,5,9),true,(181663/500000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(354971/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(642291/1000000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(127069/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[361, 380, 388, 40, 17, 15, 363],⟨areaIndex (4,7,8),true,(3389/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[360, 373, 389, 400, 11, 38, 4],⟨areaIndex (3,5,7),true,(210749/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(210749/500000)⟩, ⟨areaIndex (4,7,8),true,(3389/31250)⟩, ⟨areaIndex (2,3,4),false,(127069/200000)⟩,
   ⟨areaIndex (2,4,5),false,(642291/1000000)⟩, ⟨areaIndex (1,2,5),true,(354971/1000000)⟩, ⟨areaIndex (3,5,9),true,(181663/500000)⟩,
   ⟨areaIndex (2,5,9),true,(337901/1000000)⟩, ⟨areaIndex (2,4,5),true,(72931/200000)⟩, ⟨areaIndex (2,3,4),true,(357709/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(87993/250000)⟩, ⟨areaIndex (1,2,4),true,(78343/200000)⟩, ⟨areaIndex (1,2,3),true,(354971/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[361, 374, 390, 401, 396, 24, 367],⟨areaIndex (3,7,8),true,(99759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[362, 375, 391, 402, 23, 30, 15],⟨areaIndex (5,7,8),true,(54369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[362, 371, 24, 398, 401, 381, 8],⟨areaIndex (2,8,9),true,(140607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[360, 28, 387, 29, 411, 40, 16],⟨areaIndex (0,4,7),true,(175163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[361, 29, 388, 30, 52, 40, 400],⟨areaIndex (0,7,8),true,(138913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[332, 5, 381, 30, 9, 390],⟨areaIndex (1,5,7),true,(22743/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[333, 6, 382, 31, 13, 378],⟨areaIndex (4,5,7),true,(178997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[334, 376, 36, 31, 417, 34, 414],⟨areaIndex (0,1,8),true,(155109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[335, 377, 37, 32, 31, 20],⟨areaIndex (0,5,8),true,(191301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[12, 2, 385, 386, 19, 13],⟨areaIndex (1,2,7),true,(21623/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[13, 3, 386, 387, 18, 49],⟨areaIndex (2,3,7),true,(38569/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 4, 387, 388, 338, 383],⟨areaIndex (3,5,7),false,(315439/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(315439/500000)⟩, ⟨areaIndex (2,3,7),true,(38569/250000)⟩, ⟨areaIndex (1,2,7),true,(21623/200000)⟩,
   ⟨areaIndex (0,5,8),true,(191301/1000000)⟩, ⟨areaIndex (0,1,8),true,(155109/1000000)⟩, ⟨areaIndex (4,5,7),true,(178997/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(22743/100000)⟩, ⟨areaIndex (0,7,8),true,(138913/1000000)⟩, ⟨areaIndex (0,4,7),true,(175163/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(140607/1000000)⟩, ⟨areaIndex (5,7,8),true,(54369/250000)⟩, ⟨areaIndex (3,7,8),true,(99759/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 5, 388, 389, 391, 382, 17],⟨areaIndex (3,7,9),true,(159073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[362, 378, 380, 384, 2, 390, 387],⟨areaIndex (2,7,8),true,(101211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 12, 13, 383, 53, 3],⟨areaIndex (2,3,8),true,(134661/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 14],⟨areaIndex (2,3,5),true,(35391/50000)⟩⟩,
   .regular ⟨.polynomial 24,[417, 12, 393],⟨areaIndex (0,2,4),true,(361163/1000000)⟩⟩, .regular ⟨.polynomial 25,[418, 12, 3],⟨areaIndex (0,2,8),true,(83281/250000)⟩⟩,
   .regular ⟨.polynomial 26,[414, 9, 387],⟨areaIndex (0,3,5),true,(377301/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 39, 396],⟨areaIndex (1,2,4),true,(78407/200000)⟩⟩,
   .regular ⟨.polynomial 27,[404, 402, 7],⟨areaIndex (1,3,9),true,(345073/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 403, 36],⟨areaIndex (1,5,9),true,(472331/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 38, 393],⟨areaIndex (2,3,4),true,(178891/500000)⟩⟩, .regular ⟨.polynomial 46,[400, 399, 16],⟨areaIndex (2,4,5),true,(364997/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(364997/1000000)⟩, ⟨areaIndex (2,3,4),true,(178891/500000)⟩, ⟨areaIndex (1,5,9),true,(472331/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(345073/1000000)⟩, ⟨areaIndex (1,2,4),true,(78407/200000)⟩, ⟨areaIndex (0,3,5),true,(377301/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(83281/250000)⟩, ⟨areaIndex (0,2,4),true,(361163/1000000)⟩, ⟨areaIndex (2,3,5),true,(35391/50000)⟩,
   ⟨areaIndex (2,3,8),true,(134661/1000000)⟩, ⟨areaIndex (2,7,8),true,(101211/1000000)⟩, ⟨areaIndex (3,7,9),true,(159073/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 41,[400, 10, 22],⟨areaIndex (2,5,8),true,(411687/1000000)⟩⟩, .regular ⟨.polynomial 30,[396, 24, 26],⟨areaIndex (3,4,7),true,(301207/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 402, 30, 403, 29],⟨areaIndex (1,2,7),true,(54081/500000)⟩⟩, .regular ⟨.polynomial 2,[4, 403, 11, 404, 30],⟨areaIndex (2,3,7),true,(38573/250000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 27, 0, 397, 16],⟨areaIndex (2,3,8),true,(13467/100000)⟩⟩, .regular ⟨.polynomial 4,[436, 13, 10, 33, 384],⟨areaIndex (0,2,5),true,(201831/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 399, 11, 5, 357],⟨areaIndex (0,5,8),true,(191951/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 31, 407, 403, 358],⟨areaIndex (4,5,7),true,(44789/250000)⟩⟩,
   .regular ⟨.polynomial 34,[41, 408, 6, 36, 416, 8, 359],⟨areaIndex (1,4,7),true,(191397/1000000)⟩⟩, .regular ⟨.polynomial 35,[16, 402, 49, 14, 15, 405, 360],⟨areaIndex (0,4,8),true,(62659/500000)⟩⟩,
   .regular ⟨.polynomial 44,[441, 401, 12, 430, 72, 403, 392],⟨areaIndex (1,3,8),true,(96153/1000000)⟩⟩, .regular ⟨.polynomial 9,[420, 400, 13, 406, 14, 401, 383],⟨areaIndex (1,4,8),true,(163123/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(163123/1000000)⟩, ⟨areaIndex (1,3,8),true,(96153/1000000)⟩, ⟨areaIndex (0,4,8),true,(62659/500000)⟩,
   ⟨areaIndex (1,4,7),true,(191397/1000000)⟩, ⟨areaIndex (4,5,7),true,(44789/250000)⟩, ⟨areaIndex (0,5,8),true,(191951/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(201831/1000000)⟩, ⟨areaIndex (2,3,8),true,(13467/100000)⟩, ⟨areaIndex (2,3,7),true,(38573/250000)⟩,
   ⟨areaIndex (1,2,7),true,(54081/500000)⟩, ⟨areaIndex (3,4,7),true,(301207/1000000)⟩, ⟨areaIndex (2,5,8),true,(411687/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 10,[20, 401, 42, 407, 415, 402, 384],⟨areaIndex (2,4,8),true,(130201/1000000)⟩⟩, .regular ⟨.polynomial 36,[21, 427, 18, 411, 7, 24, 399],⟨areaIndex (5,7,9),true,(152261/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[410, 35, 14, 405, 22, 403, 40],⟨areaIndex (5,8,9),true,(177617/1000000)⟩⟩, .regular ⟨.polynomial 37,[435, 5, 410],⟨areaIndex (0,3,4),true,(155659/500000)⟩⟩,
   .regular ⟨.polynomial 38,[436, 9, 409],⟨areaIndex (0,3,5),true,(377951/1000000)⟩⟩, .regular ⟨.polynomial 14,[14, 425, 13],⟨areaIndex (1,2,3),true,(177727/500000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 9, 419],⟨areaIndex (1,2,4),true,(392559/1000000)⟩⟩, .regular ⟨.polynomial 45,[8, 7, 414],⟨areaIndex (1,3,4),true,(88069/250000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 7, 415],⟨areaIndex (2,3,4),true,(357871/1000000)⟩⟩, .regular ⟨.polynomial 16,[422, 421, 13],⟨areaIndex (2,4,5),true,(91289/250000)⟩⟩,
   .regular ⟨.polynomial 17,[422, 420, 8],⟨areaIndex (2,5,9),true,(338261/1000000)⟩⟩, .regular ⟨.polynomial 18,[416, 414, 8],⟨areaIndex (3,5,9),true,(363617/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(363617/1000000)⟩, ⟨areaIndex (2,5,9),true,(338261/1000000)⟩, ⟨areaIndex (2,4,5),true,(91289/250000)⟩,
   ⟨areaIndex (2,3,4),true,(357871/1000000)⟩, ⟨areaIndex (1,3,4),true,(88069/250000)⟩, ⟨areaIndex (1,2,4),true,(392559/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(177727/500000)⟩, ⟨areaIndex (0,3,5),true,(377951/1000000)⟩, ⟨areaIndex (0,3,4),true,(155659/500000)⟩,
   ⟨areaIndex (5,8,9),true,(177617/1000000)⟩, ⟨areaIndex (5,7,9),true,(152261/1000000)⟩, ⟨areaIndex (2,4,8),true,(130201/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(177727/500000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(642129/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(158711/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[414, 433, 441, 93, 17, 15, 416],⟨areaIndex (4,7,8),true,(4341/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[413, 426, 442, 453, 11, 36, 4],⟨areaIndex (3,5,7),true,(6592/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[414, 427, 443, 454, 449, 24, 420],⟨areaIndex (3,7,8),true,(24943/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[415, 428, 444, 455, 23, 29, 15],⟨areaIndex (5,7,8),true,(54497/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[415, 424, 24, 451, 454, 434, 8],⟨areaIndex (2,8,9),true,(140647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[413, 28, 440, 29, 464, 39, 16],⟨areaIndex (0,4,7),true,(10961/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[414, 29, 441, 30, 49, 39, 453],⟨areaIndex (0,7,8),true,(69493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[385, 5, 434, 30, 9, 443],⟨areaIndex (1,5,7),true,(227807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[386, 6, 435, 31, 13, 431],⟨areaIndex (4,5,7),true,(89693/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(89693/500000)⟩, ⟨areaIndex (1,5,7),true,(227807/1000000)⟩, ⟨areaIndex (0,7,8),true,(69493/500000)⟩,
   ⟨areaIndex (0,4,7),true,(10961/62500)⟩, ⟨areaIndex (2,8,9),true,(140647/1000000)⟩, ⟨areaIndex (5,7,8),true,(54497/250000)⟩,
   ⟨areaIndex (3,7,8),true,(24943/250000)⟩, ⟨areaIndex (3,5,7),true,(6592/15625)⟩, ⟨areaIndex (4,7,8),true,(4341/40000)⟩,
   ⟨areaIndex (2,3,4),false,(158711/250000)⟩, ⟨areaIndex (2,4,5),false,(642129/1000000)⟩, ⟨areaIndex (1,2,5),true,(177727/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[387, 429, 35, 31, 30, 19],⟨areaIndex (0,5,8),true,(96123/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[11, 1, 437, 438, 18, 12],⟨areaIndex (1,2,7),true,(21667/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 2, 438, 439, 17, 46],⟨areaIndex (2,3,7),true,(19293/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 3, 439, 440, 390, 435],⟨areaIndex (3,5,7),false,(78851/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 4, 440, 441, 443, 434, 16],⟨areaIndex (3,7,9),true,(39783/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[414, 430, 432, 436, 2, 442, 439],⟨areaIndex (2,7,8),true,(5061/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 11, 12, 435, 50, 3],⟨areaIndex (2,3,8),true,(134707/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 13],⟨areaIndex (2,3,5),true,(353921/500000)⟩⟩,
   .regular ⟨.polynomial 24,[469, 11, 445],⟨areaIndex (0,2,4),true,(11293/31250)⟩⟩, .regular ⟨.polynomial 25,[470, 11, 3],⟨areaIndex (0,2,8),true,(166603/500000)⟩⟩,
   .regular ⟨.polynomial 26,[466, 9, 439],⟨areaIndex (0,3,5),true,(189123/500000)⟩⟩, .regular ⟨.polynomial 40,[9, 38, 448],⟨areaIndex (1,2,4),true,(98183/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(98183/250000)⟩, ⟨areaIndex (0,3,5),true,(189123/500000)⟩, ⟨areaIndex (0,2,8),true,(166603/500000)⟩,
   ⟨areaIndex (0,2,4),true,(11293/31250)⟩, ⟨areaIndex (2,3,5),true,(353921/500000)⟩, ⟨areaIndex (2,3,8),true,(134707/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(5061/50000)⟩, ⟨areaIndex (3,7,9),true,(39783/250000)⟩, ⟨areaIndex (3,5,7),false,(78851/125000)⟩,
   ⟨areaIndex (2,3,7),true,(19293/125000)⟩, ⟨areaIndex (1,2,7),true,(21667/200000)⟩, ⟨areaIndex (0,5,8),true,(96123/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 27,[456, 454, 7],⟨areaIndex (1,3,9),true,(86283/250000)⟩⟩, .regular ⟨.polynomial 28,[14, 455, 35],⟨areaIndex (1,5,9),true,(118267/250000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 37, 445],⟨areaIndex (2,3,4),true,(89477/250000)⟩⟩, .regular ⟨.polynomial 46,[452, 451, 15],⟨areaIndex (2,4,5),true,(182693/500000)⟩⟩,
   .regular ⟨.polynomial 41,[452, 10, 21],⟨areaIndex (2,5,8),true,(25763/62500)⟩⟩, .regular ⟨.polynomial 30,[448, 23, 25],⟨areaIndex (3,4,7),true,(301297/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 454, 29, 455, 28],⟨areaIndex (1,2,7),true,(2709/25000)⟩⟩, .regular ⟨.polynomial 2,[4, 455, 11, 456, 29],⟨areaIndex (2,3,7),true,(154353/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 26, 0, 449, 16],⟨areaIndex (2,3,8),true,(16839/125000)⟩⟩, .regular ⟨.polynomial 4,[488, 13, 10, 32, 436],⟨areaIndex (0,2,5),true,(202357/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 451, 11, 5, 409],⟨areaIndex (0,5,8),true,(192651/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 30, 459, 455, 410],⟨areaIndex (4,5,7),true,(179493/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(179493/1000000)⟩, ⟨areaIndex (0,5,8),true,(192651/1000000)⟩, ⟨areaIndex (0,2,5),true,(202357/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(16839/125000)⟩, ⟨areaIndex (2,3,7),true,(154353/1000000)⟩, ⟨areaIndex (1,2,7),true,(2709/25000)⟩,
   ⟨areaIndex (3,4,7),true,(301297/1000000)⟩, ⟨areaIndex (2,5,8),true,(25763/62500)⟩, ⟨areaIndex (2,4,5),true,(182693/500000)⟩,
   ⟨areaIndex (2,3,4),true,(89477/250000)⟩, ⟨areaIndex (1,5,9),true,(118267/250000)⟩, ⟨areaIndex (1,3,9),true,(86283/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 34,[40, 460, 6, 35, 468, 8, 411],⟨areaIndex (1,4,7),true,(11979/62500)⟩⟩, .regular ⟨.polynomial 35,[16, 454, 48, 14, 15, 457, 412],⟨areaIndex (0,4,8),true,(125517/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[493, 453, 12, 482, 124, 455, 444],⟨areaIndex (1,3,8),true,(19247/200000)⟩⟩, .regular ⟨.polynomial 9,[472, 452, 13, 458, 14, 453, 435],⟨areaIndex (1,4,8),true,(81607/500000)⟩⟩,
   .regular ⟨.polynomial 10,[20, 453, 41, 459, 467, 454, 436],⟨areaIndex (2,4,8),true,(26049/200000)⟩⟩, .regular ⟨.polynomial 36,[21, 479, 18, 463, 7, 24, 451],⟨areaIndex (5,7,9),true,(152473/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[462, 34, 14, 457, 22, 455, 39],⟨areaIndex (5,8,9),true,(177823/1000000)⟩⟩, .regular ⟨.polynomial 38,[487, 8, 460],⟨areaIndex (0,3,5),true,(378651/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 476, 12],⟨areaIndex (1,2,3),true,(355713/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 8, 470],⟨areaIndex (1,2,4),true,(6141/15625)⟩⟩,
   .regular ⟨.polynomial 45,[7, 6, 465],⟨areaIndex (1,3,4),true,(352449/1000000)⟩⟩, .regular ⟨.polynomial 15,[14, 6, 466],⟨areaIndex (2,3,4),true,(357957/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(357957/1000000)⟩, ⟨areaIndex (1,3,4),true,(352449/1000000)⟩, ⟨areaIndex (1,2,4),true,(6141/15625)⟩,
   ⟨areaIndex (1,2,3),true,(355713/1000000)⟩, ⟨areaIndex (0,3,5),true,(378651/1000000)⟩, ⟨areaIndex (5,8,9),true,(177823/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(152473/1000000)⟩, ⟨areaIndex (2,4,8),true,(26049/200000)⟩, ⟨areaIndex (1,4,8),true,(81607/500000)⟩,
   ⟨areaIndex (1,3,8),true,(19247/200000)⟩, ⟨areaIndex (0,4,8),true,(125517/1000000)⟩, ⟨areaIndex (1,4,7),true,(11979/62500)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 16,[473, 472, 12],⟨areaIndex (2,4,5),true,(365493/1000000)⟩⟩, .regular ⟨.polynomial 17,[473, 471, 7],⟨areaIndex (2,5,9),true,(338473/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[467, 465, 7],⟨areaIndex (3,5,9),true,(363823/1000000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(355713/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(642043/1000000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(634507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[465, 484, 492, 144, 16, 14, 467],⟨areaIndex (4,7,8),true,(108569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[464, 477, 493, 504, 11, 35, 4],⟨areaIndex (3,5,7),true,(6596/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[465, 478, 494, 505, 500, 23, 471],⟨areaIndex (3,7,8),true,(99779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[466, 479, 495, 506, 22, 28, 14],⟨areaIndex (5,7,8),true,(109163/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[466, 475, 23, 502, 148, 490, 47],⟨areaIndex (1,7,8),true,(110763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[467, 476, 24, 503, 506, 486, 9],⟨areaIndex (2,8,9),true,(14067/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(14067/100000)⟩, ⟨areaIndex (1,7,8),true,(110763/1000000)⟩, ⟨areaIndex (5,7,8),true,(109163/500000)⟩,
   ⟨areaIndex (3,7,8),true,(99779/1000000)⟩, ⟨areaIndex (3,5,7),true,(6596/15625)⟩, ⟨areaIndex (4,7,8),true,(108569/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(634507/1000000)⟩, ⟨areaIndex (2,4,5),false,(642043/1000000)⟩, ⟨areaIndex (1,2,5),true,(355713/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(363823/1000000)⟩, ⟨areaIndex (2,5,9),true,(338473/1000000)⟩, ⟨areaIndex (2,4,5),true,(365493/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[435, 4, 484, 28, 11, 480],⟨areaIndex (4,5,7),true,(89823/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[436, 478, 32, 28, 27, 17],⟨areaIndex (0,5,8),true,(38567/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[9, 1, 486, 487, 16, 10],⟨areaIndex (1,2,7),true,(54227/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 2, 487, 488, 15, 43],⟨areaIndex (2,3,7),true,(154381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 3, 488, 489, 439, 484],⟨areaIndex (3,5,7),false,(630771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 4, 489, 490, 492, 483, 14],⟨areaIndex (3,7,9),true,(15917/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[463, 479, 481, 485, 2, 491, 488],⟨areaIndex (2,7,8),true,(4049/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 9, 10, 484, 47, 3],⟨areaIndex (2,3,8),true,(33683/250000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 11],⟨areaIndex (2,3,5),true,(353927/500000)⟩⟩, .regular ⟨.polynomial 26,[513, 7, 486],⟨areaIndex (0,3,5),true,(75767/200000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 33, 495],⟨areaIndex (1,2,4),true,(196559/500000)⟩⟩, .regular ⟨.polynomial 27,[503, 501, 5],⟨areaIndex (1,3,9),true,(34517/100000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(34517/100000)⟩, ⟨areaIndex (1,2,4),true,(196559/500000)⟩, ⟨areaIndex (0,3,5),true,(75767/200000)⟩,
   ⟨areaIndex (2,3,5),true,(353927/500000)⟩, ⟨areaIndex (2,3,8),true,(33683/250000)⟩, ⟨areaIndex (2,7,8),true,(4049/40000)⟩,
   ⟨areaIndex (3,7,9),true,(15917/100000)⟩, ⟨areaIndex (3,5,7),false,(630771/1000000)⟩, ⟨areaIndex (2,3,7),true,(154381/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(54227/500000)⟩, ⟨areaIndex (0,5,8),true,(38567/200000)⟩, ⟨areaIndex (4,5,7),true,(89823/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 29,[4, 31, 491],⟨areaIndex (2,3,4),true,(357977/1000000)⟩⟩, .regular ⟨.polynomial 46,[498, 497, 12],⟨areaIndex (2,4,5),true,(182823/500000)⟩⟩,
   .regular ⟨.polynomial 41,[498, 7, 16],⟨areaIndex (2,5,8),true,(412551/1000000)⟩⟩, .regular ⟨.polynomial 30,[494, 18, 20],⟨areaIndex (3,4,7),true,(75337/250000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 500, 24, 501, 23],⟨areaIndex (1,2,7),true,(27117/250000)⟩⟩, .regular ⟨.polynomial 2,[4, 501, 8, 502, 24],⟨areaIndex (2,3,7),true,(30877/200000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 21, 0, 495, 13],⟨areaIndex (2,3,8),true,(67367/500000)⟩⟩, .regular ⟨.polynomial 4,[534, 10, 9, 27, 482],⟨areaIndex (0,2,5),true,(202669/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 497, 10, 5, 455],⟨areaIndex (0,5,8),true,(96547/500000)⟩⟩, .regular ⟨.polynomial 47,[7, 25, 505, 501, 456],⟨areaIndex (4,5,7),true,(89859/500000)⟩⟩,
   .regular ⟨.polynomial 34,[35, 506, 6, 30, 514, 8, 457],⟨areaIndex (1,4,7),true,(38363/200000)⟩⟩, .regular ⟨.polynomial 10,[14, 496, 33, 502, 510, 497, 479],⟨areaIndex (2,4,8),true,(13027/100000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(13027/100000)⟩, ⟨areaIndex (1,4,7),true,(38363/200000)⟩, ⟨areaIndex (4,5,7),true,(89859/500000)⟩,
   ⟨areaIndex (0,5,8),true,(96547/500000)⟩, ⟨areaIndex (0,2,5),true,(202669/1000000)⟩, ⟨areaIndex (2,3,8),true,(67367/500000)⟩,
   ⟨areaIndex (2,3,7),true,(30877/200000)⟩, ⟨areaIndex (1,2,7),true,(27117/250000)⟩, ⟨areaIndex (3,4,7),true,(75337/250000)⟩,
   ⟨areaIndex (2,5,8),true,(412551/1000000)⟩, ⟨areaIndex (2,4,5),true,(182823/500000)⟩, ⟨areaIndex (2,3,4),true,(357977/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 12,[504, 24, 10, 499, 15, 497, 30],⟨areaIndex (5,8,9),true,(177961/1000000)⟩⟩, .regular ⟨.polynomial 38,[529, 4, 502],⟨areaIndex (0,3,5),true,(189547/500000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 518, 8],⟨areaIndex (1,2,3),true,(355853/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 4, 512],⟨areaIndex (1,2,4),true,(393283/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 29, 21],⟨areaIndex (1,2,8),true,(40057/125000)⟩⟩, .regular ⟨.polynomial 15,[10, 5, 508],⟨areaIndex (2,3,4),true,(89501/250000)⟩⟩,
   .regular ⟨.polynomial 16,[515, 514, 8],⟨areaIndex (2,4,5),true,(182859/500000)⟩⟩, .regular ⟨.polynomial 18,[508, 506, 6],⟨areaIndex (3,5,9),true,(363961/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5],⟨areaIndex (1,2,5),true,(355853/1000000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (2,4,5),false,(160499/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[503, 516, 532, 543, 8, 25, 2],⟨areaIndex (3,5,7),true,(422311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[470, 0, 519, 17, 4, 515],⟨areaIndex (4,5,7),true,(89909/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(89909/500000)⟩, ⟨areaIndex (3,5,7),true,(422311/1000000)⟩, ⟨areaIndex (2,4,5),false,(160499/250000)⟩,
   ⟨areaIndex (1,2,5),true,(355853/1000000)⟩, ⟨areaIndex (3,5,9),true,(363961/1000000)⟩, ⟨areaIndex (2,4,5),true,(182859/500000)⟩,
   ⟨areaIndex (2,3,4),true,(89501/250000)⟩, ⟨areaIndex (1,2,8),true,(40057/125000)⟩, ⟨areaIndex (1,2,4),true,(393283/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(355853/1000000)⟩, ⟨areaIndex (0,3,5),true,(189547/500000)⟩, ⟨areaIndex (5,8,9),true,(177961/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[471, 513, 21, 17, 3, 529],⟨areaIndex (1,5,8),true,(78401/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[3, 1, 521, 522, 9, 4],⟨areaIndex (1,2,7),true,(2713/25000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(2713/25000)⟩, ⟨areaIndex (1,5,8),true,(78401/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(38121/125000)⟩, ⟨areaIndex (0,3,5),true,(189547/500000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(355853/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(393283/1000000)⟩, ⟨areaIndex (1,2,7),true,(2713/25000)⟩, ⟨areaIndex (1,2,8),true,(40057/125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(34517/100000)⟩,
   ⟨areaIndex (1,5,8),true,(78401/250000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state41.contains) = true := by decide +kernel
  intro e he
  exact hb42 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmmStage1
