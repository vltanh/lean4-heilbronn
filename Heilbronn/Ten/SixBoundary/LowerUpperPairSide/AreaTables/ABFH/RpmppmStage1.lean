module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/rpmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((16983/100000),(149741/500000)), ((333561/1000000),(281931/500000)), ((347/500),(873399/1000000)), ((9054/15625),(904417/1000000)), ((347/500),(873399/1000000)), ((217587/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((68303/250000),(257591/500000)), ((46843/125000),(661717/1000000)), ((44489/125000),(628587/1000000)), ((345641/500000),(872981/1000000)), ((53393/62500),(1)), ((16983/100000),(280713/500000))]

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
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (0,3,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(134816996241/500000000000)⟩, ⟨areaIndex (2,5,9),false,(173907411/250000000)⟩, ⟨areaIndex (2,5,8),false,(549389097843/1000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(873399/1000000)⟩, ⟨areaIndex (2,3,5),false,(466832699/500000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (1,4,5),false,(873399/1000000)⟩, ⟨areaIndex (1,3,5),false,(968117238937/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(72506964783/100000000000)⟩,
   ⟨areaIndex (0,3,5),false,(83017/100000)⟩, ⟨areaIndex (0,3,4),false,(136472389/250000000)⟩, ⟨areaIndex (0,2,9),false,(66032953457/125000000000)⟩,
   ⟨areaIndex (0,2,5),false,(72506964783/100000000000)⟩, ⟨areaIndex (0,2,4),false,(873399/1000000)⟩, ⟨areaIndex (0,2,3),false,(165566324813/200000000000)⟩,
   ⟨areaIndex (0,1,9),false,(27948891733/62500000000)⟩, ⟨areaIndex (0,1,8),false,(31976549067/62500000000)⟩, ⟨areaIndex (0,1,5),false,(23405065827/50000000000)⟩,
   ⟨areaIndex (0,1,4),false,(328281379917/500000000000)⟩, ⟨areaIndex (0,1,3),false,(64058185897/100000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(126601/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(88290631887/125000000000)⟩,
   ⟨areaIndex (1,3,4),true,(156187475071/1000000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(65069/500000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(99045251/250000000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(35651487917/250000000000)⟩,
   ⟨areaIndex (0,2,8),true,(23656152349/62500000000)⟩, ⟨areaIndex (0,2,5),true,(99045251/250000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(113527611/250000000)⟩, ⟨areaIndex (0,1,7),true,(53463272083/500000000000)⟩, ⟨areaIndex (0,1,5),true,(95209316913/500000000000)⟩,
   ⟨areaIndex (0,1,3),true,(153232629093/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (134816996241/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (173907411/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (549389097843/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (873399/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (466832699/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (153/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (873399/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (968117238937/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (72506964783/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (83017/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (136472389/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (66032953457/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (72506964783/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (873399/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (165566324813/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (27948891733/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (31976549067/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (23405065827/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (328281379917/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (64058185897/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (126601/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (88290631887/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (156187475071/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (65069/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (99045251/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (35651487917/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (23656152349/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (99045251/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (113527611/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (53463272083/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true true
      [((-1),[1, 5]), ((1),[0, 1])] (95209316913/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (153232629093/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,8) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,2,3,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨7,0,1,5,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 3 2 5 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 4 1 5 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 7 0 3 5 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 8 0 3 4 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 5 0 1 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 5 1 4 7 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 3 5 0 2 4 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 8 0 1 2 4

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 8 1 3 4 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,1,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,2,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,4,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,5,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (4,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,4) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,4,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,5,8) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,5,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (3,5,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (4,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 4 1 3 5 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 4 1 3 7 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 4 2 3 5 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 0 7 2 3 5 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 1 4 2 3 5 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,1,4,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (3,5,7,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def terms56 : SignedPoly := [((-1),[(0,5,7),(0,1,5)]), ((1023/1000),[(0,5,7)]), ((-1023/1000),[(1,5,7)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms57 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .fan (1,3,5) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,3,5) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 0 7 2 3 4 5

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 2 5 0 4 7 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (0,1,5,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,2,3,8)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (2,3,5,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   clause56_holds S hs,
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 45],⟨areaIndex (5,7,8),false,(2879/12500)⟩⟩, .regular ⟨.polynomial 1,[59, 46, 39],⟨areaIndex (0,1,8),true,(146463/500000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 51, 27],⟨areaIndex (0,5,8),false,(45817/100000)⟩⟩, .regular ⟨.polynomial 3,[60, 50, 59, 53, 13],⟨areaIndex (0,2,7),true,(48899/250000)⟩⟩,
   .regular ⟨.polynomial 4,[65, 44, 63, 48, 22],⟨areaIndex (1,2,5),true,(27209/200000)⟩⟩, .regular ⟨.polynomial 5,[66, 38, 61, 48, 16],⟨areaIndex (1,2,4),true,(2771/20000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 36, 41, 40, 10],⟨areaIndex (2,4,9),true,(53479/500000)⟩⟩, .regular ⟨.polynomial 7,[67, 32, 56, 48, 16],⟨areaIndex (1,3,8),true,(27171/100000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 35, 60, 43, 13],⟨areaIndex (0,3,9),true,(27851/125000)⟩⟩, .regular ⟨.polynomial 9,[58, 33, 0, 34, 18],⟨areaIndex (3,8,9),true,(4749/40000)⟩⟩,
   .regular ⟨.polynomial 10,[65, 36, 61, 42, 14],⟨areaIndex (0,5,7),true,(37503/200000)⟩⟩, .regular ⟨.polynomial 11,[66, 36, 62, 42, 15],⟨areaIndex (0,5,8),true,(49369/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(49369/200000)⟩, ⟨areaIndex (0,5,7),true,(37503/200000)⟩, ⟨areaIndex (3,8,9),true,(4749/40000)⟩,
   ⟨areaIndex (0,3,9),true,(27851/125000)⟩, ⟨areaIndex (1,3,8),true,(27171/100000)⟩, ⟨areaIndex (2,4,9),true,(53479/500000)⟩,
   ⟨areaIndex (1,2,4),true,(2771/20000)⟩, ⟨areaIndex (1,2,5),true,(27209/200000)⟩, ⟨areaIndex (0,2,7),true,(48899/250000)⟩,
   ⟨areaIndex (0,5,8),false,(45817/100000)⟩, ⟨areaIndex (0,1,8),true,(146463/500000)⟩, ⟨areaIndex (5,7,8),false,(2879/12500)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[7, 35, 52, 44, 15],⟨areaIndex (1,5,7),true,(23471/200000)⟩⟩, .regular ⟨.polynomial 13,[47, 38, 44, 42, 17],⟨areaIndex (4,5,8),true,(48459/500000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 52, 59, 1, 13],⟨areaIndex (0,1,7),true,(61551/500000)⟩⟩, .regular ⟨.polynomial 15,[54, 37, 53, 1, 14],⟨areaIndex (1,4,8),true,(15179/100000)⟩⟩,
   .regular ⟨.polynomial 16,[48, 7, 37, 73, 46, 66, 25],⟨areaIndex (2,7,9),true,(107087/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 63, 55, 65, 56, 64, 35],⟨areaIndex (5,7,8),true,(5613/50000)⟩⟩,
   .regular ⟨.polynomial 18,[69, 56, 43, 3, 67, 5, 15],⟨areaIndex (1,3,7),true,(237319/1000000)⟩⟩, .regular ⟨.polynomial 19,[71, 57, 66, 11, 69, 3, 35],⟨areaIndex (3,4,7),true,(7981/62500)⟩⟩,
   .regular ⟨.polynomial 20,[58, 75, 65, 15, 18, 52, 22],⟨areaIndex (0,1,7),true,(873/6250)⟩⟩, .regular ⟨.polynomial 21,[43, 16, 59, 55, 5, 53, 23],⟨areaIndex (1,4,7),true,(166203/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[78, 47, 68, 58, 76, 51, 31],⟨areaIndex (2,4,8),true,(49473/250000)⟩⟩, .regular ⟨.polynomial 23,[84, 45, 17, 68, 79, 61, 41],⟨areaIndex (2,7,8),true,(131101/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(131101/1000000)⟩, ⟨areaIndex (2,4,8),true,(49473/250000)⟩, ⟨areaIndex (1,4,7),true,(166203/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(873/6250)⟩, ⟨areaIndex (3,4,7),true,(7981/62500)⟩, ⟨areaIndex (1,3,7),true,(237319/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(5613/50000)⟩, ⟨areaIndex (2,7,9),true,(107087/1000000)⟩, ⟨areaIndex (1,4,8),true,(15179/100000)⟩,
   ⟨areaIndex (0,1,7),true,(61551/500000)⟩, ⟨areaIndex (4,5,8),true,(48459/500000)⟩, ⟨areaIndex (1,5,7),true,(23471/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[66, 6, 53, 62, 65, 46, 30],⟨areaIndex (3,7,8),true,(105187/1000000)⟩⟩, .regular ⟨.polynomial 25,[4, 70, 63],⟨areaIndex (0,1,8),true,(4071/12500)⟩⟩,
   .regular ⟨.polynomial 26,[22, 71, 2],⟨areaIndex (0,2,8),true,(419697/1000000)⟩⟩, .regular ⟨.polynomial 27,[77, 74, 7],⟨areaIndex (0,3,4),true,(9803/31250)⟩⟩,
   .regular ⟨.polynomial 28,[78, 73, 3],⟨areaIndex (0,3,8),true,(291187/1000000)⟩⟩, .regular ⟨.polynomial 29,[75, 17, 15],⟨areaIndex (0,4,5),true,(436763/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[62, 6, 12],⟨areaIndex (2,5,8),true,(336361/1000000)⟩⟩, .regular ⟨.polynomial 31,[63, 14, 52],⟨areaIndex (2,5,9),true,(293087/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[57, 22, 52],⟨areaIndex (3,5,9),true,(12189/40000)⟩⟩, .regular ⟨.polynomial 33,[19, 55, 15],⟨areaIndex (4,5,7),true,(151089/500000)⟩⟩,
   .regular ⟨.polynomial 34,[4],⟨areaIndex (0,2,5),true,(436763/1000000)⟩⟩, .regular ⟨.polynomial 35,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(436763/1000000)⟩, ⟨areaIndex (4,5,7),true,(151089/500000)⟩,
   ⟨areaIndex (3,5,9),true,(12189/40000)⟩, ⟨areaIndex (2,5,9),true,(293087/1000000)⟩, ⟨areaIndex (2,5,8),true,(336361/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(436763/1000000)⟩, ⟨areaIndex (0,3,8),true,(291187/1000000)⟩, ⟨areaIndex (0,3,4),true,(9803/31250)⟩,
   ⟨areaIndex (0,2,8),true,(419697/1000000)⟩, ⟨areaIndex (0,1,8),true,(4071/12500)⟩, ⟨areaIndex (3,7,8),true,(105187/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[52, 74, 81, 15, 8, 78, 64],⟨areaIndex (3,4,7),true,(72301/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[53, 75, 82, 16, 88, 78, 62],⟨areaIndex (3,5,7),true,(78433/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[47, 63, 26, 9, 57, 55],⟨areaIndex (0,1,8),false,(254161/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[48, 64, 27, 10, 53, 51],⟨areaIndex (0,2,8),false,(13981/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[49, 65, 28, 11, 49],⟨areaIndex (0,5,8),false,(445983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[50, 66, 29, 12, 100, 48],⟨areaIndex (1,5,8),false,(12469/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[51, 67, 30, 13, 99, 78],⟨areaIndex (2,3,8),true,(36787/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[52, 68, 31, 14, 8, 7],⟨areaIndex (2,5,8),false,(43833/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[53, 69, 32, 15, 97, 79, 12],⟨areaIndex (2,8,9),true,(84369/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[3, 27, 83, 32, 62, 4],⟨areaIndex (0,5,7),false,(187807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[4, 28, 84, 33, 40, 80, 23],⟨areaIndex (2,4,7),true,(256083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[5, 29, 85, 34, 90, 15, 2],⟨areaIndex (2,7,9),true,(148129/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(148129/1000000)⟩, ⟨areaIndex (2,4,7),true,(256083/1000000)⟩, ⟨areaIndex (0,5,7),false,(187807/500000)⟩,
   ⟨areaIndex (2,8,9),true,(84369/500000)⟩, ⟨areaIndex (2,5,8),false,(43833/100000)⟩, ⟨areaIndex (2,3,8),true,(36787/125000)⟩,
   ⟨areaIndex (1,5,8),false,(12469/25000)⟩, ⟨areaIndex (0,5,8),false,(445983/1000000)⟩, ⟨areaIndex (0,2,8),false,(13981/20000)⟩,
   ⟨areaIndex (0,1,8),false,(254161/500000)⟩, ⟨areaIndex (3,5,7),true,(78433/250000)⟩, ⟨areaIndex (3,4,7),true,(72301/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[12, 73, 17, 5, 13, 99],⟨areaIndex (0,5,8),true,(302153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[13, 74, 18, 6, 13],⟨areaIndex (2,3,8),false,(477639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[14, 75, 19, 7, 84, 79],⟨areaIndex (4,5,8),true,(6603/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[54, 17, 83, 4, 46, 91],⟨areaIndex (1,5,7),true,(60483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[55, 1, 21, 29, 87, 79, 19],⟨areaIndex (3,8,9),true,(140971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 35, 29, 85, 114, 112, 27],⟨areaIndex (0,1,7),true,(10719/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[10, 36, 30, 86, 19, 27],⟨areaIndex (0,2,7),true,(109839/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 37, 31, 87, 90, 22, 2],⟨areaIndex (3,7,9),true,(166503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[12, 38, 32, 88, 59, 56],⟨areaIndex (4,5,7),false,(484073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[13, 39, 33, 89, 13],⟨areaIndex (5,7,8),false,(214229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[1, 40, 80, 7, 85, 25, 2],⟨areaIndex (3,8,9),true,(74859/500000)⟩⟩, .regular ⟨.polynomial 0,[104, 41],⟨areaIndex (0,3,5),true,(71211/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(71211/100000)⟩, ⟨areaIndex (3,8,9),true,(74859/500000)⟩, ⟨areaIndex (5,7,8),false,(214229/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(484073/1000000)⟩, ⟨areaIndex (3,7,9),true,(166503/1000000)⟩, ⟨areaIndex (0,2,7),true,(109839/500000)⟩,
   ⟨areaIndex (0,1,7),true,(10719/62500)⟩, ⟨areaIndex (3,8,9),true,(140971/1000000)⟩, ⟨areaIndex (1,5,7),true,(60483/500000)⟩,
   ⟨areaIndex (4,5,8),true,(6603/62500)⟩, ⟨areaIndex (2,3,8),false,(477639/1000000)⟩, ⟨areaIndex (0,5,8),true,(302153/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[36, 35],⟨areaIndex (2,3,5),true,(371569/500000)⟩⟩, .regular ⟨.polynomial 37,[37, 83],⟨areaIndex (2,4,5),true,(730951/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 109, 40],⟨areaIndex (0,1,4),true,(430707/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 108, 101],⟨areaIndex (0,1,8),true,(5586/15625)⟩⟩,
   .regular ⟨.polynomial 39,[9, 109, 40],⟨areaIndex (0,2,8),true,(443779/1000000)⟩⟩, .regular ⟨.polynomial 40,[115, 112, 28],⟨areaIndex (0,3,4),true,(165301/500000)⟩⟩,
   .regular ⟨.polynomial 41,[112, 17, 15],⟨areaIndex (0,4,5),true,(500801/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 105, 49],⟨areaIndex (1,5,8),true,(163113/500000)⟩⟩,
   .regular ⟨.polynomial 43,[100, 20, 89],⟨areaIndex (2,5,9),true,(334129/1000000)⟩⟩, .regular ⟨.polynomial 44,[94, 10, 89],⟨areaIndex (3,5,9),true,(167859/500000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 92, 52],⟨areaIndex (4,5,7),true,(77727/250000)⟩⟩, .regular ⟨.polynomial 46,[132, 9, 36, 65, 84],⟨areaIndex (1,2,5),true,(147117/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(147117/1000000)⟩, ⟨areaIndex (4,5,7),true,(77727/250000)⟩, ⟨areaIndex (3,5,9),true,(167859/500000)⟩,
   ⟨areaIndex (2,5,9),true,(334129/1000000)⟩, ⟨areaIndex (1,5,8),true,(163113/500000)⟩, ⟨areaIndex (0,4,5),true,(500801/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(165301/500000)⟩, ⟨areaIndex (0,2,8),true,(443779/1000000)⟩, ⟨areaIndex (0,1,8),true,(5586/15625)⟩,
   ⟨areaIndex (0,1,4),true,(430707/1000000)⟩, ⟨areaIndex (2,4,5),true,(730951/1000000)⟩, ⟨areaIndex (2,3,5),true,(371569/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 5,[133, 65, 128, 115, 83],⟨areaIndex (1,2,4),true,(141007/1000000)⟩⟩, .regular ⟨.polynomial 47,[38, 49, 8, 105, 29],⟨areaIndex (0,2,7),true,(56197/250000)⟩⟩,
   .regular ⟨.polynomial 11,[39, 99, 14, 43, 38],⟨areaIndex (0,5,8),true,(308869/1000000)⟩⟩, .regular ⟨.polynomial 12,[3, 4, 115, 107, 78],⟨areaIndex (1,5,7),true,(126267/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 101, 45, 105, 40],⟨areaIndex (4,5,8),true,(109437/1000000)⟩⟩, .regular ⟨.polynomial 48,[127, 6, 124, 39, 31],⟨areaIndex (3,4,7),true,(154657/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 100, 116, 1, 20],⟨areaIndex (1,4,8),true,(189127/1000000)⟩⟩, .regular ⟨.polynomial 49,[120, 125, 104, 16, 11, 13, 87],⟨areaIndex (1,3,8),true,(58917/200000)⟩⟩,
   .regular ⟨.polynomial 50,[61, 126, 118, 14, 0, 127, 98],⟨areaIndex (3,7,8),true,(122171/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 127, 119, 14, 13, 128, 99],⟨areaIndex (5,7,8),true,(135031/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 128, 107, 138, 51, 16, 90],⟨areaIndex (2,3,8),true,(337699/1000000)⟩⟩, .regular ⟨.polynomial 51,[22, 129, 108, 139, 52, 17, 33],⟨areaIndex (0,4,5),true,(512637/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(512637/1000000)⟩, ⟨areaIndex (2,3,8),true,(337699/1000000)⟩, ⟨areaIndex (5,7,8),true,(135031/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(122171/1000000)⟩, ⟨areaIndex (1,3,8),true,(58917/200000)⟩, ⟨areaIndex (1,4,8),true,(189127/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(154657/1000000)⟩, ⟨areaIndex (4,5,8),true,(109437/1000000)⟩, ⟨areaIndex (1,5,7),true,(126267/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(308869/1000000)⟩, ⟨areaIndex (0,2,7),true,(56197/250000)⟩, ⟨areaIndex (1,2,4),true,(141007/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[23, 129, 109, 10, 53, 134, 34],⟨areaIndex (0,5,7),true,(126977/500000)⟩⟩, .regular ⟨.polynomial 53,[15, 12, 16, 127, 120, 125, 49],⟨areaIndex (1,4,9),true,(18089/100000)⟩⟩,
   .regular ⟨.polynomial 18,[26, 124, 111, 32, 57, 10, 45],⟨areaIndex (1,3,7),true,(266699/1000000)⟩⟩, .regular ⟨.polynomial 20,[125, 52, 132, 15, 23, 119, 43],⟨areaIndex (0,1,7),true,(49933/250000)⟩⟩,
   .regular ⟨.polynomial 21,[110, 16, 126, 26, 9, 120, 44],⟨areaIndex (1,4,7),true,(9057/40000)⟩⟩, .regular ⟨.polynomial 23,[150, 111, 16, 134, 145, 127, 107],⟨areaIndex (2,7,8),true,(131449/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[2, 137, 1],⟨areaIndex (0,1,4),true,(519157/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 136, 129],⟨areaIndex (0,1,8),true,(96433/250000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 137, 2],⟨areaIndex (0,2,8),true,(449237/1000000)⟩⟩, .regular ⟨.polynomial 27,[143, 140, 15],⟨areaIndex (0,3,4),true,(340657/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[144, 139, 13],⟨areaIndex (0,3,8),true,(308171/1000000)⟩⟩, .regular ⟨.polynomial 30,[127, 5, 13],⟨areaIndex (2,5,8),true,(8987/25000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(8987/25000)⟩, ⟨areaIndex (0,3,8),true,(308171/1000000)⟩, ⟨areaIndex (0,3,4),true,(340657/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(449237/1000000)⟩, ⟨areaIndex (0,1,8),true,(96433/250000)⟩, ⟨areaIndex (0,1,4),true,(519157/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(131449/1000000)⟩, ⟨areaIndex (1,4,7),true,(9057/40000)⟩, ⟨areaIndex (0,1,7),true,(49933/250000)⟩,
   ⟨areaIndex (1,3,7),true,(266699/1000000)⟩, ⟨areaIndex (1,4,9),true,(18089/100000)⟩, ⟨areaIndex (0,5,7),true,(126977/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 55,[121, 15, 14],⟨areaIndex (3,5,7),true,(175101/500000)⟩⟩, .support 56 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (1023/1000)⟩ [12, 114] ⟨areaIndex (1,5,7),true,(551/4000)⟩,
   .regular ⟨.polynomial 34,[14],⟨areaIndex (0,2,5),true,(512637/1000000)⟩⟩, .regular ⟨.polynomial 57,[37],⟨areaIndex (2,3,4),false,(269049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[61, 138, 145, 12, 161, 60],⟨areaIndex (0,2,7),false,(213123/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[110, 126, 26, 6, 110],⟨areaIndex (0,5,8),false,(428999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[111, 127, 27, 7, 161, 109],⟨areaIndex (1,5,8),false,(478953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[112, 128, 28, 8, 4, 67],⟨areaIndex (2,5,8),false,(205637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[1, 22, 142, 6, 121, 2],⟨areaIndex (0,5,7),false,(365963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,1,5, false⟩,[2, 23, 143, 7, 2],⟨areaIndex (1,5,7),false,(125461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[70, 131, 10, 23, 163, 115],⟨areaIndex (0,3,8),false,(369457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[71, 132, 11, 24, 8, 47],⟨areaIndex (0,5,8),true,(334801/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(334801/1000000)⟩, ⟨areaIndex (0,3,8),false,(369457/1000000)⟩, ⟨areaIndex (1,5,7),false,(125461/500000)⟩,
   ⟨areaIndex (0,5,7),false,(365963/1000000)⟩, ⟨areaIndex (2,5,8),false,(205637/500000)⟩, ⟨areaIndex (1,5,8),false,(478953/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(428999/1000000)⟩, ⟨areaIndex (0,2,7),false,(213123/500000)⟩, ⟨areaIndex (2,3,4),false,(269049/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(512637/1000000)⟩, ⟨areaIndex (1,5,7),true,(551/4000)⟩, ⟨areaIndex (3,5,7),true,(175101/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[72, 133, 12, 25, 72],⟨areaIndex (2,3,8),false,(11363/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[73, 134, 13, 26, 47, 138],⟨areaIndex (4,5,8),true,(1747/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[6, 28, 20, 142, 11, 17],⟨areaIndex (0,2,7),true,(26543/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[7, 29, 21, 143, 7],⟨areaIndex (5,7,8),false,(7473/40000)⟩⟩,
   .regular ⟨.polynomial 37,[22, 134],⟨areaIndex (2,4,5),true,(731299/1000000)⟩⟩, .regular ⟨.polynomial 39,[2, 158, 23],⟨areaIndex (0,2,8),true,(489879/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[19, 6, 139],⟨areaIndex (0,3,5),true,(183993/250000)⟩⟩, .regular ⟨.polynomial 41,[161, 7, 5],⟨areaIndex (0,4,5),true,(539609/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[29, 18, 19],⟨areaIndex (1,3,5),true,(754651/1000000)⟩⟩, .regular ⟨.polynomial 42,[19, 155, 35],⟨areaIndex (1,5,8),true,(365781/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[35, 22, 143],⟨areaIndex (2,3,5),true,(790179/1000000)⟩⟩, .regular ⟨.polynomial 60,[180, 33, 28, 162, 134],⟨areaIndex (1,2,4),true,(145587/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(145587/1000000)⟩, ⟨areaIndex (2,3,5),true,(790179/1000000)⟩, ⟨areaIndex (1,5,8),true,(365781/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(754651/1000000)⟩, ⟨areaIndex (0,4,5),true,(539609/1000000)⟩, ⟨areaIndex (0,3,5),true,(183993/250000)⟩,
   ⟨areaIndex (0,2,8),true,(489879/1000000)⟩, ⟨areaIndex (2,4,5),true,(731299/1000000)⟩, ⟨areaIndex (5,7,8),false,(7473/40000)⟩,
   ⟨areaIndex (0,2,7),true,(26543/100000)⟩, ⟨areaIndex (4,5,8),true,(1747/15625)⟩, ⟨areaIndex (2,3,8),false,(11363/25000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 46,[181, 7, 21, 0, 133],⟨areaIndex (1,2,5),true,(4083/25000)⟩⟩, .regular ⟨.polynomial 47,[22, 31, 7, 153, 17],⟨areaIndex (0,2,7),true,(13731/50000)⟩⟩,
   .regular ⟨.polynomial 61,[1, 157, 165, 3, 123],⟨areaIndex (1,2,3),true,(5099/40000)⟩⟩, .regular ⟨.polynomial 11,[24, 148, 8, 27, 87],⟨areaIndex (0,5,8),true,(172129/500000)⟩⟩,
   .regular ⟨.polynomial 62,[3, 27, 7, 156, 88],⟨areaIndex (1,5,7),true,(70219/500000)⟩⟩, .regular ⟨.polynomial 63,[175, 43, 170, 28, 20],⟨areaIndex (3,7,8),true,(123309/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[1, 0, 164, 29, 14],⟨areaIndex (1,3,7),true,(13351/50000)⟩⟩, .regular ⟨.polynomial 65,[35, 152, 32, 9, 25],⟨areaIndex (1,3,8),true,(173189/500000)⟩⟩,
   .regular ⟨.polynomial 66,[14, 153, 33, 32, 26],⟨areaIndex (2,3,8),true,(364429/1000000)⟩⟩, .regular ⟨.polynomial 50,[2, 175, 167, 35, 1, 176, 147],⟨areaIndex (3,7,8),true,(67569/500000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 176, 168, 14, 12, 177, 148],⟨areaIndex (5,7,8),true,(74069/500000)⟩⟩, .regular ⟨.polynomial 51,[12, 177, 156, 187, 35, 37, 22],⟨areaIndex (0,4,5),true,(114621/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(114621/200000)⟩, ⟨areaIndex (5,7,8),true,(74069/500000)⟩, ⟨areaIndex (3,7,8),true,(67569/500000)⟩,
   ⟨areaIndex (2,3,8),true,(364429/1000000)⟩, ⟨areaIndex (1,3,8),true,(173189/500000)⟩, ⟨areaIndex (1,3,7),true,(13351/50000)⟩,
   ⟨areaIndex (3,7,8),true,(123309/1000000)⟩, ⟨areaIndex (1,5,7),true,(70219/500000)⟩, ⟨areaIndex (0,5,8),true,(172129/500000)⟩,
   ⟨areaIndex (1,2,3),true,(5099/40000)⟩, ⟨areaIndex (0,2,7),true,(13731/50000)⟩, ⟨areaIndex (1,2,5),true,(4083/25000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 67,[19, 182, 13, 179, 32, 27, 31],⟨areaIndex (3,4,5),true,(100963/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 178, 158, 11, 37, 183, 24],⟨areaIndex (0,5,7),true,(291423/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[172, 35, 179, 13, 42, 166, 30],⟨areaIndex (0,1,7),true,(60019/250000)⟩⟩, .regular ⟨.polynomial 68,[182, 39, 157, 36, 181, 167, 138],⟨areaIndex (0,7,8),true,(51383/500000)⟩⟩,
   .regular ⟨.polynomial 23,[197, 158, 16, 0, 192, 174, 154],⟨areaIndex (2,7,8),true,(134263/1000000)⟩⟩, .regular ⟨.polynomial 69,[2, 3, 31],⟨areaIndex (0,1,5),true,(280577/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[24, 31, 9],⟨areaIndex (0,2,3),true,(484851/1000000)⟩⟩, .regular ⟨.polynomial 28,[189, 3, 9],⟨areaIndex (0,3,8),true,(41363/125000)⟩⟩,
   .regular ⟨.polynomial 71,[11, 44, 165],⟨areaIndex (2,3,5),true,(816909/1000000)⟩⟩, .regular ⟨.polynomial 30,[173, 4, 10],⟨areaIndex (2,5,8),true,(375401/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[167, 12, 11],⟨areaIndex (3,5,7),true,(94069/250000)⟩⟩, .support 56 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (1023/1000)⟩ [9, 160] ⟨areaIndex (1,5,7),true,(79037/500000)⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(79037/500000)⟩, ⟨areaIndex (3,5,7),true,(94069/250000)⟩, ⟨areaIndex (2,5,8),true,(375401/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(816909/1000000)⟩, ⟨areaIndex (0,3,8),true,(41363/125000)⟩, ⟨areaIndex (0,2,3),true,(484851/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(280577/1000000)⟩, ⟨areaIndex (2,7,8),true,(134263/1000000)⟩, ⟨areaIndex (0,7,8),true,(51383/500000)⟩,
   ⟨areaIndex (0,1,7),true,(60019/250000)⟩, ⟨areaIndex (0,5,7),true,(291423/1000000)⟩, ⟨areaIndex (3,4,5),true,(100963/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 34,[12],⟨areaIndex (0,2,5),true,(114621/200000)⟩⟩, .regular ⟨.polynomial 35,[12],⟨areaIndex (2,3,5),false,(899037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[155, 171, 22, 6, 155],⟨areaIndex (0,5,8),false,(203133/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[156, 172, 23, 7, 9, 154],⟨areaIndex (1,5,8),false,(442343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[157, 173, 24, 8, 9, 7],⟨areaIndex (2,3,8),true,(379933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[1, 18, 187, 5, 166, 2],⟨areaIndex (0,5,7),false,(347589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[2, 19, 188, 6, 27, 9, 1],⟨areaIndex (2,3,7),true,(362641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[5, 8, 183, 0, 12, 6],⟨areaIndex (0,2,7),true,(140663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,7, true⟩,[6, 177, 10, 3, 0, 202, 2],⟨areaIndex (0,7,8),false,(308/3125)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(308/3125)⟩, ⟨areaIndex (0,2,7),true,(140663/500000)⟩, ⟨areaIndex (2,3,7),true,(362641/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(347589/1000000)⟩, ⟨areaIndex (2,3,8),true,(379933/1000000)⟩, ⟨areaIndex (1,5,8),false,(442343/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(203133/500000)⟩, ⟨areaIndex (2,3,5),false,(899037/1000000)⟩, ⟨areaIndex (0,2,5),true,(114621/200000)⟩] ++ state11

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
  exact false_of_endpoints (l := 17) (u := 0)
    (index := areaIndex (0,7,8)) (low := (51383/500000))
    (high := (308/3125)) hb13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmppmStage1
