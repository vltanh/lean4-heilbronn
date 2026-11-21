module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rpmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RpmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121299/1000000),(692393/1000000)), ((52917/500000),(589857/1000000)), ((93/250),(87253/100000)), ((41603/100000),(907/1000)), ((52917/500000),(87253/100000)), ((214453/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((158757/500000),(907/1000)), ((121299/1000000),(396223/500000)), ((52917/500000),(695331/1000000)), ((7721/62500),(34201/40000)), ((156737/200000),(1)), ((177419/1000000),(119149/157000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,9),false,(65154706367/78500000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(434706281/500000000)⟩, ⟨areaIndex (1,5,9),false,(76497038633/78500000000)⟩, ⟨areaIndex (1,4,9),false,(447083/500000)⟩,
   ⟨areaIndex (1,3,4),false,(447083/500000)⟩, ⟨areaIndex (0,5,9),false,(878701/1000000)⟩, ⟨areaIndex (0,4,9),false,(10909519949/12500000000)⟩,
   ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,3,4),false,(423754219673/500000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(52917/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,4),true,(93854262381/500000000000)⟩, ⟨areaIndex (0,2,3),true,(57734733/250000000)⟩, ⟨areaIndex (0,1,9),true,(20199922179/200000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(52917/500000)⟩, ⟨areaIndex (0,1,3),true,(76245780327/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (65154706367/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (434706281/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (76497038633/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (447083/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (447083/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (10909519949/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (423754219673/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (818980441199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (52917/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (93854262381/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (57734733/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (20199922179/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (52917/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (76245780327/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,4,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,3,4,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,4,5,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,2,4,7,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 3 1 4 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 3 2 4 5 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 3 2 4 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 3 4 5 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 3 4 7 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 3 5 7 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 4 5 7 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 4 0 3 7 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 4 0 5 8 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 4 5 7 8 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 7 0 1 3 4

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 3 4 0 5 8 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 4 8 0 2 3 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 9 0 2 3 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 7 0 4 8 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 5 9 1 2 4 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 8 0 3 4 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 8 2 3 4 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 8 9 2 3 4 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 8 9 2 3 5 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,3,5,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,4,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (1,7,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,5,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (2,7,8,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def terms45 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (0,5,7) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (0,5,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (2,8,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 4 3 5 7 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,5,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,5,8,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (2,3,5,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,4,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (2,5,7,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def terms62 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms63 : SignedPoly := [((1),[(2,5,7),(0,5,7)]), ((1023/1000),[(2,5,7)]), ((1023/1000),[(0,2,7)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 2) (c := 1) (d := 0) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms64 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation65 : Relation := .fan (2,3,5) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (2,5,9) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 5 9 0 2 3 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,4,7,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   clause62_holds S hs,
   clause63_holds S hs,
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 60, 29],⟨areaIndex (0,4,7),false,(661509/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 58, 29],⟨areaIndex (0,3,8),false,(661509/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 62, 28],⟨areaIndex (0,5,7),false,(692701/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 34, 20],⟨areaIndex (2,4,7),false,(643997/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 40, 20],⟨areaIndex (2,8,9),false,(643997/1000000)⟩⟩, .regular ⟨.polynomial 5,[74, 66, 71, 69, 17],⟨areaIndex (0,2,5),true,(13129/125000)⟩⟩,
   .regular ⟨.polynomial 6,[67, 63, 65, 64, 16],⟨areaIndex (0,5,8),true,(10677/100000)⟩⟩, .regular ⟨.polynomial 7,[76, 42, 70, 57, 18],⟨areaIndex (1,2,4),true,(59077/500000)⟩⟩,
   .regular ⟨.polynomial 8,[77, 41, 2, 58, 19],⟨areaIndex (1,2,5),true,(53537/500000)⟩⟩, .regular ⟨.polynomial 9,[49, 44, 48, 46, 12],⟨areaIndex (2,7,9),true,(1301/12500)⟩⟩,
   .regular ⟨.polynomial 10,[74, 39, 70, 52, 20],⟨areaIndex (2,3,7),true,(12687/125000)⟩⟩, .regular ⟨.polynomial 11,[75, 38, 73, 50, 14],⟨areaIndex (0,3,9),true,(98939/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(98939/1000000)⟩, ⟨areaIndex (2,3,7),true,(12687/125000)⟩, ⟨areaIndex (2,7,9),true,(1301/12500)⟩,
   ⟨areaIndex (1,2,5),true,(53537/500000)⟩, ⟨areaIndex (1,2,4),true,(59077/500000)⟩, ⟨areaIndex (0,5,8),true,(10677/100000)⟩,
   ⟨areaIndex (0,2,5),true,(13129/125000)⟩, ⟨areaIndex (2,8,9),false,(643997/1000000)⟩, ⟨areaIndex (2,4,7),false,(643997/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(692701/1000000)⟩, ⟨areaIndex (0,3,8),false,(661509/1000000)⟩, ⟨areaIndex (0,4,7),false,(661509/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[75, 28, 68, 48, 13],⟨areaIndex (0,4,8),true,(49397/500000)⟩⟩, .regular ⟨.polynomial 13,[79, 46, 68, 4, 17],⟨areaIndex (0,2,5),true,(71243/500000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 28, 69, 29, 11],⟨areaIndex (5,8,9),true,(107509/1000000)⟩⟩, .regular ⟨.polynomial 15,[80, 50, 71, 65, 20],⟨areaIndex (0,2,9),true,(150571/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[72, 1, 69, 35, 23],⟨areaIndex (4,8,9),true,(114439/1000000)⟩⟩, .regular ⟨.polynomial 17,[52, 30, 7, 0, 12],⟨areaIndex (4,7,9),true,(29679/250000)⟩⟩,
   .regular ⟨.polynomial 18,[64, 6, 0, 86, 63, 78, 28],⟨areaIndex (1,7,9),true,(65043/500000)⟩⟩, .regular ⟨.polynomial 19,[57, 78, 39, 83, 55, 80, 29],⟨areaIndex (2,5,8),true,(136337/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[57, 8, 2, 84, 55, 80, 30],⟨areaIndex (2,7,9),true,(70537/500000)⟩⟩, .regular ⟨.polynomial 21,[41, 9, 6, 83, 40, 80, 30],⟨areaIndex (4,8,9),true,(124911/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[40, 10, 35, 84, 0, 82, 20],⟨areaIndex (4,7,9),true,(64519/500000)⟩⟩, .regular ⟨.polynomial 23,[38, 11, 36, 84, 8, 83, 21],⟨areaIndex (5,7,9),true,(126591/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(126591/1000000)⟩, ⟨areaIndex (4,7,9),true,(64519/500000)⟩, ⟨areaIndex (4,8,9),true,(124911/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(70537/500000)⟩, ⟨areaIndex (2,5,8),true,(136337/1000000)⟩, ⟨areaIndex (1,7,9),true,(65043/500000)⟩,
   ⟨areaIndex (4,7,9),true,(29679/250000)⟩, ⟨areaIndex (4,8,9),true,(114439/1000000)⟩, ⟨areaIndex (0,2,9),true,(150571/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(107509/1000000)⟩, ⟨areaIndex (0,2,5),true,(71243/500000)⟩, ⟨areaIndex (0,4,8),true,(49397/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[39, 80, 37, 82, 0, 11, 23],⟨areaIndex (5,8,9),true,(32387/250000)⟩⟩, .regular ⟨.polynomial 25,[85, 60, 48, 88, 13, 62, 28],⟨areaIndex (0,7,9),true,(25213/200000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 89, 79, 64, 81, 62, 27],⟨areaIndex (0,5,8),true,(28527/200000)⟩⟩, .regular ⟨.polynomial 27,[42, 62, 40, 65, 3, 63, 23],⟨areaIndex (5,8,9),true,(26757/200000)⟩⟩,
   .regular ⟨.polynomial 28,[96, 65, 90, 80, 95, 17, 34],⟨areaIndex (0,2,7),true,(5271/40000)⟩⟩, .regular ⟨.polynomial 29,[2, 56, 1, 91, 82, 59, 36],⟨areaIndex (3,4,8),true,(9393/62500)⟩⟩,
   .regular ⟨.polynomial 30,[94, 50, 91, 66, 16, 0, 32],⟨areaIndex (0,4,8),true,(111283/1000000)⟩⟩, .regular ⟨.polynomial 31,[95, 8, 91, 66, 2, 58, 39],⟨areaIndex (2,3,7),true,(122137/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 8, 85, 53, 88, 47, 29],⟨areaIndex (4,8,9),true,(150969/1000000)⟩⟩, .regular ⟨.polynomial 33,[25, 5, 69, 77, 84, 52, 33],⟨areaIndex (1,4,8),true,(48883/500000)⟩⟩,
   .regular ⟨.polynomial 34,[96, 49, 64, 88, 92, 58, 43],⟨areaIndex (4,7,8),true,(93137/1000000)⟩⟩, .regular ⟨.polynomial 35,[77, 48, 62, 67, 74, 0, 36],⟨areaIndex (3,7,8),true,(49309/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(49309/500000)⟩, ⟨areaIndex (4,7,8),true,(93137/1000000)⟩, ⟨areaIndex (1,4,8),true,(48883/500000)⟩,
   ⟨areaIndex (4,8,9),true,(150969/1000000)⟩, ⟨areaIndex (2,3,7),true,(122137/1000000)⟩, ⟨areaIndex (0,4,8),true,(111283/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(9393/62500)⟩, ⟨areaIndex (0,2,7),true,(5271/40000)⟩, ⟨areaIndex (5,8,9),true,(26757/200000)⟩,
   ⟨areaIndex (0,5,8),true,(28527/200000)⟩, ⟨areaIndex (0,7,9),true,(25213/200000)⟩, ⟨areaIndex (5,8,9),true,(32387/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[78, 49, 73, 58, 4, 3, 31],⟨areaIndex (3,4,7),true,(169143/1000000)⟩⟩, .regular ⟨.polynomial 37,[78, 50, 71, 59, 5, 9, 32],⟨areaIndex (3,5,7),true,(41471/250000)⟩⟩,
   .regular ⟨.polynomial 38,[48, 98, 1],⟨areaIndex (0,4,7),false,(292683/500000)⟩⟩, .regular ⟨.polynomial 39,[48, 99, 1],⟨areaIndex (0,5,7),false,(619817/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[100, 94, 4],⟨areaIndex (0,3,8),true,(142309/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 95, 6],⟨areaIndex (0,4,7),true,(14871/50000)⟩⟩,
   .regular ⟨.polynomial 42,[85, 23, 55],⟨areaIndex (1,8,9),true,(158043/500000)⟩⟩, .regular ⟨.polynomial 43,[23, 75, 58],⟨areaIndex (2,5,7),true,(322337/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[76, 23, 57],⟨areaIndex (2,8,9),true,(163537/500000)⟩⟩, .regular ⟨.polynomial 45,[75],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[56, 9, 4, 106, 111, 93, 91],⟨areaIndex (1,7,9),true,(80273/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[57, 10, 5, 107, 111, 89],⟨areaIndex (2,3,7),true,(24449/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(24449/200000)⟩, ⟨areaIndex (1,7,9),true,(80273/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,8,9),true,(163537/500000)⟩, ⟨areaIndex (2,5,7),true,(322337/1000000)⟩, ⟨areaIndex (1,8,9),true,(158043/500000)⟩,
   ⟨areaIndex (0,4,7),true,(14871/50000)⟩, ⟨areaIndex (0,3,8),true,(142309/500000)⟩, ⟨areaIndex (0,5,7),false,(619817/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(292683/500000)⟩, ⟨areaIndex (3,5,7),true,(41471/250000)⟩, ⟨areaIndex (3,4,7),true,(169143/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[58, 11, 6, 108, 32, 87, 83],⟨areaIndex (2,7,9),true,(170439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[10, 14, 103, 18, 37, 76, 72],⟨areaIndex (3,8,9),true,(11743/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[10, 65, 104, 23, 112, 80, 13],⟨areaIndex (3,4,8),true,(100349/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[11, 66, 105, 24, 112, 13],⟨areaIndex (3,5,8),true,(4447/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[12, 67, 106, 25, 108, 71, 29],⟨areaIndex (4,8,9),true,(191469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[58, 0, 10, 19, 58],⟨areaIndex (1,8,9),false,(604931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[0, 67, 7, 97, 103, 3, 81],⟨areaIndex (3,4,7),true,(106989/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[1, 68, 8, 98, 103, 3, 80],⟨areaIndex (3,5,7),true,(2481/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[2, 69, 9, 99, 101, 3],⟨areaIndex (4,7,9),true,(39377/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[11, 1, 13, 9, 11],⟨areaIndex (2,5,7),false,(23451/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,3, true⟩,[59, 5, 13, 94, 122, 68, 46],⟨areaIndex (0,3,8),false,(492677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[60, 6, 14, 95, 45, 117, 114],⟨areaIndex (0,5,8),true,(171757/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(171757/1000000)⟩, ⟨areaIndex (0,3,8),false,(492677/1000000)⟩, ⟨areaIndex (2,5,7),false,(23451/40000)⟩,
   ⟨areaIndex (4,7,9),true,(39377/250000)⟩, ⟨areaIndex (3,5,7),true,(2481/12500)⟩, ⟨areaIndex (3,4,7),true,(106989/500000)⟩,
   ⟨areaIndex (1,8,9),false,(604931/1000000)⟩, ⟨areaIndex (4,8,9),true,(191469/1000000)⟩, ⟨areaIndex (3,5,8),true,(4447/31250)⟩,
   ⟨areaIndex (3,4,8),true,(100349/500000)⟩, ⟨areaIndex (3,8,9),true,(11743/125000)⟩, ⟨areaIndex (2,7,9),true,(170439/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[61, 7, 15, 96, 61],⟨areaIndex (2,8,9),false,(68191/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 76, 93, 41, 103, 91, 6],⟨areaIndex (3,4,8),true,(54117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 77, 94, 42, 103, 6],⟨areaIndex (3,5,8),true,(39061/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[5, 78, 95, 43, 98, 82, 6],⟨areaIndex (4,8,9),true,(203337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[3, 77, 15, 96, 106, 2, 91],⟨areaIndex (3,4,7),true,(234031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[4, 78, 16, 97, 106, 2, 90],⟨areaIndex (3,5,7),true,(43043/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[5, 79, 17, 98, 101, 2],⟨areaIndex (4,7,9),true,(181839/1000000)⟩⟩, .regular ⟨.polynomial 46,[31, 32],⟨areaIndex (0,3,4),true,(139721/200000)⟩⟩,
   .regular ⟨.polynomial 47,[32, 83],⟨areaIndex (0,3,5),true,(174617/250000)⟩⟩, .regular ⟨.polynomial 48,[33, 34],⟨areaIndex (2,3,4),true,(139721/200000)⟩⟩,
   .regular ⟨.polynomial 49,[34, 85],⟨areaIndex (2,3,5),true,(174617/250000)⟩⟩, .regular ⟨.polynomial 0,[81, 131, 6],⟨areaIndex (0,4,7),false,(260239/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(260239/500000)⟩, ⟨areaIndex (2,3,5),true,(174617/250000)⟩, ⟨areaIndex (2,3,4),true,(139721/200000)⟩,
   ⟨areaIndex (0,3,5),true,(174617/250000)⟩, ⟨areaIndex (0,3,4),true,(139721/200000)⟩, ⟨areaIndex (4,7,9),true,(181839/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(43043/200000)⟩, ⟨areaIndex (3,4,7),true,(234031/1000000)⟩, ⟨areaIndex (4,8,9),true,(203337/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(39061/250000)⟩, ⟨areaIndex (3,4,8),true,(54117/250000)⟩, ⟨areaIndex (2,8,9),false,(68191/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[12, 126, 87],⟨areaIndex (0,5,7),true,(357757/1000000)⟩⟩, .regular ⟨.polynomial 51,[80, 0, 47],⟨areaIndex (5,7,9),false,(394879/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[75, 25, 7],⟨areaIndex (2,4,7),false,(477719/1000000)⟩⟩, .regular ⟨.polynomial 4,[76, 111, 11],⟨areaIndex (2,8,9),false,(26683/50000)⟩⟩,
   .regular ⟨.polynomial 52,[108, 27, 89],⟨areaIndex (2,8,9),true,(356439/1000000)⟩⟩, .regular ⟨.polynomial 52,[1, 28, 90],⟨areaIndex (2,7,8),false,(270221/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[147, 111, 64, 128, 89],⟨areaIndex (1,2,5),true,(112093/1000000)⟩⟩, .regular ⟨.polynomial 10,[143, 14, 139, 9, 89],⟨areaIndex (2,3,7),true,(140431/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[144, 107, 12, 119, 83],⟨areaIndex (0,3,9),true,(12429/125000)⟩⟩, .regular ⟨.polynomial 13,[147, 114, 136, 2, 85],⟨areaIndex (0,2,5),true,(146061/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 95, 56, 97, 8],⟨areaIndex (0,7,8),true,(113947/1000000)⟩⟩, .regular ⟨.polynomial 54,[39, 96, 34, 98, 9],⟨areaIndex (2,7,8),true,(14507/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(14507/125000)⟩, ⟨areaIndex (0,7,8),true,(113947/1000000)⟩, ⟨areaIndex (0,2,5),true,(146061/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(12429/125000)⟩, ⟨areaIndex (2,3,7),true,(140431/1000000)⟩, ⟨areaIndex (1,2,5),true,(112093/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(270221/1000000)⟩, ⟨areaIndex (2,8,9),true,(356439/1000000)⟩, ⟨areaIndex (2,8,9),false,(26683/50000)⟩,
   ⟨areaIndex (2,4,7),false,(477719/1000000)⟩, ⟨areaIndex (5,7,9),false,(394879/1000000)⟩, ⟨areaIndex (0,5,7),true,(357757/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[64, 97, 7, 99, 6],⟨areaIndex (5,8,9),true,(33919/200000)⟩⟩, .regular ⟨.polynomial 19,[123, 44, 105, 149, 121, 16, 95],⟨areaIndex (2,5,8),true,(137529/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[51, 5, 99, 18, 22, 146, 27],⟨areaIndex (4,7,9),true,(189051/1000000)⟩⟩, .regular ⟨.polynomial 23,[102, 6, 100, 18, 2, 147, 28],⟨areaIndex (5,7,9),true,(45657/250000)⟩⟩,
   .regular ⟨.polynomial 56,[22, 124, 103, 18, 52, 126, 13],⟨areaIndex (3,5,8),true,(39949/200000)⟩⟩, .regular ⟨.polynomial 27,[104, 124, 102, 127, 1, 125, 14],⟨areaIndex (5,8,9),true,(9563/50000)⟩⟩,
   .regular ⟨.polynomial 30,[154, 110, 21, 126, 8, 28, 44],⟨areaIndex (0,4,8),true,(32539/250000)⟩⟩, .regular ⟨.polynomial 34,[23, 106, 121, 8, 149, 55, 100],⟨areaIndex (4,7,8),true,(24109/250000)⟩⟩,
   .regular ⟨.polynomial 35,[22, 105, 119, 8, 131, 0, 93],⟨areaIndex (3,7,8),true,(102087/1000000)⟩⟩, .regular ⟨.polynomial 37,[22, 106, 49, 43, 13, 3, 17],⟨areaIndex (3,5,7),true,(228793/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[103, 154, 0],⟨areaIndex (0,5,7),false,(139227/250000)⟩⟩, .regular ⟨.polynomial 41,[4, 12, 3],⟨areaIndex (0,4,7),true,(340539/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(340539/1000000)⟩, ⟨areaIndex (0,5,7),false,(139227/250000)⟩, ⟨areaIndex (3,5,7),true,(228793/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(102087/1000000)⟩, ⟨areaIndex (4,7,8),true,(24109/250000)⟩, ⟨areaIndex (0,4,8),true,(32539/250000)⟩,
   ⟨areaIndex (5,8,9),true,(9563/50000)⟩, ⟨areaIndex (3,5,8),true,(39949/200000)⟩, ⟨areaIndex (5,7,9),true,(45657/250000)⟩,
   ⟨areaIndex (4,7,9),true,(189051/1000000)⟩, ⟨areaIndex (2,5,8),true,(137529/1000000)⟩, ⟨areaIndex (5,8,9),true,(33919/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 57,[36, 13, 111],⟨areaIndex (0,5,7),true,(23669/62500)⟩⟩, .regular ⟨.polynomial 58,[37, 104, 7],⟨areaIndex (0,8,9),false,(128921/250000)⟩⟩,
   .regular ⟨.polynomial 59,[52, 18, 4],⟨areaIndex (2,5,7),false,(33611/62500)⟩⟩, .regular ⟨.polynomial 60,[135, 15, 7],⟨areaIndex (2,4,7),true,(76373/250000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 16, 115],⟨areaIndex (2,5,7),true,(69317/200000)⟩⟩, .regular ⟨.polynomial 61,[0, 52, 13],⟨areaIndex (2,5,9),true,(174913/250000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 53, 115],⟨areaIndex (2,8,9),true,(75899/200000)⟩⟩, .support 62 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [6, 4] ⟨areaIndex (0,2,5),true,(22453/125000)⟩,
   .support 63 ⟨areaIndex (2,5,7), areaIndex (0,5,7), areaIndex (0,2,7), (1023/1000)⟩ [3, 9] ⟨areaIndex (0,2,7),true,(39477/250000)⟩, .support 64 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [2, 7] ⟨areaIndex (0,2,9),true,(37639/200000)⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[116, 41, 10, 166, 0, 145, 141],⟨areaIndex (2,7,9),true,(46309/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[116, 13, 10, 167, 3, 61],⟨areaIndex (2,5,7),false,(264037/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(264037/500000)⟩, ⟨areaIndex (2,7,9),true,(46309/250000)⟩, ⟨areaIndex (0,2,9),true,(37639/200000)⟩,
   ⟨areaIndex (0,2,7),true,(39477/250000)⟩, ⟨areaIndex (0,2,5),true,(22453/125000)⟩, ⟨areaIndex (2,8,9),true,(75899/200000)⟩,
   ⟨areaIndex (2,5,9),true,(174913/250000)⟩, ⟨areaIndex (2,5,7),true,(69317/200000)⟩, ⟨areaIndex (2,4,7),true,(76373/250000)⟩,
   ⟨areaIndex (2,5,7),false,(33611/62500)⟩, ⟨areaIndex (0,8,9),false,(128921/250000)⟩, ⟨areaIndex (0,5,7),true,(23669/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,3,5, true⟩,[117, 14, 11, 168, 117],⟨areaIndex (3,5,7),false,(406997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[37, 17, 26, 18, 28, 136, 132],⟨areaIndex (3,8,9),true,(94191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[15, 125, 27, 50, 42, 140, 45],⟨areaIndex (3,4,8),true,(237627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[16, 126, 28, 51, 167, 130, 24],⟨areaIndex (4,8,9),true,(111493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[113, 25, 5, 12, 112, 131],⟨areaIndex (5,7,9),false,(21959/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,3, true⟩,[114, 1, 10, 149, 177, 123, 32],⟨areaIndex (0,3,8),false,(451671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[115, 2, 11, 150, 10, 172, 169],⟨areaIndex (0,5,8),true,(183613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[116, 3, 12, 151, 118, 154],⟨areaIndex (2,3,8),false,(66/125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[117, 4, 13, 152, 117],⟨areaIndex (2,8,9),false,(514011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,9, false⟩,[118, 5, 14, 153, 118],⟨areaIndex (4,8,9),false,(178751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,5,9, false⟩,[119, 6, 15, 154, 118, 137],⟨areaIndex (5,8,9),false,(13983/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[11, 134, 35, 33, 154, 138, 32],⟨areaIndex (4,8,9),true,(111929/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(111929/500000)⟩, ⟨areaIndex (5,8,9),false,(13983/40000)⟩, ⟨areaIndex (4,8,9),false,(178751/500000)⟩,
   ⟨areaIndex (2,8,9),false,(514011/1000000)⟩, ⟨areaIndex (2,3,8),false,(66/125)⟩, ⟨areaIndex (0,5,8),true,(183613/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(451671/1000000)⟩, ⟨areaIndex (5,7,9),false,(21959/62500)⟩, ⟨areaIndex (4,8,9),true,(111493/500000)⟩,
   ⟨areaIndex (3,4,8),true,(237627/1000000)⟩, ⟨areaIndex (3,8,9),true,(94191/1000000)⟩, ⟨areaIndex (3,5,7),false,(406997/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,2,3, true⟩,[3, 133, 13, 36, 4, 159],⟨areaIndex (2,3,7),false,(292257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[4, 134, 14, 37, 50, 32, 146],⟨areaIndex (3,5,7),true,(48203/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[5, 135, 15, 38, 20, 32],⟨areaIndex (5,7,9),true,(195513/1000000)⟩⟩, .regular ⟨.polynomial 46,[30, 31],⟨areaIndex (0,3,4),true,(705373/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[184, 27, 2],⟨areaIndex (0,3,5),true,(712719/1000000)⟩⟩, .regular ⟨.polynomial 50,[10, 42, 140],⟨areaIndex (0,5,7),true,(2441/6250)⟩⟩,
   .regular ⟨.polynomial 65,[46, 25, 4],⟨areaIndex (2,3,5),true,(728031/1000000)⟩⟩, .regular ⟨.polynomial 4,[128, 163, 7],⟨areaIndex (2,8,9),false,(513139/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[27, 21, 5],⟨areaIndex (2,5,9),true,(363667/500000)⟩⟩, .regular ⟨.polynomial 52,[45, 22, 142],⟨areaIndex (2,8,9),true,(98573/250000)⟩⟩,
   .regular ⟨.polynomial 52,[2, 23, 143],⟨areaIndex (2,7,8),false,(234903/1000000)⟩⟩, .regular ⟨.polynomial 67,[195, 154, 191, 170, 10],⟨areaIndex (0,3,9),true,(103081/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(103081/1000000)⟩, ⟨areaIndex (2,7,8),false,(234903/1000000)⟩, ⟨areaIndex (2,8,9),true,(98573/250000)⟩,
   ⟨areaIndex (2,5,9),true,(363667/500000)⟩, ⟨areaIndex (2,8,9),false,(513139/1000000)⟩, ⟨areaIndex (2,3,5),true,(728031/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(2441/6250)⟩, ⟨areaIndex (0,3,5),true,(712719/1000000)⟩, ⟨areaIndex (0,3,4),true,(705373/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(195513/1000000)⟩, ⟨areaIndex (3,5,7),true,(48203/200000)⟩, ⟨areaIndex (2,3,7),false,(292257/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 68,[192, 9, 6, 155, 23],⟨areaIndex (0,7,9),true,(133919/1000000)⟩⟩, .regular ⟨.polynomial 53,[7, 146, 0, 148, 20],⟨areaIndex (0,7,8),true,(34707/250000)⟩⟩,
   .regular ⟨.polynomial 69,[170, 44, 4, 154, 16],⟨areaIndex (2,5,8),true,(38081/250000)⟩⟩, .regular ⟨.polynomial 55,[0, 148, 5, 150, 16],⟨areaIndex (2,7,8),true,(7271/50000)⟩⟩,
   .regular ⟨.polynomial 55,[1, 149, 6, 151, 5],⟨areaIndex (5,8,9),true,(216409/1000000)⟩⟩, .regular ⟨.polynomial 22,[45, 5, 150, 13, 17, 197, 23],⟨areaIndex (4,7,9),true,(213339/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[153, 6, 151, 13, 1, 198, 24],⟨areaIndex (5,7,9),true,(212533/1000000)⟩⟩, .regular ⟨.polynomial 30,[203, 159, 14, 175, 35, 28, 93],⟨areaIndex (0,4,8),true,(71909/500000)⟩⟩,
   .regular ⟨.polynomial 70,[204, 1, 200, 11, 35, 165, 147],⟨areaIndex (2,3,7),true,(149549/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 156, 171, 7, 199, 48, 150],⟨areaIndex (4,7,8),true,(100153/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 155, 41, 32, 1, 5, 14],⟨areaIndex (3,5,7),true,(51727/200000)⟩⟩, .regular ⟨.polynomial 39,[152, 203, 0],⟨areaIndex (0,5,7),false,(263533/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(263533/500000)⟩, ⟨areaIndex (3,5,7),true,(51727/200000)⟩, ⟨areaIndex (4,7,8),true,(100153/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(149549/1000000)⟩, ⟨areaIndex (0,4,8),true,(71909/500000)⟩, ⟨areaIndex (5,7,9),true,(212533/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(213339/1000000)⟩, ⟨areaIndex (5,8,9),true,(216409/1000000)⟩, ⟨areaIndex (2,7,8),true,(7271/50000)⟩,
   ⟨areaIndex (2,5,8),true,(38081/250000)⟩, ⟨areaIndex (0,7,8),true,(34707/250000)⟩, ⟨areaIndex (0,7,9),true,(133919/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 41,[4, 10, 2],⟨areaIndex (0,4,7),true,(382799/1000000)⟩⟩, .regular ⟨.polynomial 71,[0, 12, 7],⟨areaIndex (0,4,9),true,(730057/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[31, 12, 161],⟨areaIndex (0,5,7),true,(415441/1000000)⟩⟩, .regular ⟨.polynomial 58,[32, 154, 10],⟨areaIndex (0,8,9),false,(478679/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 12, 163],⟨areaIndex (2,5,7),true,(48843/125000)⟩⟩, .regular ⟨.polynomial 61,[0, 42, 10],⟨areaIndex (2,5,9),true,(788513/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 43, 163],⟨areaIndex (2,8,9),true,(52957/125000)⟩⟩, .support 64 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 3] ⟨areaIndex (0,2,9),true,(11271/50000)⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[161, 9, 5, 212, 0, 191, 2],⟨areaIndex (2,7,9),true,(205587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[9, 168, 19, 38, 7, 172, 15],⟨areaIndex (4,8,9),true,(24733/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[155, 0, 3, 190, 155],⟨areaIndex (2,8,9),false,(489667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,5,9, false⟩,[156, 1, 4, 191, 155, 174],⟨areaIndex (5,8,9),false,(296193/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(296193/1000000)⟩, ⟨areaIndex (2,8,9),false,(489667/1000000)⟩, ⟨areaIndex (4,8,9),true,(24733/100000)⟩,
   ⟨areaIndex (2,7,9),true,(205587/1000000)⟩, ⟨areaIndex (0,2,9),true,(11271/50000)⟩, ⟨areaIndex (2,8,9),true,(52957/125000)⟩,
   ⟨areaIndex (2,5,9),true,(788513/1000000)⟩, ⟨areaIndex (2,5,7),true,(48843/125000)⟩, ⟨areaIndex (0,8,9),false,(478679/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(415441/1000000)⟩, ⟨areaIndex (0,4,9),true,(730057/1000000)⟩, ⟨areaIndex (0,4,7),true,(382799/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,5,8, true⟩,[1, 169, 3, 20, 21, 0],⟨areaIndex (5,7,8),false,(21663/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(21663/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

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
  exact false_of_endpoints (l := 172) (u := 0)
    (index := areaIndex (5,7,8)) (low := (93/1000))
    (high := (21663/250000)) hb14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RpmmmmStage0
