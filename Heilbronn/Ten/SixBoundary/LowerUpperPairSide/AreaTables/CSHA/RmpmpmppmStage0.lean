module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121299/1000000),(171341/250000)), ((52917/500000),(589857/1000000)), ((93/250),(87253/100000)), ((41603/100000),(907/1000)), ((52917/500000),(87253/100000)), ((300323/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((158757/500000),(907/1000)), ((121299/1000000),(394829/500000)), ((52917/500000),(695331/1000000)), ((245491/1000000),(85431/100000)), ((156737/200000),(1)), ((177419/1000000),(119149/157000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,5,9),false,(76497038633/78500000000)⟩,
   ⟨areaIndex (1,4,9),false,(447083/500000)⟩, ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩, ⟨areaIndex (1,3,4),false,(447083/500000)⟩,
   ⟨areaIndex (0,4,9),false,(10909519949/12500000000)⟩, ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(87253/100000)⟩, ⟨areaIndex (0,1,9),false,(28603284870041/39250000000000)⟩, ⟨areaIndex (0,1,3),false,(204024386513/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(52917/500000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495078719/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (87253/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (28603284870041/39250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (204024386513/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (52917/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,3,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 1 2 5 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 7 1 3 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 9 2 3 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 0 4 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 0 5 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 3 5 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 4 5 7 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 7 2 3 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 9 0 2 5 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 5 1 3 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 9 1 3 5 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 7 1 3 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 7 1 4 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,5,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,5,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,5,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,1,3) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,1,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,2,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,3,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,4,9) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (0,5,7) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (0,5,9) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (1,2,4) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,3,8) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,8,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 0 8 1 2 3 5

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 8 2 3 5 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 1 4 0 2 8 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 2 4 1 3 7 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 2 7 0 1 5 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 3 7 1 2 5 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (1,3,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (2,3,4,7)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,3,7,8)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (1,4,9) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (1,8,9) 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 1 3 4 7 8 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 2 8 0 1 5 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def terms69 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation70 : Relation := .fan (0,3,5) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 4 8 0 1 3 5

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (0,4,7,8)

def clause72 : Clause := [(relation72.index facts false).getD []]

def terms73 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation74 : Relation := .affine (1,4,7,8)

def clause74 : Clause := [(relation74.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   clause69_holds S hs,
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   clause73_holds S hs,
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 47, 23],⟨areaIndex (1,4,7),false,(354083/500000)⟩⟩, .regular ⟨.polynomial 1,[6, 47, 43],⟨areaIndex (3,4,8),false,(261083/500000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 39, 15],⟨areaIndex (1,5,7),false,(157697/200000)⟩⟩, .regular ⟨.polynomial 3,[51, 45, 49, 47, 8],⟨areaIndex (1,5,8),true,(105203/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[71, 30, 68, 54, 12],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 5,[39, 31, 37, 33, 6],⟨areaIndex (2,7,9),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[72, 32, 61, 1, 8],⟨areaIndex (0,2,5),true,(48213/500000)⟩⟩, .regular ⟨.polynomial 7,[38, 28, 33, 31, 8],⟨areaIndex (4,5,9),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 37, 50, 41, 6],⟨areaIndex (1,2,8),true,(49691/500000)⟩⟩, .regular ⟨.polynomial 9,[64, 3, 62, 35, 17],⟨areaIndex (5,7,9),true,(130681/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 75, 0, 77, 4, 76, 10],⟨areaIndex (0,1,7),true,(27109/250000)⟩⟩, .regular ⟨.polynomial 11,[60, 64, 33, 0, 56, 71, 14],⟨areaIndex (0,3,7),true,(112477/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(112477/1000000)⟩, ⟨areaIndex (0,1,7),true,(27109/250000)⟩, ⟨areaIndex (5,7,9),true,(130681/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(49691/500000)⟩, ⟨areaIndex (4,5,9),true,(93731/1000000)⟩, ⟨areaIndex (0,2,5),true,(48213/500000)⟩,
   ⟨areaIndex (2,7,9),true,(93731/1000000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (1,5,8),true,(105203/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(157697/200000)⟩, ⟨areaIndex (3,4,8),false,(261083/500000)⟩, ⟨areaIndex (1,4,7),false,(354083/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 65, 40, 74, 46, 67, 20],⟨areaIndex (3,5,7),true,(6711/40000)⟩⟩, .regular ⟨.polynomial 13,[73, 58, 66, 62, 71, 60, 24],⟨areaIndex (4,7,9),true,(71337/500000)⟩⟩,
   .regular ⟨.polynomial 14,[71, 59, 67, 62, 69, 61, 25],⟨areaIndex (5,7,9),true,(71337/500000)⟩⟩, .regular ⟨.polynomial 15,[2, 57, 29, 64, 35, 59, 14],⟨areaIndex (3,5,8),true,(127071/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[30, 57, 28, 60, 1, 58, 15],⟨areaIndex (5,8,9),true,(61887/500000)⟩⟩, .regular ⟨.polynomial 17,[38, 68, 43, 64, 49, 57, 18],⟨areaIndex (1,7,9),true,(10269/100000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 0, 46, 83, 75, 68, 20],⟨areaIndex (0,2,7),true,(58333/500000)⟩⟩, .regular ⟨.polynomial 19,[66, 45, 38, 14, 64, 47, 20],⟨areaIndex (1,7,9),true,(103891/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 70, 60, 52, 67, 46, 24],⟨areaIndex (2,7,9),true,(53573/500000)⟩⟩, .regular ⟨.polynomial 21,[70, 35, 63, 8, 67, 38, 18],⟨areaIndex (3,4,8),true,(134551/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[64, 7, 58, 39, 63, 36, 19],⟨areaIndex (4,8,9),true,(131591/1000000)⟩⟩, .regular ⟨.polynomial 23,[12, 11, 70],⟨areaIndex (0,1,3),true,(313913/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(313913/1000000)⟩, ⟨areaIndex (4,8,9),true,(131591/1000000)⟩, ⟨areaIndex (3,4,8),true,(134551/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(53573/500000)⟩, ⟨areaIndex (1,7,9),true,(103891/1000000)⟩, ⟨areaIndex (0,2,7),true,(58333/500000)⟩,
   ⟨areaIndex (1,7,9),true,(10269/100000)⟩, ⟨areaIndex (5,8,9),true,(61887/500000)⟩, ⟨areaIndex (3,5,8),true,(127071/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(71337/500000)⟩, ⟨areaIndex (4,7,9),true,(71337/500000)⟩, ⟨areaIndex (3,5,7),true,(6711/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[5, 77, 3],⟨areaIndex (0,2,9),true,(79203/250000)⟩⟩, .regular ⟨.polynomial 25,[88, 84, 3],⟨areaIndex (0,3,4),true,(320551/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[89, 82, 10],⟨areaIndex (0,3,5),true,(313071/1000000)⟩⟩, .regular ⟨.polynomial 27,[83, 79, 10],⟨areaIndex (0,5,9),true,(154887/500000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 70, 57],⟨areaIndex (1,2,4),true,(142691/500000)⟩⟩, .regular ⟨.polynomial 29,[25, 67, 43],⟨areaIndex (1,5,7),true,(291203/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[68, 10, 42],⟨areaIndex (1,8,9),true,(289891/1000000)⟩⟩, .regular ⟨.polynomial 31,[31, 10, 16],⟨areaIndex (2,5,7),false,(132099/200000)⟩⟩,
   .support 32 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [89, 0] ⟨areaIndex (0,2,5),true,(19773/200000)⟩, .regular ⟨.polynomial 33,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 33,[69],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 34,[66],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(19773/200000)⟩, ⟨areaIndex (2,5,7),false,(132099/200000)⟩, ⟨areaIndex (1,8,9),true,(289891/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(291203/1000000)⟩, ⟨areaIndex (1,2,4),true,(142691/500000)⟩, ⟨areaIndex (0,5,9),true,(154887/500000)⟩,
   ⟨areaIndex (0,3,5),true,(313071/1000000)⟩, ⟨areaIndex (0,3,4),true,(320551/1000000)⟩, ⟨areaIndex (0,2,9),true,(79203/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[47, 83, 24, 25, 11, 86, 68],⟨areaIndex (2,7,9),true,(14813/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[47, 17, 90, 26, 11, 86, 59],⟨areaIndex (3,4,7),true,(202137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,0,4, false⟩,[46, 1, 91, 19, 47, 44],⟨areaIndex (0,4,7),false,(723703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[47, 2, 92, 20, 12, 74, 60],⟨areaIndex (3,5,7),true,(42223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[48, 3, 93, 21, 103, 73, 58],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[49, 4, 94, 22, 13, 67],⟨areaIndex (5,7,9),true,(29179/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[49, 26, 98, 105, 95, 61, 0],⟨areaIndex (7,8,9),true,(49299/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 58, 97, 102, 110, 14, 94],⟨areaIndex (1,2,8),true,(58861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[49, 6, 87, 91, 49],⟨areaIndex (1,4,7),false,(599029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[49, 5, 15, 92, 49],⟨areaIndex (1,5,7),false,(686043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[50, 6, 16, 93, 96, 78, 72],⟨areaIndex (2,7,9),true,(18681/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 62, 85, 89, 113, 108, 104],⟨areaIndex (0,5,8),true,(30469/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(30469/250000)⟩, ⟨areaIndex (2,7,9),true,(18681/125000)⟩, ⟨areaIndex (1,5,7),false,(686043/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(599029/1000000)⟩, ⟨areaIndex (1,2,8),true,(58861/500000)⟩, ⟨areaIndex (7,8,9),true,(49299/500000)⟩,
   ⟨areaIndex (5,7,9),true,(29179/200000)⟩, ⟨areaIndex (3,7,8),true,(4717/40000)⟩, ⟨areaIndex (3,5,7),true,(42223/200000)⟩,
   ⟨areaIndex (0,4,7),false,(723703/1000000)⟩, ⟨areaIndex (3,4,7),true,(202137/1000000)⟩, ⟨areaIndex (2,7,9),true,(14813/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,5, true⟩,[51, 25, 17, 90, 92, 87],⟨areaIndex (1,5,8),true,(26623/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 63, 87, 0, 98, 73, 11],⟨areaIndex (3,4,8),true,(47853/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[4, 64, 88, 1, 91, 42, 36],⟨areaIndex (4,8,9),true,(1827/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[17, 11, 79, 85, 118, 27, 117],⟨areaIndex (0,1,7),true,(80477/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[18, 12, 80, 86, 18],⟨areaIndex (2,5,7),false,(120577/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[19, 13, 81, 87, 17, 18],⟨areaIndex (3,4,7),false,(456663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[20, 38, 81, 87, 121, 30, 120],⟨areaIndex (0,1,8),true,(115651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 69, 80, 82, 81, 13],⟨areaIndex (5,8,9),true,(3239/25000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 71],⟨areaIndex (1,3,4),true,(28711/40000)⟩⟩, .regular ⟨.polynomial 36,[16, 71],⟨areaIndex (1,3,5),true,(28711/40000)⟩⟩,
   .regular ⟨.polynomial 37,[73, 15],⟨areaIndex (1,4,9),true,(43653/62500)⟩⟩, .regular ⟨.polynomial 38,[18, 73],⟨areaIndex (2,3,5),true,(28711/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(28711/40000)⟩, ⟨areaIndex (1,4,9),true,(43653/62500)⟩, ⟨areaIndex (1,3,5),true,(28711/40000)⟩,
   ⟨areaIndex (1,3,4),true,(28711/40000)⟩, ⟨areaIndex (5,8,9),true,(3239/25000)⟩, ⟨areaIndex (0,1,8),true,(115651/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(456663/1000000)⟩, ⟨areaIndex (2,5,7),false,(120577/200000)⟩, ⟨areaIndex (0,1,7),true,(80477/500000)⟩,
   ⟨areaIndex (4,8,9),true,(1827/10000)⟩, ⟨areaIndex (3,4,8),true,(47853/250000)⟩, ⟨areaIndex (1,5,8),true,(26623/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[74, 17],⟨areaIndex (2,5,9),true,(43653/62500)⟩⟩, .regular ⟨.polynomial 40,[9, 49, 108],⟨areaIndex (0,1,3),true,(366431/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 115, 42],⟨areaIndex (0,1,9),true,(71569/200000)⟩⟩, .regular ⟨.polynomial 42,[44, 116, 16],⟨areaIndex (0,2,9),true,(179557/500000)⟩⟩,
   .regular ⟨.polynomial 43,[127, 123, 14],⟨areaIndex (0,3,4),true,(94353/250000)⟩⟩, .regular ⟨.polynomial 44,[124, 117, 14],⟨areaIndex (0,4,9),true,(3687/10000)⟩⟩,
   .regular ⟨.polynomial 45,[18, 120, 80],⟨areaIndex (0,5,7),true,(76969/250000)⟩⟩, .regular ⟨.polynomial 46,[19, 119, 11],⟨areaIndex (0,5,9),true,(86109/250000)⟩⟩,
   .regular ⟨.polynomial 47,[24, 110, 97],⟨areaIndex (1,2,4),true,(151861/500000)⟩⟩, .regular ⟨.polynomial 48,[116, 107, 28],⟨areaIndex (1,3,8),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 49,[95, 23, 27],⟨areaIndex (2,8,9),true,(170523/500000)⟩⟩, .regular ⟨.polynomial 50,[9, 115, 137, 14, 75],⟨areaIndex (0,1,4),true,(53291/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(53291/500000)⟩, ⟨areaIndex (2,8,9),true,(170523/500000)⟩, ⟨areaIndex (1,3,8),true,(12157/40000)⟩,
   ⟨areaIndex (1,2,4),true,(151861/500000)⟩, ⟨areaIndex (0,5,9),true,(86109/250000)⟩, ⟨areaIndex (0,5,7),true,(76969/250000)⟩,
   ⟨areaIndex (0,4,9),true,(3687/10000)⟩, ⟨areaIndex (0,3,4),true,(94353/250000)⟩, ⟨areaIndex (0,2,9),true,(179557/500000)⟩,
   ⟨areaIndex (0,1,9),true,(71569/200000)⟩, ⟨areaIndex (0,1,3),true,(366431/1000000)⟩, ⟨areaIndex (2,5,9),true,(43653/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 51,[3, 117, 122, 15, 75],⟨areaIndex (1,2,3),true,(106243/1000000)⟩⟩, .regular ⟨.polynomial 3,[15, 115, 3, 117, 78],⟨areaIndex (1,5,8),true,(55313/500000)⟩⟩,
   .regular ⟨.polynomial 4,[141, 13, 41, 124, 82],⟨areaIndex (1,2,5),true,(26711/250000)⟩⟩, .regular ⟨.polynomial 52,[10, 94, 63, 97, 21],⟨areaIndex (0,3,9),true,(49883/500000)⟩⟩,
   .regular ⟨.polynomial 53,[3, 98, 19, 108, 40],⟨areaIndex (1,3,9),true,(6643/62500)⟩⟩, .regular ⟨.polynomial 54,[17, 99, 109, 101, 41],⟨areaIndex (3,5,9),true,(104579/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[109, 0, 17, 102, 44],⟨areaIndex (4,5,9),true,(20757/200000)⟩⟩, .regular ⟨.polynomial 9,[11, 32, 132, 18, 87],⟨areaIndex (5,7,9),true,(167767/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[23, 133, 102, 28, 3, 140, 83],⟨areaIndex (0,3,7),true,(62279/500000)⟩⟩, .regular ⟨.polynomial 55,[8, 33, 21, 26, 6, 144, 85],⟨areaIndex (0,2,8),true,(106949/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 0, 21, 145, 114, 34, 48],⟨areaIndex (0,8,9),true,(24111/250000)⟩⟩, .regular ⟨.polynomial 13,[143, 6, 136, 26, 17, 130, 94],⟨areaIndex (4,7,9),true,(40037/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(40037/250000)⟩, ⟨areaIndex (0,8,9),true,(24111/250000)⟩, ⟨areaIndex (0,2,8),true,(106949/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(62279/500000)⟩, ⟨areaIndex (5,7,9),true,(167767/1000000)⟩, ⟨areaIndex (4,5,9),true,(20757/200000)⟩,
   ⟨areaIndex (3,5,9),true,(104579/1000000)⟩, ⟨areaIndex (1,3,9),true,(6643/62500)⟩, ⟨areaIndex (0,3,9),true,(49883/500000)⟩,
   ⟨areaIndex (1,2,5),true,(26711/250000)⟩, ⟨areaIndex (1,5,8),true,(55313/500000)⟩, ⟨areaIndex (1,2,3),true,(106243/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 57,[13, 12, 1, 15, 20, 126, 87],⟨areaIndex (0,2,8),true,(110761/1000000)⟩⟩, .regular ⟨.polynomial 15,[45, 127, 99, 28, 44, 129, 40],⟨areaIndex (3,5,8),true,(33009/200000)⟩⟩,
   .regular ⟨.polynomial 16,[100, 27, 43, 130, 6, 128, 41],⟨areaIndex (5,8,9),true,(1519/10000)⟩⟩, .regular ⟨.polynomial 58,[134, 116, 46, 18, 17, 117, 51],⟨areaIndex (1,7,8),true,(50437/500000)⟩⟩,
   .regular ⟨.polynomial 19,[135, 27, 107, 13, 11, 116, 54],⟨areaIndex (1,7,9),true,(57633/500000)⟩⟩, .regular ⟨.polynomial 59,[155, 42, 21, 140, 26, 117, 91],⟨areaIndex (0,2,7),true,(74793/500000)⟩⟩,
   .regular ⟨.polynomial 60,[15, 109, 29, 137, 140, 50, 92],⟨areaIndex (2,3,7),true,(97/1000)⟩⟩, .regular ⟨.polynomial 23,[39, 10, 138],⟨areaIndex (0,1,3),true,(23657/62500)⟩⟩,
   .regular ⟨.polynomial 26,[155, 44, 6],⟨areaIndex (0,3,5),true,(379921/1000000)⟩⟩, .regular ⟨.polynomial 27,[45, 10, 6],⟨areaIndex (0,5,9),true,(18511/50000)⟩⟩,
   .regular ⟨.polynomial 61,[141, 6, 53],⟨areaIndex (1,3,8),true,(311799/1000000)⟩⟩, .regular ⟨.polynomial 29,[21, 7, 109],⟨areaIndex (1,5,7),true,(609/2000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(609/2000)⟩, ⟨areaIndex (1,3,8),true,(311799/1000000)⟩, ⟨areaIndex (0,5,9),true,(18511/50000)⟩,
   ⟨areaIndex (0,3,5),true,(379921/1000000)⟩, ⟨areaIndex (0,1,3),true,(23657/62500)⟩, ⟨areaIndex (2,3,7),true,(97/1000)⟩,
   ⟨areaIndex (0,2,7),true,(74793/500000)⟩, ⟨areaIndex (1,7,9),true,(57633/500000)⟩, ⟨areaIndex (1,7,8),true,(50437/500000)⟩,
   ⟨areaIndex (5,8,9),true,(1519/10000)⟩, ⟨areaIndex (3,5,8),true,(33009/200000)⟩, ⟨areaIndex (0,2,8),true,(110761/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 62,[5, 126, 58],⟨areaIndex (2,3,4),true,(392137/1000000)⟩⟩, .regular ⟨.polynomial 63,[6, 122, 56],⟨areaIndex (2,3,8),true,(12317/40000)⟩⟩,
   .regular ⟨.polynomial 31,[98, 51, 18],⟨areaIndex (2,5,7),false,(5931/10000)⟩⟩, .support 32 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [32, 0] ⟨areaIndex (0,2,5),true,(6469/50000)⟩,
   .regular ⟨.polynomial 34,[3],⟨areaIndex (2,4,5),false,(607863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[111, 12, 154, 49, 36, 44, 123],⟨areaIndex (3,4,7),true,(217717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[111, 131, 161, 17, 26, 134, 124],⟨areaIndex (3,8,9),true,(93721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,0,4, false⟩,[111, 56, 156, 13, 112, 109],⟨areaIndex (0,4,7),false,(171197/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[112, 57, 157, 14, 11, 44, 26],⟨areaIndex (3,5,7),true,(246043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[113, 58, 158, 15, 168, 7, 2],⟨areaIndex (3,7,8),true,(30489/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[114, 59, 159, 16, 12, 45],⟨areaIndex (5,7,9),true,(4333/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[114, 21, 59, 170, 160, 126, 0],⟨areaIndex (7,8,9),true,(203/2000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(203/2000)⟩, ⟨areaIndex (5,7,9),true,(4333/25000)⟩, ⟨areaIndex (3,7,8),true,(30489/250000)⟩,
   ⟨areaIndex (3,5,7),true,(246043/1000000)⟩, ⟨areaIndex (0,4,7),false,(171197/250000)⟩, ⟨areaIndex (3,8,9),true,(93721/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(217717/1000000)⟩, ⟨areaIndex (2,4,5),false,(607863/1000000)⟩, ⟨areaIndex (0,2,5),true,(6469/50000)⟩,
   ⟨areaIndex (2,5,7),false,(5931/10000)⟩, ⟨areaIndex (2,3,8),true,(12317/40000)⟩, ⟨areaIndex (2,3,4),true,(392137/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 123, 162, 167, 175, 39, 159],⟨areaIndex (1,2,8),true,(121617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[114, 59, 151, 14, 51, 153],⟨areaIndex (1,5,8),true,(55779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[115, 60, 152, 15, 113, 132],⟨areaIndex (4,8,9),false,(95939/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[115, 6, 15, 158, 116, 155],⟨areaIndex (1,4,7),false,(144513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[116, 7, 16, 159, 116],⟨areaIndex (1,5,7),false,(130223/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[117, 8, 17, 160, 163, 145, 52],⟨areaIndex (2,7,9),true,(74933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 129, 26, 156, 180, 175, 47],⟨areaIndex (0,5,8),true,(12757/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 129, 27, 5, 58, 139, 13],⟨areaIndex (3,4,8),true,(101803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[3, 130, 28, 6, 39, 38, 135],⟨areaIndex (3,8,9),true,(96691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[4, 131, 29, 7, 58, 38, 33],⟨areaIndex (4,8,9),true,(99189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[84, 13, 146, 27, 185, 26, 184],⟨areaIndex (0,1,7),true,(7233/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[85, 33, 146, 21, 186, 27, 185],⟨areaIndex (0,1,8),true,(4891/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(4891/40000)⟩, ⟨areaIndex (0,1,7),true,(7233/40000)⟩, ⟨areaIndex (4,8,9),true,(99189/500000)⟩,
   ⟨areaIndex (3,8,9),true,(96691/1000000)⟩, ⟨areaIndex (3,4,8),true,(101803/500000)⟩, ⟨areaIndex (0,5,8),true,(12757/100000)⟩,
   ⟨areaIndex (2,7,9),true,(74933/500000)⟩, ⟨areaIndex (1,5,7),false,(130223/200000)⟩, ⟨areaIndex (1,4,7),false,(144513/250000)⟩,
   ⟨areaIndex (4,8,9),false,(95939/200000)⟩, ⟨areaIndex (1,5,8),true,(55779/500000)⟩, ⟨areaIndex (1,2,8),true,(121617/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 35,[14, 135],⟨areaIndex (1,3,4),true,(360903/500000)⟩⟩, .regular ⟨.polynomial 36,[15, 135],⟨areaIndex (1,3,5),true,(360903/500000)⟩⟩,
   .regular ⟨.polynomial 37,[137, 14],⟨areaIndex (1,4,9),true,(14027/20000)⟩⟩, .regular ⟨.polynomial 38,[17, 137],⟨areaIndex (2,3,5),true,(360903/500000)⟩⟩,
   .regular ⟨.polynomial 39,[138, 16],⟨areaIndex (2,5,9),true,(14027/20000)⟩⟩, .regular ⟨.polynomial 41,[6, 178, 36],⟨areaIndex (0,1,9),true,(389091/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[189, 185, 10],⟨areaIndex (0,3,4),true,(194803/500000)⟩⟩, .regular ⟨.polynomial 45,[12, 181, 141],⟨areaIndex (0,5,7),true,(31357/100000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 45, 41],⟨areaIndex (0,5,9),true,(187957/500000)⟩⟩, .regular ⟨.polynomial 47,[20, 171, 158],⟨areaIndex (1,2,4),true,(307617/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[135, 172, 14],⟨areaIndex (1,3,8),false,(14939/25000)⟩⟩, .regular ⟨.polynomial 48,[178, 43, 25],⟨areaIndex (1,3,8),true,(31583/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(31583/100000)⟩, ⟨areaIndex (1,3,8),false,(14939/25000)⟩, ⟨areaIndex (1,2,4),true,(307617/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(187957/500000)⟩, ⟨areaIndex (0,5,7),true,(31357/100000)⟩, ⟨areaIndex (0,3,4),true,(194803/500000)⟩,
   ⟨areaIndex (0,1,9),true,(389091/1000000)⟩, ⟨areaIndex (2,5,9),true,(14027/20000)⟩, ⟨areaIndex (2,3,5),true,(360903/500000)⟩,
   ⟨areaIndex (1,4,9),true,(14027/20000)⟩, ⟨areaIndex (1,3,5),true,(360903/500000)⟩, ⟨areaIndex (1,3,4),true,(360903/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 64,[135, 174, 14],⟨areaIndex (1,8,9),false,(150697/250000)⟩⟩, .regular ⟨.polynomial 65,[45, 44, 25],⟨areaIndex (1,8,9),true,(7941/25000)⟩⟩,
   .regular ⟨.polynomial 49,[159, 20, 26],⟨areaIndex (2,8,9),true,(172183/500000)⟩⟩, .regular ⟨.polynomial 51,[5, 58, 185, 14, 138],⟨areaIndex (1,2,3),true,(111639/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 178, 4, 180, 141],⟨areaIndex (1,5,8),true,(22491/200000)⟩⟩, .regular ⟨.polynomial 4,[204, 12, 37, 187, 145],⟨areaIndex (1,2,5),true,(55661/500000)⟩⟩,
   .regular ⟨.polynomial 53,[2, 160, 17, 170, 102],⟨areaIndex (1,3,9),true,(6719/62500)⟩⟩, .regular ⟨.polynomial 54,[15, 161, 171, 163, 103],⟨areaIndex (3,5,9),true,(105099/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[171, 0, 15, 164, 106],⟨areaIndex (4,5,9),true,(52121/500000)⟩⟩, .regular ⟨.polynomial 66,[183, 6, 7, 170, 30],⟨areaIndex (1,2,8),true,(25669/200000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 28, 195, 17, 150],⟨areaIndex (5,7,9),true,(175161/1000000)⟩⟩, .regular ⟨.polynomial 11,[22, 196, 165, 24, 4, 203, 146],⟨areaIndex (0,3,7),true,(1991/15625)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(1991/15625)⟩, ⟨areaIndex (5,7,9),true,(175161/1000000)⟩, ⟨areaIndex (1,2,8),true,(25669/200000)⟩,
   ⟨areaIndex (4,5,9),true,(52121/500000)⟩, ⟨areaIndex (3,5,9),true,(105099/1000000)⟩, ⟨areaIndex (1,3,9),true,(6719/62500)⟩,
   ⟨areaIndex (1,2,5),true,(55661/500000)⟩, ⟨areaIndex (1,5,8),true,(22491/200000)⟩, ⟨areaIndex (1,2,3),true,(111639/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(172183/500000)⟩, ⟨areaIndex (1,8,9),true,(7941/25000)⟩, ⟨areaIndex (1,8,9),false,(150697/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 55,[8, 29, 20, 24, 6, 207, 148],⟨areaIndex (0,2,8),true,(4559/40000)⟩⟩, .regular ⟨.polynomial 56,[5, 0, 20, 208, 177, 30, 111],⟨areaIndex (0,8,9),true,(491/5000)⟩⟩,
   .regular ⟨.polynomial 67,[161, 7, 38, 25, 28, 193, 15],⟨areaIndex (4,7,9),true,(170209/1000000)⟩⟩, .regular ⟨.polynomial 15,[42, 189, 161, 26, 41, 191, 35],⟨areaIndex (3,5,8),true,(178041/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[162, 25, 40, 192, 5, 190, 36],⟨areaIndex (5,8,9),true,(399/2500)⟩⟩, .regular ⟨.polynomial 58,[196, 178, 43, 19, 17, 179, 113],⟨areaIndex (1,7,8),true,(52383/500000)⟩⟩,
   .regular ⟨.polynomial 19,[197, 25, 169, 12, 11, 178, 116],⟨areaIndex (1,7,9),true,(116397/1000000)⟩⟩, .regular ⟨.polynomial 59,[217, 37, 22, 202, 25, 179, 153],⟨areaIndex (0,2,7),true,(20197/125000)⟩⟩,
   .regular ⟨.polynomial 68,[218, 17, 23, 10, 26, 179, 154],⟨areaIndex (0,2,8),true,(119507/1000000)⟩⟩, .regular ⟨.polynomial 60,[15, 172, 28, 200, 203, 48, 155],⟨areaIndex (2,3,7),true,(50519/500000)⟩⟩,
   .regular ⟨.polynomial 23,[35, 10, 201],⟨areaIndex (0,1,3),true,(401249/1000000)⟩⟩, .regular ⟨.polynomial 26,[218, 40, 7],⟨areaIndex (0,3,5),true,(398611/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(398611/1000000)⟩, ⟨areaIndex (0,1,3),true,(401249/1000000)⟩, ⟨areaIndex (2,3,7),true,(50519/500000)⟩,
   ⟨areaIndex (0,2,8),true,(119507/1000000)⟩, ⟨areaIndex (0,2,7),true,(20197/125000)⟩, ⟨areaIndex (1,7,9),true,(116397/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(52383/500000)⟩, ⟨areaIndex (5,8,9),true,(399/2500)⟩, ⟨areaIndex (3,5,8),true,(178041/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(170209/1000000)⟩, ⟨areaIndex (0,8,9),true,(491/5000)⟩, ⟨areaIndex (0,2,8),true,(4559/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[41, 10, 7],⟨areaIndex (0,5,9),true,(38537/100000)⟩⟩, .regular ⟨.polynomial 28,[15, 199, 186],⟨areaIndex (1,2,4),true,(62869/200000)⟩⟩,
   .regular ⟨.polynomial 61,[205, 8, 52],⟨areaIndex (1,3,8),true,(159861/500000)⟩⟩, .regular ⟨.polynomial 29,[22, 9, 173],⟨areaIndex (1,5,7),true,(310221/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 9, 52],⟨areaIndex (1,8,9),true,(322663/1000000)⟩⟩, .regular ⟨.polynomial 62,[7, 191, 59],⟨areaIndex (2,3,4),true,(82351/200000)⟩⟩,
   .regular ⟨.polynomial 63,[8, 187, 56],⟨areaIndex (2,3,8),true,(157997/500000)⟩⟩, .support 69 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 62] ⟨areaIndex (1,2,5),true,(63781/500000)⟩,
   .regular ⟨.polynomial 34,[2],⟨areaIndex (2,4,5),false,(117649/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[175, 14, 218, 46, 38, 44, 187],⟨areaIndex (3,4,7),true,(11031/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[174, 52, 219, 14, 10, 42, 26],⟨areaIndex (3,5,7),true,(251123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[175, 53, 220, 15, 230, 4, 50],⟨areaIndex (3,7,8),true,(123741/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(123741/1000000)⟩, ⟨areaIndex (3,5,7),true,(251123/1000000)⟩, ⟨areaIndex (3,4,7),true,(11031/50000)⟩,
   ⟨areaIndex (2,4,5),false,(117649/200000)⟩, ⟨areaIndex (1,2,5),true,(63781/500000)⟩, ⟨areaIndex (2,3,8),true,(157997/500000)⟩,
   ⟨areaIndex (2,3,4),true,(82351/200000)⟩, ⟨areaIndex (1,8,9),true,(322663/1000000)⟩, ⟨areaIndex (1,5,7),true,(310221/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(159861/500000)⟩, ⟨areaIndex (1,2,4),true,(62869/200000)⟩, ⟨areaIndex (0,5,9),true,(38537/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[176, 54, 221, 16, 11, 43],⟨areaIndex (5,7,9),true,(177203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[176, 21, 54, 232, 222, 188, 0],⟨areaIndex (7,8,9),true,(101911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[175, 54, 212, 11, 48, 214],⟨areaIndex (1,5,8),true,(22583/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[176, 55, 213, 12, 174, 193],⟨areaIndex (4,8,9),false,(117943/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[176, 5, 12, 219, 177, 216],⟨areaIndex (1,4,7),false,(71683/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[177, 6, 13, 220, 177],⟨areaIndex (1,5,7),false,(129207/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[178, 7, 14, 221, 224, 206, 49],⟨areaIndex (2,7,9),true,(75069/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 190, 25, 217, 241, 236, 47],⟨areaIndex (0,5,8),true,(12877/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[179, 58, 15, 218, 181, 37],⟨areaIndex (1,3,8),false,(591607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 191, 27, 6, 56, 201, 11],⟨areaIndex (3,4,8),true,(8233/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[4, 192, 28, 7, 39, 38, 197],⟨areaIndex (3,8,9),true,(97049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[5, 193, 29, 8, 56, 38, 32],⟨areaIndex (4,8,9),true,(3152/15625)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(3152/15625)⟩, ⟨areaIndex (3,8,9),true,(97049/1000000)⟩, ⟨areaIndex (3,4,8),true,(8233/40000)⟩,
   ⟨areaIndex (1,3,8),false,(591607/1000000)⟩, ⟨areaIndex (0,5,8),true,(12877/100000)⟩, ⟨areaIndex (2,7,9),true,(75069/500000)⟩,
   ⟨areaIndex (1,5,7),false,(129207/200000)⟩, ⟨areaIndex (1,4,7),false,(71683/125000)⟩, ⟨areaIndex (4,8,9),false,(117943/250000)⟩,
   ⟨areaIndex (1,5,8),true,(22583/200000)⟩, ⟨areaIndex (7,8,9),true,(101911/1000000)⟩, ⟨areaIndex (5,7,9),true,(177203/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[47, 10, 29, 30, 59, 2, 202],⟨areaIndex (3,4,7),true,(27637/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[147, 14, 209, 27, 248, 26, 247],⟨areaIndex (0,1,7),true,(187819/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 197],⟨areaIndex (1,3,4),true,(723591/1000000)⟩⟩, .regular ⟨.polynomial 36,[15, 197],⟨areaIndex (1,3,5),true,(723591/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[199, 14],⟨areaIndex (1,4,9),true,(701761/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 199],⟨areaIndex (2,3,5),true,(723591/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[200, 16],⟨areaIndex (2,5,9),true,(701761/1000000)⟩⟩, .regular ⟨.polynomial 40,[5, 43, 234],⟨areaIndex (0,1,3),true,(408243/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 241, 37],⟨areaIndex (0,1,9),true,(12413/31250)⟩⟩, .regular ⟨.polynomial 70,[252, 13, 41],⟨areaIndex (0,3,5),true,(399811/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 244, 204],⟨areaIndex (0,5,7),true,(31477/100000)⟩⟩, .regular ⟨.polynomial 46,[15, 45, 42],⟨areaIndex (0,5,9),true,(38657/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(38657/100000)⟩, ⟨areaIndex (0,5,7),true,(31477/100000)⟩, ⟨areaIndex (0,3,5),true,(399811/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(12413/31250)⟩, ⟨areaIndex (0,1,3),true,(408243/1000000)⟩, ⟨areaIndex (2,5,9),true,(701761/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(723591/1000000)⟩, ⟨areaIndex (1,4,9),true,(701761/1000000)⟩, ⟨areaIndex (1,3,5),true,(723591/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(723591/1000000)⟩, ⟨areaIndex (0,1,7),true,(187819/1000000)⟩, ⟨areaIndex (3,4,7),true,(27637/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 48,[239, 42, 24],⟨areaIndex (1,3,8),true,(321507/1000000)⟩⟩, .regular ⟨.polynomial 64,[196, 235, 13],⟨areaIndex (1,8,9),false,(299719/500000)⟩⟩,
   .regular ⟨.polynomial 65,[44, 43, 24],⟨areaIndex (1,8,9),true,(161537/500000)⟩⟩, .regular ⟨.polynomial 49,[220, 20, 25],⟨areaIndex (2,8,9),true,(345049/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[38, 57, 246, 13, 199],⟨areaIndex (1,2,3),true,(28263/250000)⟩⟩, .regular ⟨.polynomial 3,[13, 239, 4, 241, 202],⟨areaIndex (1,5,8),true,(3541/31250)⟩⟩,
   .regular ⟨.polynomial 53,[1, 220, 15, 230, 162],⟨areaIndex (1,3,9),true,(26979/250000)⟩⟩, .regular ⟨.polynomial 54,[13, 221, 231, 223, 163],⟨areaIndex (3,5,9),true,(10533/100000)⟩⟩,
   .regular ⟨.polynomial 7,[231, 0, 13, 224, 166],⟨areaIndex (4,5,9),true,(20871/200000)⟩⟩, .regular ⟨.polynomial 66,[243, 5, 6, 230, 29],⟨areaIndex (1,2,8),true,(65853/500000)⟩⟩,
   .regular ⟨.polynomial 9,[10, 27, 255, 15, 210],⟨areaIndex (5,7,9),true,(177669/1000000)⟩⟩, .regular ⟨.polynomial 11,[20, 256, 225, 21, 4, 263, 206],⟨areaIndex (0,3,7),true,(25693/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(25693/200000)⟩, ⟨areaIndex (5,7,9),true,(177669/1000000)⟩, ⟨areaIndex (1,2,8),true,(65853/500000)⟩,
   ⟨areaIndex (4,5,9),true,(20871/200000)⟩, ⟨areaIndex (3,5,9),true,(10533/100000)⟩, ⟨areaIndex (1,3,9),true,(26979/250000)⟩,
   ⟨areaIndex (1,5,8),true,(3541/31250)⟩, ⟨areaIndex (1,2,3),true,(28263/250000)⟩, ⟨areaIndex (2,8,9),true,(345049/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(161537/500000)⟩, ⟨areaIndex (1,8,9),false,(299719/500000)⟩, ⟨areaIndex (1,3,8),true,(321507/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 56,[4, 51, 17, 267, 236, 28, 170],⟨areaIndex (0,8,9),true,(99037/1000000)⟩⟩, .regular ⟨.polynomial 67,[220, 6, 35, 22, 25, 252, 28],⟨areaIndex (4,7,9),true,(86661/500000)⟩⟩,
   .regular ⟨.polynomial 15,[39, 248, 220, 23, 38, 250, 33],⟨areaIndex (3,5,8),true,(45227/250000)⟩⟩, .regular ⟨.polynomial 16,[221, 22, 37, 251, 4, 249, 34],⟨areaIndex (5,8,9),true,(161427/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[255, 237, 40, 50, 15, 238, 172],⟨areaIndex (1,7,8),true,(21483/200000)⟩⟩, .regular ⟨.polynomial 19,[256, 22, 228, 45, 10, 237, 175],⟨areaIndex (1,7,9),true,(118231/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[276, 35, 18, 261, 21, 238, 212],⟨areaIndex (0,2,7),true,(32989/200000)⟩⟩, .regular ⟨.polynomial 68,[277, 15, 19, 9, 22, 238, 213],⟨areaIndex (0,2,8),true,(30771/250000)⟩⟩,
   .regular ⟨.polynomial 60,[48, 231, 25, 259, 262, 45, 214],⟨areaIndex (2,3,7),true,(12889/125000)⟩⟩, .regular ⟨.polynomial 71,[25, 229, 23, 255, 279, 35, 217],⟨areaIndex (0,4,8),true,(23807/250000)⟩⟩,
   .regular ⟨.polynomial 23,[32, 10, 261],⟨areaIndex (0,1,3),true,(102321/250000)⟩⟩, .regular ⟨.polynomial 25,[278, 1, 37],⟨areaIndex (0,3,4),true,(394053/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(394053/1000000)⟩, ⟨areaIndex (0,1,3),true,(102321/250000)⟩, ⟨areaIndex (0,4,8),true,(23807/250000)⟩,
   ⟨areaIndex (2,3,7),true,(12889/125000)⟩, ⟨areaIndex (0,2,8),true,(30771/250000)⟩, ⟨areaIndex (0,2,7),true,(32989/200000)⟩,
   ⟨areaIndex (1,7,9),true,(118231/1000000)⟩, ⟨areaIndex (1,7,8),true,(21483/200000)⟩, ⟨areaIndex (5,8,9),true,(161427/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(45227/250000)⟩, ⟨areaIndex (4,7,9),true,(86661/500000)⟩, ⟨areaIndex (0,8,9),true,(99037/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 26,[279, 40, 9],⟨areaIndex (0,3,5),true,(201339/500000)⟩⟩, .regular ⟨.polynomial 72,[3, 271, 232],⟨areaIndex (0,4,7),true,(70307/250000)⟩⟩,
   .regular ⟨.polynomial 27,[42, 13, 10],⟨areaIndex (0,5,9),true,(194617/500000)⟩⟩, .regular ⟨.polynomial 28,[17, 261, 248],⟨areaIndex (1,2,4),true,(158853/500000)⟩⟩,
   .regular ⟨.polynomial 61,[267, 11, 52],⟨areaIndex (1,3,8),true,(81039/250000)⟩⟩, .regular ⟨.polynomial 29,[23, 12, 235],⟨areaIndex (1,5,7),true,(313727/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 12, 52],⟨areaIndex (1,8,9),true,(327557/1000000)⟩⟩, .regular ⟨.polynomial 62,[10, 253, 42],⟨areaIndex (2,3,4),true,(52151/125000)⟩⟩,
   .regular ⟨.polynomial 63,[11, 249, 56],⟨areaIndex (2,3,8),true,(319853/1000000)⟩⟩, .support 69 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 60] ⟨areaIndex (1,2,5),true,(67509/500000)⟩,
   .regular ⟨.polynomial 34,[2],⟨areaIndex (2,4,5),false,(72849/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[237, 17, 280, 45, 11, 44, 249],⟨areaIndex (3,4,7),true,(55579/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(55579/250000)⟩, ⟨areaIndex (2,4,5),false,(72849/125000)⟩, ⟨areaIndex (1,2,5),true,(67509/500000)⟩,
   ⟨areaIndex (2,3,8),true,(319853/1000000)⟩, ⟨areaIndex (2,3,4),true,(52151/125000)⟩, ⟨areaIndex (1,8,9),true,(327557/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(313727/1000000)⟩, ⟨areaIndex (1,3,8),true,(81039/250000)⟩, ⟨areaIndex (1,2,4),true,(158853/500000)⟩,
   ⟨areaIndex (0,5,9),true,(194617/500000)⟩, ⟨areaIndex (0,4,7),true,(70307/250000)⟩, ⟨areaIndex (0,3,5),true,(201339/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[236, 53, 281, 17, 11, 42, 28],⟨areaIndex (3,5,7),true,(252507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[237, 54, 282, 18, 292, 4, 50],⟨areaIndex (3,7,8),true,(124361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[238, 55, 283, 19, 11, 43],⟨areaIndex (5,7,9),true,(35649/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[238, 24, 55, 294, 284, 250, 0],⟨areaIndex (7,8,9),true,(51011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[237, 54, 274, 11, 48, 276],⟨areaIndex (1,5,8),true,(56813/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[238, 55, 275, 12, 236, 255],⟨areaIndex (4,8,9),false,(233669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[238, 5, 12, 281, 239, 278],⟨areaIndex (1,4,7),false,(286107/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[239, 6, 13, 282, 239],⟨areaIndex (1,5,7),false,(644651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[240, 7, 14, 283, 286, 268, 49],⟨areaIndex (2,7,9),true,(150177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 252, 28, 279, 303, 298, 46],⟨areaIndex (0,5,8),true,(129043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[241, 58, 15, 280, 243, 39],⟨areaIndex (1,3,8),false,(294107/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 253, 30, 6, 56, 263, 11],⟨areaIndex (3,4,8),true,(51691/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(51691/250000)⟩, ⟨areaIndex (1,3,8),false,(294107/500000)⟩, ⟨areaIndex (0,5,8),true,(129043/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(150177/1000000)⟩, ⟨areaIndex (1,5,7),false,(644651/1000000)⟩, ⟨areaIndex (1,4,7),false,(286107/500000)⟩,
   ⟨areaIndex (4,8,9),false,(233669/500000)⟩, ⟨areaIndex (1,5,8),true,(56813/500000)⟩, ⟨areaIndex (7,8,9),true,(51011/500000)⟩,
   ⟨areaIndex (5,7,9),true,(35649/200000)⟩, ⟨areaIndex (3,7,8),true,(124361/1000000)⟩, ⟨areaIndex (3,5,7),true,(252507/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[4, 254, 31, 7, 41, 40, 259],⟨areaIndex (3,8,9),true,(48603/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[5, 255, 32, 8, 56, 40, 35],⟨areaIndex (4,8,9),true,(40539/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[48, 10, 32, 33, 59, 2, 264],⟨areaIndex (3,4,7),true,(111381/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[209, 14, 271, 30, 310, 28, 309],⟨areaIndex (0,1,7),true,(190291/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 259],⟨areaIndex (1,3,4),true,(724211/1000000)⟩⟩, .regular ⟨.polynomial 36,[15, 259],⟨areaIndex (1,3,5),true,(724211/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[261, 14],⟨areaIndex (1,4,9),true,(43867/62500)⟩⟩, .regular ⟨.polynomial 38,[17, 261],⟨areaIndex (2,3,5),true,(724211/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[262, 16],⟨areaIndex (2,5,9),true,(43867/62500)⟩⟩, .regular ⟨.polynomial 40,[5, 45, 296],⟨areaIndex (0,1,3),true,(102939/250000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 303, 40],⟨areaIndex (0,1,9),true,(200761/500000)⟩⟩, .regular ⟨.polynomial 70,[314, 13, 44],⟨areaIndex (0,3,5),true,(402951/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(402951/1000000)⟩, ⟨areaIndex (0,1,9),true,(200761/500000)⟩, ⟨areaIndex (0,1,3),true,(102939/250000)⟩,
   ⟨areaIndex (2,5,9),true,(43867/62500)⟩, ⟨areaIndex (2,3,5),true,(724211/1000000)⟩, ⟨areaIndex (1,4,9),true,(43867/62500)⟩,
   ⟨areaIndex (1,3,5),true,(724211/1000000)⟩, ⟨areaIndex (1,3,4),true,(724211/1000000)⟩, ⟨areaIndex (0,1,7),true,(190291/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(111381/500000)⟩, ⟨areaIndex (4,8,9),true,(40539/200000)⟩, ⟨areaIndex (3,8,9),true,(48603/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 45,[14, 306, 266],⟨areaIndex (0,5,7),true,(315043/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 48, 45],⟨areaIndex (0,5,9),true,(389507/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[301, 45, 24],⟨areaIndex (1,3,8),true,(40597/125000)⟩⟩, .regular ⟨.polynomial 64,[258, 297, 13],⟨areaIndex (1,8,9),false,(598471/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[47, 46, 24],⟨areaIndex (1,8,9),true,(81917/250000)⟩⟩, .regular ⟨.polynomial 49,[282, 20, 25],⟨areaIndex (2,8,9),true,(345199/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[38, 59, 308, 13, 261],⟨areaIndex (1,2,3),true,(113667/1000000)⟩⟩, .regular ⟨.polynomial 3,[13, 301, 4, 303, 264],⟨areaIndex (1,5,8),true,(28441/250000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 282, 15, 292, 224],⟨areaIndex (1,3,9),true,(4323/40000)⟩⟩, .regular ⟨.polynomial 54,[13, 283, 293, 285, 225],⟨areaIndex (3,5,9),true,(10541/100000)⟩⟩,
   .regular ⟨.polynomial 7,[293, 0, 13, 286, 228],⟨areaIndex (4,5,9),true,(104391/1000000)⟩⟩, .regular ⟨.polynomial 66,[305, 5, 6, 292, 29],⟨areaIndex (1,2,8),true,(1339/10000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(1339/10000)⟩, ⟨areaIndex (4,5,9),true,(104391/1000000)⟩, ⟨areaIndex (3,5,9),true,(10541/100000)⟩,
   ⟨areaIndex (1,3,9),true,(4323/40000)⟩, ⟨areaIndex (1,5,8),true,(28441/250000)⟩, ⟨areaIndex (1,2,3),true,(113667/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(345199/1000000)⟩, ⟨areaIndex (1,8,9),true,(81917/250000)⟩, ⟨areaIndex (1,8,9),false,(598471/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(40597/125000)⟩, ⟨areaIndex (0,5,9),true,(389507/1000000)⟩, ⟨areaIndex (0,5,7),true,(315043/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 9,[10, 27, 317, 15, 272],⟨areaIndex (5,7,9),true,(178341/1000000)⟩⟩, .regular ⟨.polynomial 11,[20, 318, 287, 21, 4, 47, 268],⟨areaIndex (0,3,7),true,(64553/500000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 54, 17, 329, 298, 28, 232],⟨areaIndex (0,8,9),true,(99503/1000000)⟩⟩, .regular ⟨.polynomial 67,[282, 6, 35, 22, 25, 314, 28],⟨areaIndex (4,7,9),true,(21843/125000)⟩⟩,
   .regular ⟨.polynomial 15,[39, 310, 282, 23, 38, 312, 33],⟨areaIndex (3,5,8),true,(181743/1000000)⟩⟩, .regular ⟨.polynomial 16,[283, 22, 37, 313, 4, 311, 34],⟨areaIndex (5,8,9),true,(161927/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[317, 299, 40, 50, 15, 300, 234],⟨areaIndex (1,7,8),true,(108687/1000000)⟩⟩, .regular ⟨.polynomial 19,[318, 22, 290, 45, 10, 299, 237],⟨areaIndex (1,7,9),true,(23811/200000)⟩⟩,
   .regular ⟨.polynomial 59,[338, 35, 18, 323, 21, 300, 274],⟨areaIndex (0,2,7),true,(83231/500000)⟩⟩, .regular ⟨.polynomial 68,[339, 15, 19, 9, 22, 300, 275],⟨areaIndex (0,2,8),true,(124783/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[48, 293, 25, 321, 324, 45, 276],⟨areaIndex (2,3,7),true,(51983/500000)⟩⟩, .regular ⟨.polynomial 71,[25, 291, 23, 317, 341, 35, 279],⟨areaIndex (0,4,8),true,(95941/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(95941/1000000)⟩, ⟨areaIndex (2,3,7),true,(51983/500000)⟩, ⟨areaIndex (0,2,8),true,(124783/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(83231/500000)⟩, ⟨areaIndex (1,7,9),true,(23811/200000)⟩, ⟨areaIndex (1,7,8),true,(108687/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(161927/1000000)⟩, ⟨areaIndex (3,5,8),true,(181743/1000000)⟩, ⟨areaIndex (4,7,9),true,(21843/125000)⟩,
   ⟨areaIndex (0,8,9),true,(99503/1000000)⟩, ⟨areaIndex (0,3,7),true,(64553/500000)⟩, ⟨areaIndex (5,7,9),true,(178341/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 23,[32, 10, 323],⟨areaIndex (0,1,3),true,(412397/1000000)⟩⟩, .regular ⟨.polynomial 25,[340, 1, 37],⟨areaIndex (0,3,4),true,(79141/200000)⟩⟩,
   .regular ⟨.polynomial 26,[341, 40, 9],⟨areaIndex (0,3,5),true,(201893/500000)⟩⟩, .regular ⟨.polynomial 72,[3, 333, 294],⟨areaIndex (0,4,7),true,(281941/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[42, 13, 10],⟨areaIndex (0,5,9),true,(390473/1000000)⟩⟩, .regular ⟨.polynomial 28,[17, 323, 310],⟨areaIndex (1,2,4),true,(3199/10000)⟩⟩,
   .regular ⟨.polynomial 61,[329, 11, 52],⟨areaIndex (1,3,8),true,(10189/31250)⟩⟩, .regular ⟨.polynomial 29,[23, 12, 297],⟨areaIndex (1,5,7),true,(315451/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 12, 52],⟨areaIndex (1,8,9),true,(82441/250000)⟩⟩, .regular ⟨.polynomial 62,[10, 315, 42],⟨areaIndex (2,3,4),true,(26233/62500)⟩⟩,
   .regular ⟨.polynomial 63,[11, 311, 56],⟨areaIndex (2,3,8),true,(321327/1000000)⟩⟩, .support 69 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 60] ⟨areaIndex (1,2,5),true,(17207/125000)⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(17207/125000)⟩, ⟨areaIndex (2,3,8),true,(321327/1000000)⟩, ⟨areaIndex (2,3,4),true,(26233/62500)⟩,
   ⟨areaIndex (1,8,9),true,(82441/250000)⟩, ⟨areaIndex (1,5,7),true,(315451/1000000)⟩, ⟨areaIndex (1,3,8),true,(10189/31250)⟩,
   ⟨areaIndex (1,2,4),true,(3199/10000)⟩, ⟨areaIndex (0,5,9),true,(390473/1000000)⟩, ⟨areaIndex (0,4,7),true,(281941/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(201893/500000)⟩, ⟨areaIndex (0,3,4),true,(79141/200000)⟩, ⟨areaIndex (0,1,3),true,(412397/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 34,[2],⟨areaIndex (2,4,5),false,(36267/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[299, 17, 342, 45, 11, 44, 311],⟨areaIndex (3,4,7),true,(44601/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[298, 53, 343, 17, 11, 42, 28],⟨areaIndex (3,5,7),true,(252899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[299, 54, 344, 18, 354, 4, 50],⟨areaIndex (3,7,8),true,(24921/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[300, 55, 345, 19, 11, 43],⟨areaIndex (5,7,9),true,(3571/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[300, 24, 55, 356, 346, 312, 0],⟨areaIndex (7,8,9),true,(51027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[299, 54, 336, 11, 48, 338],⟨areaIndex (1,5,8),true,(56957/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[300, 55, 337, 12, 298, 317],⟨areaIndex (4,8,9),false,(232723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[300, 5, 12, 343, 301, 340],⟨areaIndex (1,4,7),false,(28593/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[301, 6, 13, 344, 301],⟨areaIndex (1,5,7),false,(644259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[302, 7, 14, 345, 348, 330, 49],⟨areaIndex (2,7,9),true,(150187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 314, 28, 341, 365, 360, 46],⟨areaIndex (0,5,8),true,(12911/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(12911/100000)⟩, ⟨areaIndex (2,7,9),true,(150187/1000000)⟩, ⟨areaIndex (1,5,7),false,(644259/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(28593/50000)⟩, ⟨areaIndex (4,8,9),false,(232723/500000)⟩, ⟨areaIndex (1,5,8),true,(56957/500000)⟩,
   ⟨areaIndex (7,8,9),true,(51027/500000)⟩, ⟨areaIndex (5,7,9),true,(3571/20000)⟩, ⟨areaIndex (3,7,8),true,(24921/200000)⟩,
   ⟨areaIndex (3,5,7),true,(252899/1000000)⟩, ⟨areaIndex (3,4,7),true,(44601/200000)⟩, ⟨areaIndex (2,4,5),false,(36267/62500)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[303, 58, 15, 342, 305, 39],⟨areaIndex (1,3,8),false,(587231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 315, 30, 6, 56, 325, 11],⟨areaIndex (3,4,8),true,(207103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[4, 316, 31, 7, 41, 40, 321],⟨areaIndex (3,8,9),true,(97269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[5, 317, 32, 8, 56, 40, 35],⟨areaIndex (4,8,9),true,(203077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[48, 10, 32, 33, 59, 2, 326],⟨areaIndex (3,4,7),true,(44667/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[271, 14, 333, 30, 372, 28, 371],⟨areaIndex (0,1,7),true,(11953/62500)⟩⟩,
   .regular ⟨.polynomial 35,[14, 321],⟨areaIndex (1,3,4),true,(144891/200000)⟩⟩, .regular ⟨.polynomial 36,[15, 321],⟨areaIndex (1,3,5),true,(144891/200000)⟩⟩,
   .regular ⟨.polynomial 37,[323, 14],⟨areaIndex (1,4,9),true,(43869/62500)⟩⟩, .regular ⟨.polynomial 38,[17, 323],⟨areaIndex (2,3,5),true,(144891/200000)⟩⟩,
   .regular ⟨.polynomial 39,[324, 16],⟨areaIndex (2,5,9),true,(43869/62500)⟩⟩, .regular ⟨.polynomial 40,[5, 45, 358],⟨areaIndex (0,1,3),true,(206677/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(206677/500000)⟩, ⟨areaIndex (2,5,9),true,(43869/62500)⟩, ⟨areaIndex (2,3,5),true,(144891/200000)⟩,
   ⟨areaIndex (1,4,9),true,(43869/62500)⟩, ⟨areaIndex (1,3,5),true,(144891/200000)⟩, ⟨areaIndex (1,3,4),true,(144891/200000)⟩,
   ⟨areaIndex (0,1,7),true,(11953/62500)⟩, ⟨areaIndex (3,4,7),true,(44667/200000)⟩, ⟨areaIndex (4,8,9),true,(203077/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(97269/1000000)⟩, ⟨areaIndex (3,4,8),true,(207103/1000000)⟩, ⟨areaIndex (1,3,8),false,(587231/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 41,[6, 365, 40],⟨areaIndex (0,1,9),true,(403303/1000000)⟩⟩, .regular ⟨.polynomial 70,[376, 13, 44],⟨areaIndex (0,3,5),true,(403853/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 368, 328],⟨areaIndex (0,5,7),true,(31511/100000)⟩⟩, .regular ⟨.polynomial 46,[15, 48, 45],⟨areaIndex (0,5,9),true,(19527/50000)⟩⟩,
   .regular ⟨.polynomial 48,[363, 45, 24],⟨areaIndex (1,3,8),true,(81573/250000)⟩⟩, .regular ⟨.polynomial 64,[320, 359, 13],⟨areaIndex (1,8,9),false,(598089/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[47, 46, 24],⟨areaIndex (1,8,9),true,(82449/250000)⟩⟩, .regular ⟨.polynomial 49,[344, 20, 25],⟨areaIndex (2,8,9),true,(345241/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[38, 59, 370, 13, 323],⟨areaIndex (1,2,3),true,(57007/500000)⟩⟩, .regular ⟨.polynomial 3,[13, 363, 4, 365, 326],⟨areaIndex (1,5,8),true,(7123/62500)⟩⟩,
   .regular ⟨.polynomial 53,[1, 344, 15, 354, 286],⟨areaIndex (1,3,9),true,(13519/125000)⟩⟩, .regular ⟨.polynomial 54,[13, 345, 355, 347, 287],⟨areaIndex (3,5,9),true,(105441/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(105441/1000000)⟩, ⟨areaIndex (1,3,9),true,(13519/125000)⟩, ⟨areaIndex (1,5,8),true,(7123/62500)⟩,
   ⟨areaIndex (1,2,3),true,(57007/500000)⟩, ⟨areaIndex (2,8,9),true,(345241/1000000)⟩, ⟨areaIndex (1,8,9),true,(82449/250000)⟩,
   ⟨areaIndex (1,8,9),false,(598089/1000000)⟩, ⟨areaIndex (1,3,8),true,(81573/250000)⟩, ⟨areaIndex (0,5,9),true,(19527/50000)⟩,
   ⟨areaIndex (0,5,7),true,(31511/100000)⟩, ⟨areaIndex (0,3,5),true,(403853/1000000)⟩, ⟨areaIndex (0,1,9),true,(403303/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 7,[355, 0, 13, 348, 290],⟨areaIndex (4,5,9),true,(26101/250000)⟩⟩, .regular ⟨.polynomial 66,[367, 5, 6, 354, 29],⟨areaIndex (1,2,8),true,(67439/500000)⟩⟩,
   .regular ⟨.polynomial 9,[10, 27, 379, 15, 334],⟨areaIndex (5,7,9),true,(7143/40000)⟩⟩, .regular ⟨.polynomial 11,[20, 380, 349, 21, 4, 47, 330],⟨areaIndex (0,3,7),true,(129341/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 54, 17, 391, 360, 28, 294],⟨areaIndex (0,8,9),true,(19943/200000)⟩⟩, .regular ⟨.polynomial 67,[344, 6, 35, 22, 25, 376, 28],⟨areaIndex (4,7,9),true,(175191/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[39, 372, 344, 23, 38, 374, 33],⟨areaIndex (3,5,8),true,(45501/250000)⟩⟩, .regular ⟨.polynomial 16,[345, 22, 37, 375, 4, 373, 34],⟨areaIndex (5,8,9),true,(40519/250000)⟩⟩,
   .regular ⟨.polynomial 58,[379, 361, 40, 50, 15, 362, 296],⟨areaIndex (1,7,8),true,(109369/1000000)⟩⟩, .regular ⟨.polynomial 19,[380, 22, 352, 45, 10, 361, 299],⟨areaIndex (1,7,9),true,(119353/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[400, 35, 18, 385, 21, 362, 336],⟨areaIndex (0,2,7),true,(5221/31250)⟩⟩, .regular ⟨.polynomial 68,[401, 15, 19, 9, 22, 362, 337],⟨areaIndex (0,2,8),true,(125491/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(125491/1000000)⟩, ⟨areaIndex (0,2,7),true,(5221/31250)⟩, ⟨areaIndex (1,7,9),true,(119353/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(109369/1000000)⟩, ⟨areaIndex (5,8,9),true,(40519/250000)⟩, ⟨areaIndex (3,5,8),true,(45501/250000)⟩,
   ⟨areaIndex (4,7,9),true,(175191/1000000)⟩, ⟨areaIndex (0,8,9),true,(19943/200000)⟩, ⟨areaIndex (0,3,7),true,(129341/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(7143/40000)⟩, ⟨areaIndex (1,2,8),true,(67439/500000)⟩, ⟨areaIndex (4,5,9),true,(26101/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 60,[48, 355, 25, 383, 386, 45, 338],⟨areaIndex (2,3,7),true,(52129/500000)⟩⟩, .regular ⟨.polynomial 71,[25, 353, 23, 379, 403, 35, 341],⟨areaIndex (0,4,8),true,(96207/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[32, 10, 385],⟨areaIndex (0,1,3),true,(413589/1000000)⟩⟩, .regular ⟨.polynomial 26,[402, 39, 8],⟨areaIndex (0,3,5),true,(202057/500000)⟩⟩,
   .regular ⟨.polynomial 72,[2, 394, 355],⟨areaIndex (0,4,7),true,(282207/1000000)⟩⟩, .regular ⟨.polynomial 27,[41, 12, 9],⟨areaIndex (0,5,9),true,(390901/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 384, 371],⟨areaIndex (1,2,4),true,(160439/500000)⟩⟩, .regular ⟨.polynomial 61,[390, 10, 51],⟨areaIndex (1,3,8),true,(163487/500000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 11, 358],⟨areaIndex (1,5,7),true,(316337/1000000)⟩⟩, .regular ⟨.polynomial 30,[12, 11, 51],⟨areaIndex (1,8,9),true,(41347/125000)⟩⟩,
   .regular ⟨.polynomial 62,[9, 376, 41],⟨areaIndex (2,3,4),true,(420593/1000000)⟩⟩, .regular ⟨.polynomial 63,[10, 372, 55],⟨areaIndex (2,3,8),true,(321863/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(321863/1000000)⟩, ⟨areaIndex (2,3,4),true,(420593/1000000)⟩, ⟨areaIndex (1,8,9),true,(41347/125000)⟩,
   ⟨areaIndex (1,5,7),true,(316337/1000000)⟩, ⟨areaIndex (1,3,8),true,(163487/500000)⟩, ⟨areaIndex (1,2,4),true,(160439/500000)⟩,
   ⟨areaIndex (0,5,9),true,(390901/1000000)⟩, ⟨areaIndex (0,4,7),true,(282207/1000000)⟩, ⟨areaIndex (0,3,5),true,(202057/500000)⟩,
   ⟨areaIndex (0,1,3),true,(413589/1000000)⟩, ⟨areaIndex (0,4,8),true,(96207/1000000)⟩, ⟨areaIndex (2,3,7),true,(52129/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.support 69 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 59] ⟨areaIndex (1,2,5),true,(138867/1000000)⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (2,4,5),false,(579407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[358, 51, 403, 15, 10, 40, 26],⟨areaIndex (3,5,7),true,(253027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[359, 52, 404, 16, 414, 3, 48],⟨areaIndex (3,7,8),true,(15587/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[360, 53, 405, 17, 10, 41],⟨areaIndex (5,7,9),true,(178653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[360, 22, 53, 416, 406, 372, 0],⟨areaIndex (7,8,9),true,(20413/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[359, 52, 396, 10, 46, 398],⟨areaIndex (1,5,8),true,(114049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[360, 53, 397, 11, 358, 377],⟨areaIndex (4,8,9),false,(11613/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[360, 5, 11, 403, 361, 400],⟨areaIndex (1,4,7),false,(114349/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[361, 6, 12, 404, 361],⟨areaIndex (1,5,7),false,(644131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[362, 7, 13, 405, 408, 390, 47],⟨areaIndex (2,7,9),true,(15019/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 374, 26, 401, 425, 420, 44],⟨areaIndex (0,5,8),true,(16141/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(16141/125000)⟩, ⟨areaIndex (2,7,9),true,(15019/100000)⟩, ⟨areaIndex (1,5,7),false,(644131/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(114349/200000)⟩, ⟨areaIndex (4,8,9),false,(11613/25000)⟩, ⟨areaIndex (1,5,8),true,(114049/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(20413/200000)⟩, ⟨areaIndex (5,7,9),true,(178653/1000000)⟩, ⟨areaIndex (3,7,8),true,(15587/125000)⟩,
   ⟨areaIndex (3,5,7),true,(253027/1000000)⟩, ⟨areaIndex (2,4,5),false,(579407/1000000)⟩, ⟨areaIndex (1,2,5),true,(138867/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[363, 56, 14, 402, 365, 37],⟨areaIndex (1,3,8),false,(586841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 375, 28, 6, 54, 385, 56],⟨areaIndex (3,4,8),true,(103623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[4, 376, 29, 7, 39, 38, 381],⟨areaIndex (3,8,9),true,(973/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[5, 377, 30, 8, 54, 38, 33],⟨areaIndex (4,8,9),true,(50801/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[46, 10, 30, 31, 57, 2, 386],⟨areaIndex (3,4,7),true,(223557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[331, 14, 393, 28, 432, 26, 431],⟨areaIndex (0,1,7),true,(38323/200000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 381],⟨areaIndex (1,3,4),true,(362273/500000)⟩⟩, .regular ⟨.polynomial 36,[15, 381],⟨areaIndex (1,3,5),true,(362273/500000)⟩⟩,
   .regular ⟨.polynomial 37,[383, 14],⟨areaIndex (1,4,9),true,(140383/200000)⟩⟩, .regular ⟨.polynomial 38,[17, 383],⟨areaIndex (2,3,5),true,(362273/500000)⟩⟩,
   .regular ⟨.polynomial 39,[384, 16],⟨areaIndex (2,5,9),true,(140383/200000)⟩⟩, .regular ⟨.polynomial 40,[5, 43, 418],⟨areaIndex (0,1,3),true,(103489/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(103489/250000)⟩, ⟨areaIndex (2,5,9),true,(140383/200000)⟩, ⟨areaIndex (2,3,5),true,(362273/500000)⟩,
   ⟨areaIndex (1,4,9),true,(140383/200000)⟩, ⟨areaIndex (1,3,5),true,(362273/500000)⟩, ⟨areaIndex (1,3,4),true,(362273/500000)⟩,
   ⟨areaIndex (0,1,7),true,(38323/200000)⟩, ⟨areaIndex (3,4,7),true,(223557/1000000)⟩, ⟨areaIndex (4,8,9),true,(50801/250000)⟩,
   ⟨areaIndex (3,8,9),true,(973/10000)⟩, ⟨areaIndex (3,4,8),true,(103623/500000)⟩, ⟨areaIndex (1,3,8),false,(586841/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 41,[6, 425, 38],⟨areaIndex (0,1,9),true,(6312/15625)⟩⟩, .regular ⟨.polynomial 70,[436, 13, 42],⟨areaIndex (0,3,5),true,(101033/250000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 428, 388],⟨areaIndex (0,5,7),true,(39391/125000)⟩⟩, .regular ⟨.polynomial 46,[15, 46, 43],⟨areaIndex (0,5,9),true,(390919/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[423, 43, 24],⟨areaIndex (1,3,8),true,(65413/200000)⟩⟩, .regular ⟨.polynomial 64,[380, 419, 13],⟨areaIndex (1,8,9),false,(298981/500000)⟩⟩,
   .regular ⟨.polynomial 65,[45, 44, 24],⟨areaIndex (1,8,9),true,(330787/1000000)⟩⟩, .regular ⟨.polynomial 49,[404, 20, 25],⟨areaIndex (2,8,9),true,(69051/200000)⟩⟩,
   .regular ⟨.polynomial 51,[37, 57, 430, 13, 383],⟨areaIndex (1,2,3),true,(114169/1000000)⟩⟩, .regular ⟨.polynomial 3,[13, 423, 4, 425, 386],⟨areaIndex (1,5,8),true,(114069/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 404, 15, 414, 346],⟨areaIndex (1,3,9),true,(108183/1000000)⟩⟩, .regular ⟨.polynomial 54,[13, 405, 415, 407, 347],⟨areaIndex (3,5,9),true,(105453/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(105453/1000000)⟩, ⟨areaIndex (1,3,9),true,(108183/1000000)⟩, ⟨areaIndex (1,5,8),true,(114069/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(114169/1000000)⟩, ⟨areaIndex (2,8,9),true,(69051/200000)⟩, ⟨areaIndex (1,8,9),true,(330787/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(298981/500000)⟩, ⟨areaIndex (1,3,8),true,(65413/200000)⟩, ⟨areaIndex (0,5,9),true,(390919/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(39391/125000)⟩, ⟨areaIndex (0,3,5),true,(101033/250000)⟩, ⟨areaIndex (0,1,9),true,(6312/15625)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 7,[415, 0, 13, 408, 350],⟨areaIndex (4,5,9),true,(104409/1000000)⟩⟩, .regular ⟨.polynomial 66,[427, 5, 6, 414, 29],⟨areaIndex (1,2,8),true,(33837/250000)⟩⟩,
   .regular ⟨.polynomial 9,[10, 27, 439, 15, 394],⟨areaIndex (5,7,9),true,(8933/50000)⟩⟩, .regular ⟨.polynomial 11,[20, 440, 409, 21, 4, 46, 390],⟨areaIndex (0,3,7),true,(129431/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 52, 17, 451, 420, 28, 354],⟨areaIndex (0,8,9),true,(99801/1000000)⟩⟩, .regular ⟨.polynomial 67,[404, 6, 35, 22, 25, 436, 28],⟨areaIndex (4,7,9),true,(87681/500000)⟩⟩,
   .regular ⟨.polynomial 15,[39, 432, 404, 23, 38, 434, 33],⟨areaIndex (3,5,8),true,(91047/500000)⟩⟩, .regular ⟨.polynomial 16,[405, 22, 37, 435, 4, 433, 34],⟨areaIndex (5,8,9),true,(162127/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[439, 421, 40, 49, 15, 422, 356],⟨areaIndex (1,7,8),true,(54839/500000)⟩⟩, .regular ⟨.polynomial 19,[440, 22, 412, 44, 10, 421, 359],⟨areaIndex (1,7,9),true,(1867/15625)⟩⟩,
   .regular ⟨.polynomial 59,[460, 35, 18, 445, 21, 422, 396],⟨areaIndex (0,2,7),true,(83649/500000)⟩⟩, .regular ⟨.polynomial 68,[461, 15, 19, 9, 22, 422, 397],⟨areaIndex (0,2,8),true,(125797/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(125797/1000000)⟩, ⟨areaIndex (0,2,7),true,(83649/500000)⟩, ⟨areaIndex (1,7,9),true,(1867/15625)⟩,
   ⟨areaIndex (1,7,8),true,(54839/500000)⟩, ⟨areaIndex (5,8,9),true,(162127/1000000)⟩, ⟨areaIndex (3,5,8),true,(91047/500000)⟩,
   ⟨areaIndex (4,7,9),true,(87681/500000)⟩, ⟨areaIndex (0,8,9),true,(99801/1000000)⟩, ⟨areaIndex (0,3,7),true,(129431/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(8933/50000)⟩, ⟨areaIndex (1,2,8),true,(33837/250000)⟩, ⟨areaIndex (4,5,9),true,(104409/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 60,[47, 415, 25, 443, 446, 45, 398],⟨areaIndex (2,3,7),true,(104387/1000000)⟩⟩, .regular ⟨.polynomial 71,[25, 413, 23, 439, 463, 35, 401],⟨areaIndex (0,4,8),true,(96303/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[32, 10, 445],⟨areaIndex (0,1,3),true,(207023/500000)⟩⟩, .regular ⟨.polynomial 26,[462, 39, 8],⟨areaIndex (0,3,5),true,(202111/500000)⟩⟩,
   .regular ⟨.polynomial 72,[2, 454, 415],⟨areaIndex (0,4,7),true,(282303/1000000)⟩⟩, .regular ⟨.polynomial 27,[41, 12, 9],⟨areaIndex (0,5,9),true,(24441/62500)⟩⟩,
   .regular ⟨.polynomial 28,[16, 444, 431],⟨areaIndex (1,2,4),true,(80337/250000)⟩⟩, .regular ⟨.polynomial 61,[450, 10, 51],⟨areaIndex (1,3,8),true,(163687/500000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 11, 418],⟨areaIndex (1,5,7),true,(316747/1000000)⟩⟩, .regular ⟨.polynomial 30,[12, 11, 51],⟨areaIndex (1,8,9),true,(331231/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[9, 436, 41],⟨areaIndex (2,3,4),true,(26309/62500)⟩⟩, .regular ⟨.polynomial 63,[10, 432, 55],⟨areaIndex (2,3,8),true,(322083/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(322083/1000000)⟩, ⟨areaIndex (2,3,4),true,(26309/62500)⟩, ⟨areaIndex (1,8,9),true,(331231/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(316747/1000000)⟩, ⟨areaIndex (1,3,8),true,(163687/500000)⟩, ⟨areaIndex (1,2,4),true,(80337/250000)⟩,
   ⟨areaIndex (0,5,9),true,(24441/62500)⟩, ⟨areaIndex (0,4,7),true,(282303/1000000)⟩, ⟨areaIndex (0,3,5),true,(202111/500000)⟩,
   ⟨areaIndex (0,1,3),true,(207023/500000)⟩, ⟨areaIndex (0,4,8),true,(96303/1000000)⟩, ⟨areaIndex (2,3,7),true,(104387/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.support 69 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 58] ⟨areaIndex (1,2,5),true,(69671/500000)⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (2,4,5),false,(36191/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[418, 51, 463, 15, 10, 40, 26],⟨areaIndex (3,5,7),true,(15817/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[419, 52, 464, 16, 474, 3, 48],⟨areaIndex (3,7,8),true,(24947/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[420, 53, 465, 17, 10, 41],⟨areaIndex (5,7,9),true,(178689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[420, 22, 53, 476, 466, 432, 0],⟨areaIndex (7,8,9),true,(102069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[419, 52, 456, 10, 46, 458],⟨areaIndex (1,5,8),true,(57053/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[420, 53, 457, 11, 418, 437],⟨areaIndex (4,8,9),false,(11603/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[420, 5, 11, 463, 421, 460],⟨areaIndex (1,4,7),false,(71463/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[421, 6, 12, 464, 421],⟨areaIndex (1,5,7),false,(322043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[422, 7, 13, 465, 468, 450, 47],⟨areaIndex (2,7,9),true,(9387/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 434, 26, 461, 485, 480, 44],⟨areaIndex (0,5,8),true,(129133/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(129133/1000000)⟩, ⟨areaIndex (2,7,9),true,(9387/62500)⟩, ⟨areaIndex (1,5,7),false,(322043/500000)⟩,
   ⟨areaIndex (1,4,7),false,(71463/125000)⟩, ⟨areaIndex (4,8,9),false,(11603/25000)⟩, ⟨areaIndex (1,5,8),true,(57053/500000)⟩,
   ⟨areaIndex (7,8,9),true,(102069/1000000)⟩, ⟨areaIndex (5,7,9),true,(178689/1000000)⟩, ⟨areaIndex (3,7,8),true,(24947/200000)⟩,
   ⟨areaIndex (3,5,7),true,(15817/62500)⟩, ⟨areaIndex (2,4,5),false,(36191/62500)⟩, ⟨areaIndex (1,2,5),true,(69671/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[423, 56, 14, 462, 425, 37],⟨areaIndex (1,3,8),false,(586711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 435, 28, 6, 54, 445, 56],⟨areaIndex (3,4,8),true,(103659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[4, 436, 29, 7, 39, 38, 441],⟨areaIndex (3,8,9),true,(3041/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[5, 437, 30, 8, 54, 38, 33],⟨areaIndex (4,8,9),true,(203253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[46, 10, 30, 31, 57, 2, 446],⟨areaIndex (3,4,7),true,(44729/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[391, 14, 453, 28, 492, 26, 491],⟨areaIndex (0,1,7),true,(47939/250000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 441],⟨areaIndex (1,3,4),true,(144917/200000)⟩⟩, .regular ⟨.polynomial 36,[15, 441],⟨areaIndex (1,3,5),true,(144917/200000)⟩⟩,
   .regular ⟨.polynomial 37,[443, 14],⟨areaIndex (1,4,9),true,(701919/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 443],⟨areaIndex (2,3,5),true,(144917/200000)⟩⟩,
   .regular ⟨.polynomial 39,[444, 16],⟨areaIndex (2,5,9),true,(701919/1000000)⟩⟩, .regular ⟨.polynomial 40,[5, 43, 478],⟨areaIndex (0,1,3),true,(414187/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(414187/1000000)⟩, ⟨areaIndex (2,5,9),true,(701919/1000000)⟩, ⟨areaIndex (2,3,5),true,(144917/200000)⟩,
   ⟨areaIndex (1,4,9),true,(701919/1000000)⟩, ⟨areaIndex (1,3,5),true,(144917/200000)⟩, ⟨areaIndex (1,3,4),true,(144917/200000)⟩,
   ⟨areaIndex (0,1,7),true,(47939/250000)⟩, ⟨areaIndex (3,4,7),true,(44729/200000)⟩, ⟨areaIndex (4,8,9),true,(203253/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(3041/31250)⟩, ⟨areaIndex (3,4,8),true,(103659/500000)⟩, ⟨areaIndex (1,3,8),false,(586711/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 41,[6, 485, 38],⟨areaIndex (0,1,9),true,(101061/250000)⟩⟩, .regular ⟨.polynomial 70,[496, 13, 42],⟨areaIndex (0,3,5),true,(404227/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 488, 448],⟨areaIndex (0,5,7),true,(315133/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 46, 43],⟨areaIndex (0,5,9),true,(391061/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[483, 43, 24],⟨areaIndex (1,3,8),true,(327413/1000000)⟩⟩, .regular ⟨.polynomial 64,[440, 479, 13],⟨areaIndex (1,8,9),false,(597913/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[45, 44, 24],⟨areaIndex (1,8,9),true,(66247/200000)⟩⟩, .regular ⟨.polynomial 49,[464, 20, 25],⟨areaIndex (2,8,9),true,(345261/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[37, 57, 490, 13, 443],⟨areaIndex (1,2,3),true,(114241/1000000)⟩⟩, .regular ⟨.polynomial 3,[13, 483, 4, 485, 446],⟨areaIndex (1,5,8),true,(22823/200000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 464, 15, 474, 406],⟨areaIndex (1,3,9),true,(54099/500000)⟩⟩, .regular ⟨.polynomial 54,[13, 465, 475, 467, 407],⟨areaIndex (3,5,9),true,(52729/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(52729/500000)⟩, ⟨areaIndex (1,3,9),true,(54099/500000)⟩, ⟨areaIndex (1,5,8),true,(22823/200000)⟩,
   ⟨areaIndex (1,2,3),true,(114241/1000000)⟩, ⟨areaIndex (2,8,9),true,(345261/1000000)⟩, ⟨areaIndex (1,8,9),true,(66247/200000)⟩,
   ⟨areaIndex (1,8,9),false,(597913/1000000)⟩, ⟨areaIndex (1,3,8),true,(327413/1000000)⟩, ⟨areaIndex (0,5,9),true,(391061/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(315133/1000000)⟩, ⟨areaIndex (0,3,5),true,(404227/1000000)⟩, ⟨areaIndex (0,1,9),true,(101061/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 7,[475, 0, 13, 468, 410],⟨areaIndex (4,5,9),true,(104411/1000000)⟩⟩, .regular ⟨.polynomial 66,[487, 5, 6, 474, 29],⟨areaIndex (1,2,8),true,(27111/200000)⟩⟩,
   .regular ⟨.polynomial 9,[10, 27, 499, 15, 454],⟨areaIndex (5,7,9),true,(44673/250000)⟩⟩, .regular ⟨.polynomial 11,[20, 500, 469, 21, 4, 46, 450],⟨areaIndex (0,3,7),true,(64733/500000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 52, 17, 511, 480, 28, 414],⟨areaIndex (0,8,9),true,(99839/1000000)⟩⟩, .regular ⟨.polynomial 67,[464, 6, 35, 22, 25, 496, 28],⟨areaIndex (4,7,9),true,(175423/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[39, 492, 464, 23, 38, 494, 33],⟨areaIndex (3,5,8),true,(182127/1000000)⟩⟩, .regular ⟨.polynomial 16,[465, 22, 37, 495, 4, 493, 34],⟨areaIndex (5,8,9),true,(32429/200000)⟩⟩,
   .regular ⟨.polynomial 58,[499, 481, 40, 49, 15, 482, 416],⟨areaIndex (1,7,8),true,(54911/500000)⟩⟩, .regular ⟨.polynomial 19,[500, 22, 472, 44, 10, 481, 419],⟨areaIndex (1,7,9),true,(119541/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[520, 35, 18, 505, 21, 482, 456],⟨areaIndex (0,2,7),true,(167391/1000000)⟩⟩, .regular ⟨.polynomial 68,[521, 15, 19, 9, 22, 482, 457],⟨areaIndex (0,2,8),true,(125927/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(125927/1000000)⟩, ⟨areaIndex (0,2,7),true,(167391/1000000)⟩, ⟨areaIndex (1,7,9),true,(119541/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(54911/500000)⟩, ⟨areaIndex (5,8,9),true,(32429/200000)⟩, ⟨areaIndex (3,5,8),true,(182127/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(175423/1000000)⟩, ⟨areaIndex (0,8,9),true,(99839/1000000)⟩, ⟨areaIndex (0,3,7),true,(64733/500000)⟩,
   ⟨areaIndex (5,7,9),true,(44673/250000)⟩, ⟨areaIndex (1,2,8),true,(27111/200000)⟩, ⟨areaIndex (4,5,9),true,(104411/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 60,[47, 475, 25, 503, 506, 45, 458],⟨areaIndex (2,3,7),true,(104437/1000000)⟩⟩, .regular ⟨.polynomial 71,[25, 473, 23, 499, 523, 35, 461],⟨areaIndex (0,4,8),true,(96341/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[32, 10, 505],⟨areaIndex (0,1,3),true,(207111/500000)⟩⟩, .regular ⟨.polynomial 26,[522, 39, 8],⟨areaIndex (0,3,5),true,(20213/50000)⟩⟩,
   .regular ⟨.polynomial 72,[2, 514, 475],⟨areaIndex (0,4,7),true,(282341/1000000)⟩⟩, .regular ⟨.polynomial 27,[41, 12, 9],⟨areaIndex (0,5,9),true,(391117/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 504, 491],⟨areaIndex (1,2,4),true,(64311/200000)⟩⟩, .regular ⟨.polynomial 61,[510, 10, 51],⟨areaIndex (1,3,8),true,(327557/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 11, 478],⟨areaIndex (1,5,7),true,(316937/1000000)⟩⟩, .regular ⟨.polynomial 30,[12, 11, 51],⟨areaIndex (1,8,9),true,(41429/125000)⟩⟩,
   .regular ⟨.polynomial 62,[9, 496, 41],⟨areaIndex (2,3,4),true,(210541/500000)⟩⟩, .regular ⟨.polynomial 63,[10, 492, 55],⟨areaIndex (2,3,8),true,(80543/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(80543/250000)⟩, ⟨areaIndex (2,3,4),true,(210541/500000)⟩, ⟨areaIndex (1,8,9),true,(41429/125000)⟩,
   ⟨areaIndex (1,5,7),true,(316937/1000000)⟩, ⟨areaIndex (1,3,8),true,(327557/1000000)⟩, ⟨areaIndex (1,2,4),true,(64311/200000)⟩,
   ⟨areaIndex (0,5,9),true,(391117/1000000)⟩, ⟨areaIndex (0,4,7),true,(282341/1000000)⟩, ⟨areaIndex (0,3,5),true,(20213/50000)⟩,
   ⟨areaIndex (0,1,3),true,(207111/500000)⟩, ⟨areaIndex (0,4,8),true,(96341/1000000)⟩, ⟨areaIndex (2,3,7),true,(104437/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.support 69 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 58] ⟨areaIndex (1,2,5),true,(69771/500000)⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (2,4,5),false,(289459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[478, 51, 523, 15, 10, 40, 26],⟨areaIndex (3,5,7),true,(253089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[479, 52, 524, 16, 534, 3, 48],⟨areaIndex (3,7,8),true,(499/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[480, 53, 525, 17, 10, 41],⟨areaIndex (5,7,9),true,(11169/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[480, 22, 53, 536, 526, 492, 0],⟨areaIndex (7,8,9),true,(10207/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[479, 52, 516, 10, 46, 518],⟨areaIndex (1,5,8),true,(28533/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[480, 53, 517, 11, 478, 497],⟨areaIndex (4,8,9),false,(463937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[480, 5, 11, 523, 481, 520],⟨areaIndex (1,4,7),false,(571689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[481, 6, 12, 524, 481],⟨areaIndex (1,5,7),false,(644069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 493, 25, 520, 544, 539, 43],⟨areaIndex (0,5,8),true,(25827/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[482, 55, 13, 521, 484, 36],⟨areaIndex (1,3,8),false,(29333/50000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(29333/50000)⟩, ⟨areaIndex (0,5,8),true,(25827/200000)⟩, ⟨areaIndex (1,5,7),false,(644069/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(571689/1000000)⟩, ⟨areaIndex (4,8,9),false,(463937/1000000)⟩, ⟨areaIndex (1,5,8),true,(28533/250000)⟩,
   ⟨areaIndex (7,8,9),true,(10207/100000)⟩, ⟨areaIndex (5,7,9),true,(11169/62500)⟩, ⟨areaIndex (3,7,8),true,(499/4000)⟩,
   ⟨areaIndex (3,5,7),true,(253089/1000000)⟩, ⟨areaIndex (2,4,5),false,(289459/500000)⟩, ⟨areaIndex (1,2,5),true,(69771/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 494, 27, 5, 53, 504, 55],⟨areaIndex (3,4,8),true,(51837/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[3, 495, 28, 6, 38, 37, 500],⟨areaIndex (3,8,9),true,(48659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[4, 496, 29, 7, 53, 37, 32],⟨areaIndex (4,8,9),true,(203271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[45, 9, 29, 30, 56, 2, 505],⟨areaIndex (3,4,7),true,(223679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[450, 13, 512, 27, 551, 25, 550],⟨areaIndex (0,1,7),true,(19181/100000)⟩⟩, .regular ⟨.polynomial 35,[13, 500],⟨areaIndex (1,3,4),true,(3623/5000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 500],⟨areaIndex (1,3,5),true,(3623/5000)⟩⟩, .regular ⟨.polynomial 37,[502, 13],⟨areaIndex (1,4,9),true,(4387/6250)⟩⟩,
   .regular ⟨.polynomial 38,[16, 502],⟨areaIndex (2,3,5),true,(3623/5000)⟩⟩, .regular ⟨.polynomial 39,[503, 15],⟨areaIndex (2,5,9),true,(4387/6250)⟩⟩,
   .regular ⟨.polynomial 41,[5, 543, 36],⟨areaIndex (0,1,9),true,(404351/1000000)⟩⟩, .regular ⟨.polynomial 45,[12, 545, 505],⟨areaIndex (0,5,7),true,(63027/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(63027/200000)⟩, ⟨areaIndex (0,1,9),true,(404351/1000000)⟩, ⟨areaIndex (2,5,9),true,(4387/6250)⟩,
   ⟨areaIndex (2,3,5),true,(3623/5000)⟩, ⟨areaIndex (1,4,9),true,(4387/6250)⟩, ⟨areaIndex (1,3,5),true,(3623/5000)⟩,
   ⟨areaIndex (1,3,4),true,(3623/5000)⟩, ⟨areaIndex (0,1,7),true,(19181/100000)⟩, ⟨areaIndex (3,4,7),true,(223679/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(203271/1000000)⟩, ⟨areaIndex (3,8,9),true,(48659/500000)⟩, ⟨areaIndex (3,4,8),true,(51837/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 46,[13, 43, 40],⟨areaIndex (0,5,9),true,(391119/1000000)⟩⟩, .regular ⟨.polynomial 48,[540, 40, 21],⟨areaIndex (1,3,8),true,(81893/250000)⟩⟩,
   .regular ⟨.polynomial 64,[497, 536, 11],⟨areaIndex (1,8,9),false,(119579/200000)⟩⟩, .regular ⟨.polynomial 65,[42, 41, 21],⟨areaIndex (1,8,9),true,(331433/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[521, 77, 22],⟨areaIndex (2,8,9),true,(172631/500000)⟩⟩, .regular ⟨.polynomial 51,[34, 54, 547, 11, 500],⟨areaIndex (1,2,3),true,(114273/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 540, 4, 542, 503],⟨areaIndex (1,5,8),true,(22827/200000)⟩⟩, .regular ⟨.polynomial 53,[1, 521, 13, 531, 463],⟨areaIndex (1,3,9),true,(27051/250000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 522, 532, 524, 464],⟨areaIndex (3,5,9),true,(5273/50000)⟩⟩, .regular ⟨.polynomial 7,[532, 0, 11, 525, 467],⟨areaIndex (4,5,9),true,(26103/250000)⟩⟩,
   .regular ⟨.polynomial 66,[544, 5, 6, 531, 26],⟨areaIndex (1,2,8),true,(135649/1000000)⟩⟩, .regular ⟨.polynomial 9,[10, 84, 556, 13, 511],⟨areaIndex (5,7,9),true,(35741/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(35741/200000)⟩, ⟨areaIndex (1,2,8),true,(135649/1000000)⟩, ⟨areaIndex (4,5,9),true,(26103/250000)⟩,
   ⟨areaIndex (3,5,9),true,(5273/50000)⟩, ⟨areaIndex (1,3,9),true,(27051/250000)⟩, ⟨areaIndex (1,5,8),true,(22827/200000)⟩,
   ⟨areaIndex (1,2,3),true,(114273/1000000)⟩, ⟨areaIndex (2,8,9),true,(172631/500000)⟩, ⟨areaIndex (1,8,9),true,(331433/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(119579/200000)⟩, ⟨areaIndex (1,3,8),true,(81893/250000)⟩, ⟨areaIndex (0,5,9),true,(391119/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 11,[18, 557, 526, 19, 4, 43, 507],⟨areaIndex (0,3,7),true,(129479/1000000)⟩⟩, .regular ⟨.polynomial 56,[4, 49, 15, 568, 537, 26, 471],⟨areaIndex (0,8,9),true,(49927/500000)⟩⟩,
   .regular ⟨.polynomial 67,[521, 6, 32, 20, 23, 553, 26],⟨areaIndex (4,7,9),true,(35089/200000)⟩⟩, .regular ⟨.polynomial 15,[36, 549, 521, 21, 35, 551, 30],⟨areaIndex (3,5,8),true,(9107/50000)⟩⟩,
   .regular ⟨.polynomial 16,[522, 20, 34, 552, 4, 550, 31],⟨areaIndex (5,8,9),true,(20269/125000)⟩⟩, .regular ⟨.polynomial 58,[556, 538, 37, 46, 15, 539, 473],⟨areaIndex (1,7,8),true,(21977/200000)⟩⟩,
   .regular ⟨.polynomial 19,[557, 20, 529, 41, 10, 538, 476],⟨areaIndex (1,7,9),true,(29891/250000)⟩⟩, .regular ⟨.polynomial 59,[577, 92, 18, 562, 20, 539, 513],⟨areaIndex (0,2,7),true,(167427/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[578, 15, 19, 9, 21, 539, 514],⟨areaIndex (0,2,8),true,(125983/1000000)⟩⟩, .regular ⟨.polynomial 60,[44, 532, 23, 560, 563, 42, 515],⟨areaIndex (2,3,7),true,(52229/500000)⟩⟩,
   .regular ⟨.polynomial 23,[29, 9, 561],⟨areaIndex (0,1,3),true,(414289/1000000)⟩⟩, .regular ⟨.polynomial 26,[578, 36, 7],⟨areaIndex (0,3,5),true,(16171/40000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(16171/40000)⟩, ⟨areaIndex (0,1,3),true,(414289/1000000)⟩, ⟨areaIndex (2,3,7),true,(52229/500000)⟩,
   ⟨areaIndex (0,2,8),true,(125983/1000000)⟩, ⟨areaIndex (0,2,7),true,(167427/1000000)⟩, ⟨areaIndex (1,7,9),true,(29891/250000)⟩,
   ⟨areaIndex (1,7,8),true,(21977/200000)⟩, ⟨areaIndex (5,8,9),true,(20269/125000)⟩, ⟨areaIndex (3,5,8),true,(9107/50000)⟩,
   ⟨areaIndex (4,7,9),true,(35089/200000)⟩, ⟨areaIndex (0,8,9),true,(49927/500000)⟩, ⟨areaIndex (0,3,7),true,(129479/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 27,[37, 10, 7],⟨areaIndex (0,5,9),true,(391141/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 559, 546],⟨areaIndex (1,2,4),true,(321649/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[565, 8, 46],⟨areaIndex (1,3,8),true,(65527/200000)⟩⟩, .regular ⟨.polynomial 29,[20, 9, 533],⟨areaIndex (1,5,7),true,(15851/50000)⟩⟩,
   .regular ⟨.polynomial 63,[6, 545, 48],⟨areaIndex (2,3,8),true,(10069/31250)⟩⟩, .support 69 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [3, 51] ⟨areaIndex (1,2,5),true,(139627/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[530, 103, 575, 10, 6, 33, 21],⟨areaIndex (3,5,7),true,(31637/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[531, 104, 576, 11, 586, 2, 41],⟨areaIndex (3,7,8),true,(31189/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[532, 105, 577, 12, 7, 34],⟨areaIndex (5,7,9),true,(17871/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[532, 17, 46, 588, 578, 544, 0],⟨areaIndex (7,8,9),true,(102071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[531, 45, 568, 7, 39, 570],⟨areaIndex (1,5,8),true,(57071/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[532, 46, 569, 8, 530, 549],⟨areaIndex (4,8,9),false,(463859/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(463859/1000000)⟩, ⟨areaIndex (1,5,8),true,(57071/500000)⟩, ⟨areaIndex (7,8,9),true,(102071/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(17871/100000)⟩, ⟨areaIndex (3,7,8),true,(31189/250000)⟩, ⟨areaIndex (3,5,7),true,(31637/125000)⟩,
   ⟨areaIndex (1,2,5),true,(139627/1000000)⟩, ⟨areaIndex (2,3,8),true,(10069/31250)⟩, ⟨areaIndex (1,5,7),true,(15851/50000)⟩,
   ⟨areaIndex (1,3,8),true,(65527/200000)⟩, ⟨areaIndex (1,2,4),true,(321649/1000000)⟩, ⟨areaIndex (0,5,9),true,(391141/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[532, 5, 8, 575, 533, 572],⟨areaIndex (1,4,7),false,(571683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[533, 6, 9, 576, 533],⟨areaIndex (1,5,7),false,(322031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 545, 20, 572, 596, 591, 38],⟨areaIndex (0,5,8),true,(8071/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[1, 545, 21, 4, 45, 555, 47],⟨areaIndex (3,4,8),true,(207359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[2, 546, 22, 5, 44, 30, 25],⟨areaIndex (4,8,9),true,(101639/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[38, 7, 22, 23, 47, 1, 555],⟨areaIndex (3,4,7),true,(223693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[500, 11, 562, 20, 601, 19, 600],⟨areaIndex (0,1,7),true,(19183/100000)⟩⟩, .regular ⟨.polynomial 35,[11, 550],⟨areaIndex (1,3,4),true,(362303/500000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 550],⟨areaIndex (1,3,5),true,(362303/500000)⟩⟩, .regular ⟨.polynomial 37,[552, 11],⟨areaIndex (1,4,9),true,(701921/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[552, 12],⟨areaIndex (1,5,9),true,(701921/1000000)⟩⟩, .regular ⟨.polynomial 38,[15, 553],⟨areaIndex (2,3,5),true,(362303/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(362303/500000)⟩, ⟨areaIndex (1,5,9),true,(701921/1000000)⟩, ⟨areaIndex (1,4,9),true,(701921/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(362303/500000)⟩, ⟨areaIndex (1,3,4),true,(362303/500000)⟩, ⟨areaIndex (0,1,7),true,(19183/100000)⟩,
   ⟨areaIndex (3,4,7),true,(223693/1000000)⟩, ⟨areaIndex (4,8,9),true,(101639/500000)⟩, ⟨areaIndex (3,4,8),true,(207359/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(8071/62500)⟩, ⟨areaIndex (1,5,7),false,(322031/500000)⟩, ⟨areaIndex (1,4,7),false,(571683/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 39,[554, 14],⟨areaIndex (2,5,9),true,(701921/1000000)⟩⟩, .regular ⟨.polynomial 41,[6, 594, 30],⟨areaIndex (0,1,9),true,(202197/500000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 596, 556],⟨areaIndex (0,5,7),true,(4924/15625)⟩⟩, .regular ⟨.polynomial 46,[12, 37, 34],⟨areaIndex (0,5,9),true,(195571/500000)⟩⟩,
   .regular ⟨.polynomial 48,[591, 34, 20],⟨areaIndex (1,3,8),true,(327641/1000000)⟩⟩, .regular ⟨.polynomial 64,[548, 587, 12],⟨areaIndex (1,8,9),false,(9342/15625)⟩⟩,
   .regular ⟨.polynomial 65,[36, 35, 20],⟨areaIndex (1,8,9),true,(1036/3125)⟩⟩, .regular ⟨.polynomial 49,[572, 128, 21],⟨areaIndex (2,8,9),true,(345263/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[30, 48, 598, 12, 551],⟨areaIndex (1,2,3),true,(114287/1000000)⟩⟩, .regular ⟨.polynomial 3,[12, 591, 4, 593, 554],⟨areaIndex (1,5,8),true,(3567/31250)⟩⟩,
   .regular ⟨.polynomial 53,[1, 572, 14, 582, 514],⟨areaIndex (1,3,9),true,(54103/500000)⟩⟩, .regular ⟨.polynomial 66,[593, 3, 4, 580, 23],⟨areaIndex (1,2,8),true,(135689/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(135689/1000000)⟩, ⟨areaIndex (1,3,9),true,(54103/500000)⟩, ⟨areaIndex (1,5,8),true,(3567/31250)⟩,
   ⟨areaIndex (1,2,3),true,(114287/1000000)⟩, ⟨areaIndex (2,8,9),true,(345263/1000000)⟩, ⟨areaIndex (1,8,9),true,(1036/3125)⟩,
   ⟨areaIndex (1,8,9),false,(9342/15625)⟩, ⟨areaIndex (1,3,8),true,(327641/1000000)⟩, ⟨areaIndex (0,5,9),true,(195571/500000)⟩,
   ⟨areaIndex (0,5,7),true,(4924/15625)⟩, ⟨areaIndex (0,1,9),true,(202197/500000)⟩, ⟨areaIndex (2,5,9),true,(701921/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 56,[51, 39, 11, 615, 584, 21, 518],⟨areaIndex (0,8,9),true,(99861/1000000)⟩⟩, .regular ⟨.polynomial 15,[30, 595, 567, 17, 29, 597, 24],⟨areaIndex (3,5,8),true,(36429/200000)⟩⟩,
   .regular ⟨.polynomial 16,[568, 16, 28, 598, 29, 596, 25],⟨areaIndex (5,8,9),true,(32431/200000)⟩⟩, .regular ⟨.polynomial 58,[602, 584, 31, 37, 10, 585, 519],⟨areaIndex (1,7,8),true,(13739/125000)⟩⟩,
   .regular ⟨.polynomial 19,[603, 15, 575, 34, 5, 584, 522],⟨areaIndex (1,7,9),true,(119573/1000000)⟩⟩, .regular ⟨.polynomial 59,[623, 138, 13, 608, 15, 585, 559],⟨areaIndex (0,2,7),true,(83721/500000)⟩⟩,
   .regular ⟨.polynomial 26,[621, 27, 4],⟨areaIndex (0,3,5),true,(404281/1000000)⟩⟩, .regular ⟨.polynomial 27,[28, 6, 4],⟨areaIndex (0,5,9),true,(24447/62500)⟩⟩,
   .regular ⟨.polynomial 28,[8, 602, 589],⟨areaIndex (1,2,4),true,(321689/1000000)⟩⟩, .regular ⟨.polynomial 61,[608, 5, 37],⟨areaIndex (1,3,8),true,(81917/250000)⟩⟩,
   .regular ⟨.polynomial 74,[604, 6, 577],⟨areaIndex (1,4,7),true,(36989/125000)⟩⟩, .regular ⟨.polynomial 29,[13, 7, 577],⟨areaIndex (1,5,7),true,(4954/15625)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(4954/15625)⟩, ⟨areaIndex (1,4,7),true,(36989/125000)⟩, ⟨areaIndex (1,3,8),true,(81917/250000)⟩,
   ⟨areaIndex (1,2,4),true,(321689/1000000)⟩, ⟨areaIndex (0,5,9),true,(24447/62500)⟩, ⟨areaIndex (0,3,5),true,(404281/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(83721/500000)⟩, ⟨areaIndex (1,7,9),true,(119573/1000000)⟩, ⟨areaIndex (1,7,8),true,(13739/125000)⟩,
   ⟨areaIndex (5,8,9),true,(32431/200000)⟩, ⟨areaIndex (3,5,8),true,(36429/200000)⟩, ⟨areaIndex (0,8,9),true,(99861/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[572, 145, 617, 6, 5, 24, 63],⟨areaIndex (3,5,7),true,(126549/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[573, 146, 618, 7, 5, 24],⟨areaIndex (5,7,9),true,(22339/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[571, 34, 608, 4, 29, 610],⟨areaIndex (1,5,8),true,(114147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[571, 2, 3, 614, 571],⟨areaIndex (1,5,7),false,(32203/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[0, 582, 12, 1, 32, 592, 34],⟨areaIndex (3,4,8),true,(51841/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[23, 43, 12, 13, 33, 0, 591],⟨areaIndex (3,4,7),true,(223699/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(223699/1000000)⟩, ⟨areaIndex (3,4,8),true,(51841/250000)⟩, ⟨areaIndex (1,5,7),false,(32203/50000)⟩,
   ⟨areaIndex (1,5,8),true,(114147/1000000)⟩, ⟨areaIndex (5,7,9),true,(22339/125000)⟩, ⟨areaIndex (3,5,7),true,(126549/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(404281/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(4924/15625)⟩, ⟨areaIndex (0,5,8),true,(8071/62500)⟩, ⟨areaIndex (0,5,9),true,(24447/62500)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(321689/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(362303/500000)⟩, ⟨areaIndex (1,3,9),true,(54103/500000)⟩,
   ⟨areaIndex (1,4,7),true,(36989/125000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(701921/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(701921/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(701921/1000000)⟩, ⟨areaIndex (3,4,7),true,(223699/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(126549/500000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(22339/125000)⟩, ⟨areaIndex (5,8,9),true,(32431/200000)⟩]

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
  have hsub : exported.all (state47.contains) = true := by decide +kernel
  intro e he
  exact hb48 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmppmStage0
