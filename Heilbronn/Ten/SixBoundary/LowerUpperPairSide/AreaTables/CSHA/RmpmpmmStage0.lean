module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmmStage0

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
   Bracket.fact (2,4,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,9),false,(65154706367/78500000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(434706281/500000000)⟩, ⟨areaIndex (1,5,9),false,(76497038633/78500000000)⟩, ⟨areaIndex (1,4,9),false,(447083/500000)⟩,
   ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩, ⟨areaIndex (1,3,4),false,(447083/500000)⟩, ⟨areaIndex (0,5,9),false,(878701/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(10909519949/12500000000)⟩, ⟨areaIndex (0,3,4),false,(423754219673/500000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,4),false,(195897724493/250000000000)⟩, ⟨areaIndex (0,1,3),false,(204024386513/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(52917/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(52917/500000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(23697425697/125000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(52917/500000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (195897724493/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (23697425697/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,5,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,4,5,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,2,7,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,2,4,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 2 4 5 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 3 2 4 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 4 5 7 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 3 4 5 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 3 4 7 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 3 5 7 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 4 0 1 3 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 4 0 3 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 4 1 3 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 4 1 5 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 4 5 7 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 3 4 2 5 8 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 4 2 7 8 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 7 1 2 4 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 5 7 2 4 8 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 8 2 3 4 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 5 9 1 2 4 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 8 2 3 4 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 8 9 2 3 4 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,1,3,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,4,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (1,4,8,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,5,7,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,3,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,5,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,7,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (0,1,3) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,3,4) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,5,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,5,7) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (2,3,5) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,5,7) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (2,8,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨7,1,5,8,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 0 8 1 2 4 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 1 7 2 3 5 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 2 4 3 5 7 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 7 0 1 3 4

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 2 8 1 4 5 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 3 5 1 2 4 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 5 7 0 2 4 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 7 8 2 3 4 5

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,2,3,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,7,8,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (2,3,5,7)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (2,4,7,8)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (2,4,7,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def terms69 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation70 : Relation := .fan (0,3,5) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨8,1,5,7,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 4 8 0 2 3 5

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (1,5,7,8)

def clause75 : Clause := [(relation75.index facts false).getD []]

def terms76 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause76 : Clause := [(terms76.index facts).getD []]

theorem clause76_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause76).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms76 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms76,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms77 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause77 : Clause := [(terms77.index facts).getD []]

theorem clause77_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause77).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms77 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms77,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms78 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause78 : Clause := [(terms78.index facts).getD []]

theorem clause78_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause78).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms78 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms78,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation79 : Relation := .fan (1,3,5) 7

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 4 8 1 2 3 5

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (0,1,4,5)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .fan (2,5,9) 8

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (2,5,7,9)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 8 9 2 3 5 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (2,4,8,9)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .affine (1,4,7,9)

def clause93 : Clause := [(relation93.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   clause69_holds S hs,
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   clause76_holds S hs,
   clause77_holds S hs,
   clause78_holds S hs,
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 51, 28],⟨areaIndex (1,4,7),false,(354083/500000)⟩⟩, .regular ⟨.polynomial 1,[4, 36, 28],⟨areaIndex (2,3,8),false,(683413/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 33, 20],⟨areaIndex (2,4,7),false,(643997/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 38, 20],⟨areaIndex (2,8,9),false,(643997/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 35, 19],⟨areaIndex (2,5,7),false,(144863/200000)⟩⟩, .regular ⟨.polynomial 5,[76, 39, 72, 59, 16],⟨areaIndex (1,2,4),true,(29601/250000)⟩⟩,
   .regular ⟨.polynomial 6,[77, 39, 72, 60, 17],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 7,[47, 41, 45, 43, 10],⟨areaIndex (2,7,9),true,(1301/12500)⟩⟩,
   .regular ⟨.polynomial 8,[45, 38, 43, 41, 9],⟨areaIndex (2,5,8),true,(113337/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 27, 43, 28, 6],⟨areaIndex (4,8,9),true,(113651/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[78, 43, 69, 3, 14],⟨areaIndex (0,2,5),true,(48213/500000)⟩⟩, .regular ⟨.polynomial 11,[2, 26, 44, 27, 6],⟨areaIndex (5,8,9),true,(103659/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(103659/1000000)⟩, ⟨areaIndex (0,2,5),true,(48213/500000)⟩, ⟨areaIndex (4,8,9),true,(113651/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(113337/1000000)⟩, ⟨areaIndex (2,7,9),true,(1301/12500)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩,
   ⟨areaIndex (1,2,4),true,(29601/250000)⟩, ⟨areaIndex (2,5,7),false,(144863/200000)⟩, ⟨areaIndex (2,8,9),false,(643997/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(643997/1000000)⟩, ⟨areaIndex (2,3,8),false,(683413/1000000)⟩, ⟨areaIndex (1,4,7),false,(354083/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 26, 4, 2, 8],⟨areaIndex (4,7,9),true,(29647/250000)⟩⟩, .regular ⟨.polynomial 13,[46, 27, 5, 1, 9],⟨areaIndex (5,7,9),true,(116973/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 64, 35, 71, 49, 66, 21],⟨areaIndex (2,5,8),true,(28719/250000)⟩⟩, .regular ⟨.polynomial 15,[51, 64, 2, 72, 49, 66, 22],⟨areaIndex (2,7,9),true,(113533/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[32, 62, 30, 64, 2, 63, 15],⟨areaIndex (5,8,9),true,(120399/1000000)⟩⟩, .regular ⟨.polynomial 17,[38, 55, 0, 59, 37, 56, 19],⟨areaIndex (4,8,9),true,(122387/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[37, 56, 32, 60, 0, 58, 16],⟨areaIndex (4,7,9),true,(99/800)⟩⟩, .regular ⟨.polynomial 19,[35, 57, 33, 60, 2, 59, 17],⟨areaIndex (5,7,9),true,(3087/25000)⟩⟩,
   .regular ⟨.polynomial 20,[90, 56, 71, 87, 85, 14, 23],⟨areaIndex (0,1,7),true,(122477/1000000)⟩⟩, .regular ⟨.polynomial 21,[85, 55, 44, 88, 84, 56, 24],⟨areaIndex (0,8,9),true,(104463/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[73, 56, 46, 16, 71, 58, 25],⟨areaIndex (1,7,9),true,(58373/500000)⟩⟩, .regular ⟨.polynomial 23,[6, 17, 66, 60, 68, 58, 24],⟨areaIndex (1,5,8),true,(130513/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(130513/1000000)⟩, ⟨areaIndex (1,7,9),true,(58373/500000)⟩, ⟨areaIndex (0,8,9),true,(104463/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(122477/1000000)⟩, ⟨areaIndex (5,7,9),true,(3087/25000)⟩, ⟨areaIndex (4,7,9),true,(99/800)⟩,
   ⟨areaIndex (4,8,9),true,(122387/1000000)⟩, ⟨areaIndex (5,8,9),true,(120399/1000000)⟩, ⟨areaIndex (2,7,9),true,(113533/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(28719/250000)⟩, ⟨areaIndex (5,7,9),true,(116973/1000000)⟩, ⟨areaIndex (4,7,9),true,(29647/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[40, 58, 38, 61, 4, 59, 21],⟨areaIndex (5,8,9),true,(16667/125000)⟩⟩, .regular ⟨.polynomial 25,[10, 51, 0, 67, 55, 54, 25],⟨areaIndex (3,4,8),true,(141891/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[58, 52, 40, 68, 10, 0, 22],⟨areaIndex (3,4,7),true,(27733/200000)⟩⟩, .regular ⟨.polynomial 27,[21, 51, 61, 78, 81, 0, 32],⟨areaIndex (2,3,7),true,(49459/500000)⟩⟩,
   .regular ⟨.polynomial 28,[63, 8, 58, 50, 62, 44, 23],⟨areaIndex (4,8,9),true,(8799/62500)⟩⟩, .regular ⟨.polynomial 29,[71, 4, 55, 14, 67, 50, 30],⟨areaIndex (3,5,8),true,(6739/50000)⟩⟩,
   .regular ⟨.polynomial 30,[24, 5, 65, 75, 85, 50, 30],⟨areaIndex (1,4,8),true,(6109/62500)⟩⟩, .regular ⟨.polynomial 31,[73, 45, 57, 63, 69, 50, 32],⟨areaIndex (3,7,8),true,(49301/500000)⟩⟩,
   .regular ⟨.polynomial 32,[74, 46, 68, 55, 4, 3, 28],⟨areaIndex (3,4,7),true,(32427/200000)⟩⟩, .regular ⟨.polynomial 33,[12, 98, 84],⟨areaIndex (0,1,3),true,(308477/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 78, 53],⟨areaIndex (1,4,7),true,(8867/31250)⟩⟩, .regular ⟨.polynomial 35,[4, 40, 6],⟨areaIndex (1,8,9),false,(327819/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(327819/500000)⟩, ⟨areaIndex (1,4,7),true,(8867/31250)⟩, ⟨areaIndex (0,1,3),true,(308477/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(32427/200000)⟩, ⟨areaIndex (3,7,8),true,(49301/500000)⟩, ⟨areaIndex (1,4,8),true,(6109/62500)⟩,
   ⟨areaIndex (3,5,8),true,(6739/50000)⟩, ⟨areaIndex (4,8,9),true,(8799/62500)⟩, ⟨areaIndex (2,3,7),true,(49459/500000)⟩,
   ⟨areaIndex (3,4,7),true,(27733/200000)⟩, ⟨areaIndex (3,4,8),true,(141891/1000000)⟩, ⟨areaIndex (5,8,9),true,(16667/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[40, 13, 16],⟨areaIndex (1,5,7),false,(734259/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 69, 5],⟨areaIndex (2,3,8),true,(7263/25000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 70, 54],⟨areaIndex (2,5,7),true,(75219/250000)⟩⟩, .regular ⟨.polynomial 39,[71, 23, 53],⟨areaIndex (2,8,9),true,(299533/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[69],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 41,[83],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[55, 93, 107, 21, 54, 52],⟨areaIndex (0,4,7),false,(371823/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[0, 62, 101, 104, 114, 37, 99],⟨areaIndex (1,2,8),true,(96177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[51, 11, 9, 95, 98, 82, 78],⟨areaIndex (2,7,9),true,(38877/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[8, 61, 89, 21, 98, 74, 12],⟨areaIndex (3,4,8),true,(18141/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[9, 62, 90, 22, 92, 66, 27],⟨areaIndex (4,8,9),true,(174587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[11, 61, 24, 91, 100, 1, 73],⟨areaIndex (3,4,7),true,(24249/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(24249/125000)⟩, ⟨areaIndex (4,8,9),true,(174587/1000000)⟩, ⟨areaIndex (3,4,8),true,(18141/100000)⟩,
   ⟨areaIndex (2,7,9),true,(38877/250000)⟩, ⟨areaIndex (1,2,8),true,(96177/1000000)⟩, ⟨areaIndex (0,4,7),false,(371823/500000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,8,9),true,(299533/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(75219/250000)⟩, ⟨areaIndex (2,3,8),true,(7263/25000)⟩, ⟨areaIndex (1,5,7),false,(734259/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[12, 62, 25, 92, 100, 18, 73],⟨areaIndex (3,5,7),true,(185689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[13, 63, 26, 93, 95, 2],⟨areaIndex (4,7,9),true,(129529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[53, 2, 86, 22, 53],⟨areaIndex (2,4,7),false,(576503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[54, 5, 86, 13, 122, 17, 120],⟨areaIndex (0,1,8),true,(120337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[55, 6, 87, 14, 55],⟨areaIndex (2,3,8),false,(595003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 4, 14, 25, 124, 19, 121],⟨areaIndex (0,1,7),true,(164479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[13, 5, 15, 26, 13],⟨areaIndex (2,5,7),false,(622393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[2, 23, 87, 27, 92, 84, 76],⟨areaIndex (4,5,7),true,(47563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[5, 75, 88, 91, 45, 118, 116],⟨areaIndex (0,5,8),true,(123557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[58, 7, 12, 93, 57, 77],⟨areaIndex (5,7,9),false,(26021/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[59, 11, 18, 93, 51, 106, 103],⟨areaIndex (1,5,8),true,(171541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[60, 12, 19, 94, 113, 64],⟨areaIndex (1,8,9),false,(586329/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(586329/1000000)⟩, ⟨areaIndex (1,5,8),true,(171541/1000000)⟩, ⟨areaIndex (5,7,9),false,(26021/62500)⟩,
   ⟨areaIndex (0,5,8),true,(123557/1000000)⟩, ⟨areaIndex (4,5,7),true,(47563/500000)⟩, ⟨areaIndex (2,5,7),false,(622393/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(164479/1000000)⟩, ⟨areaIndex (2,3,8),false,(595003/1000000)⟩, ⟨areaIndex (0,1,8),true,(120337/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(576503/1000000)⟩, ⟨areaIndex (4,7,9),true,(129529/1000000)⟩, ⟨areaIndex (3,5,7),true,(185689/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,2,5, true⟩,[61, 13, 20, 95, 97, 93],⟨areaIndex (2,5,8),true,(23191/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[62, 14, 21, 96, 62],⟨areaIndex (2,8,9),false,(56241/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 78, 94, 1, 104, 91, 14],⟨areaIndex (3,4,8),true,(100809/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 79, 95, 2, 104, 14],⟨areaIndex (3,5,8),true,(69147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[9, 80, 96, 3, 98, 84, 14],⟨areaIndex (4,8,9),true,(23701/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[3, 79, 20, 97, 107, 2, 91],⟨areaIndex (3,4,7),true,(111207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[4, 80, 21, 98, 107, 2, 91],⟨areaIndex (3,5,7),true,(40981/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[5, 81, 22, 99, 101, 2],⟨areaIndex (4,7,9),true,(83593/500000)⟩⟩,
   .regular ⟨.polynomial 42,[36, 84],⟨areaIndex (1,3,5),true,(174613/250000)⟩⟩, .regular ⟨.polynomial 43,[37, 88],⟨areaIndex (2,3,4),true,(174613/250000)⟩⟩,
   .regular ⟨.polynomial 44,[38, 86],⟨areaIndex (2,3,5),true,(174613/250000)⟩⟩, .regular ⟨.polynomial 45,[17, 136, 122],⟨areaIndex (0,1,3),true,(350479/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(350479/1000000)⟩, ⟨areaIndex (2,3,5),true,(174613/250000)⟩, ⟨areaIndex (2,3,4),true,(174613/250000)⟩,
   ⟨areaIndex (1,3,5),true,(174613/250000)⟩, ⟨areaIndex (4,7,9),true,(83593/500000)⟩, ⟨areaIndex (3,5,7),true,(40981/200000)⟩,
   ⟨areaIndex (3,4,7),true,(111207/500000)⟩, ⟨areaIndex (4,8,9),true,(23701/125000)⟩, ⟨areaIndex (3,5,8),true,(69147/500000)⟩,
   ⟨areaIndex (3,4,8),true,(100809/500000)⟩, ⟨areaIndex (2,8,9),false,(56241/100000)⟩, ⟨areaIndex (2,5,8),true,(23191/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[136, 133, 9],⟨areaIndex (0,3,4),true,(193809/500000)⟩⟩, .regular ⟨.polynomial 47,[16, 131, 89],⟨areaIndex (0,5,7),true,(309557/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 118, 90],⟨areaIndex (1,5,7),true,(357541/1000000)⟩⟩, .regular ⟨.polynomial 49,[34, 47, 8],⟨areaIndex (2,5,7),false,(603177/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[77, 31, 8],⟨areaIndex (2,4,7),false,(507303/1000000)⟩⟩, .regular ⟨.polynomial 3,[78, 112, 12],⟨areaIndex (2,8,9),false,(547389/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 110, 94],⟨areaIndex (2,5,7),true,(60391/200000)⟩⟩, .regular ⟨.polynomial 51,[111, 34, 93],⟨areaIndex (2,8,9),true,(85377/250000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 35, 94],⟨areaIndex (2,7,8),false,(298881/1000000)⟩⟩, .regular ⟨.polynomial 6,[152, 114, 70, 135, 92],⟨areaIndex (1,2,5),true,(105921/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[119, 2, 117, 115, 83],⟨areaIndex (2,5,8),true,(121307/1000000)⟩⟩, .regular ⟨.polynomial 52,[90, 41, 77, 112, 13],⟨areaIndex (1,4,5),false,(375979/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(375979/1000000)⟩, ⟨areaIndex (2,5,8),true,(121307/1000000)⟩, ⟨areaIndex (1,2,5),true,(105921/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(298881/1000000)⟩, ⟨areaIndex (2,8,9),true,(85377/250000)⟩, ⟨areaIndex (2,5,7),true,(60391/200000)⟩,
   ⟨areaIndex (2,8,9),false,(547389/1000000)⟩, ⟨areaIndex (2,4,7),false,(507303/1000000)⟩, ⟨areaIndex (2,5,7),false,(603177/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(357541/1000000)⟩, ⟨areaIndex (0,5,7),true,(309557/1000000)⟩, ⟨areaIndex (0,3,4),true,(193809/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[9, 98, 61, 100, 26],⟨areaIndex (1,7,8),true,(13243/125000)⟩⟩, .regular ⟨.polynomial 54,[6, 99, 40, 101, 27],⟨areaIndex (2,7,8),true,(51093/500000)⟩⟩,
   .regular ⟨.polynomial 55,[3, 100, 6, 102, 5],⟨areaIndex (5,8,9),true,(144009/1000000)⟩⟩, .regular ⟨.polynomial 12,[121, 101, 42, 22, 9],⟨areaIndex (4,7,9),true,(85887/500000)⟩⟩,
   .regular ⟨.polynomial 13,[121, 102, 43, 1, 10],⟨areaIndex (5,7,9),true,(7941/50000)⟩⟩, .regular ⟨.polynomial 56,[83, 67, 123, 37, 143, 150, 94],⟨areaIndex (0,2,8),true,(14613/125000)⟩⟩,
   .regular ⟨.polynomial 57,[115, 146, 123, 141, 128, 15, 49],⟨areaIndex (1,7,9),true,(29339/250000)⟩⟩, .regular ⟨.polynomial 58,[24, 126, 107, 21, 59, 128, 14],⟨areaIndex (3,5,8),true,(2909/15625)⟩⟩,
   .regular ⟨.polynomial 24,[108, 126, 106, 129, 3, 127, 15],⟨areaIndex (5,8,9),true,(87871/500000)⟩⟩, .regular ⟨.polynomial 59,[21, 129, 20, 149, 162, 65, 100],⟨areaIndex (0,2,7),true,(8069/50000)⟩⟩,
   .regular ⟨.polynomial 60,[142, 14, 114, 50, 139, 129, 99],⟨areaIndex (2,5,8),true,(24521/200000)⟩⟩, .regular ⟨.polynomial 61,[89, 3, 130, 26, 51, 124, 54],⟨areaIndex (1,4,8),true,(52891/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(52891/500000)⟩, ⟨areaIndex (2,5,8),true,(24521/200000)⟩, ⟨areaIndex (0,2,7),true,(8069/50000)⟩,
   ⟨areaIndex (5,8,9),true,(87871/500000)⟩, ⟨areaIndex (3,5,8),true,(2909/15625)⟩, ⟨areaIndex (1,7,9),true,(29339/250000)⟩,
   ⟨areaIndex (0,2,8),true,(14613/125000)⟩, ⟨areaIndex (5,7,9),true,(7941/50000)⟩, ⟨areaIndex (4,7,9),true,(85887/500000)⟩,
   ⟨areaIndex (5,8,9),true,(144009/1000000)⟩, ⟨areaIndex (2,7,8),true,(51093/500000)⟩, ⟨areaIndex (1,7,8),true,(13243/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[90, 120, 130, 147, 150, 30, 101],⟨areaIndex (2,3,7),true,(26907/250000)⟩⟩, .regular ⟨.polynomial 62,[164, 113, 132, 23, 7, 41, 21],⟨areaIndex (0,4,8),true,(19079/200000)⟩⟩,
   .regular ⟨.polynomial 63,[28, 114, 127, 12, 135, 66, 57],⟨areaIndex (4,7,8),true,(93599/1000000)⟩⟩, .regular ⟨.polynomial 31,[29, 113, 125, 13, 137, 0, 100],⟨areaIndex (3,7,8),true,(50099/500000)⟩⟩,
   .regular ⟨.polynomial 64,[6, 165, 3],⟨areaIndex (0,2,3),true,(45251/125000)⟩⟩, .regular ⟨.polynomial 34,[5, 16, 2],⟨areaIndex (1,4,7),true,(12213/40000)⟩⟩,
   .regular ⟨.polynomial 65,[17, 11, 116],⟨areaIndex (1,8,9),true,(3163/10000)⟩⟩, .regular ⟨.polynomial 66,[62, 6, 36],⟨areaIndex (2,5,7),false,(594467/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[139, 18, 5],⟨areaIndex (2,4,7),true,(57757/200000)⟩⟩, .regular ⟨.polynomial 68,[106, 60, 17],⟨areaIndex (2,4,7),false,(100543/200000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 20, 122],⟨areaIndex (2,5,7),true,(317791/1000000)⟩⟩, .regular ⟨.polynomial 39,[21, 62, 121],⟨areaIndex (2,8,9),true,(175347/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(175347/500000)⟩, ⟨areaIndex (2,5,7),true,(317791/1000000)⟩, ⟨areaIndex (2,4,7),false,(100543/200000)⟩,
   ⟨areaIndex (2,4,7),true,(57757/200000)⟩, ⟨areaIndex (2,5,7),false,(594467/1000000)⟩, ⟨areaIndex (1,8,9),true,(3163/10000)⟩,
   ⟨areaIndex (1,4,7),true,(12213/40000)⟩, ⟨areaIndex (0,2,3),true,(45251/125000)⟩, ⟨areaIndex (3,7,8),true,(50099/500000)⟩,
   ⟨areaIndex (4,7,8),true,(93599/1000000)⟩, ⟨areaIndex (0,4,8),true,(19079/200000)⟩, ⟨areaIndex (2,3,7),true,(26907/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 69 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [34, 4] ⟨areaIndex (0,2,5),true,(16209/125000)⟩, .regular ⟨.polynomial 41,[39],⟨areaIndex (2,4,5),false,(75387/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, false⟩,[117, 44, 8, 161, 116, 26],⟨areaIndex (1,5,7),false,(169997/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[0, 127, 26, 52, 157, 131, 23],⟨areaIndex (4,8,9),true,(195069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[52, 126, 21, 27, 43, 20, 137],⟨areaIndex (3,5,7),true,(103841/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[72, 0, 6, 16, 184, 41, 181],⟨areaIndex (0,1,7),true,(91607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[73, 1, 7, 17, 73],⟨areaIndex (2,5,7),false,(59169/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[9, 16, 29, 150, 6, 177, 41],⟨areaIndex (0,5,8),true,(139889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[117, 4, 8, 151, 34, 164, 161],⟨areaIndex (1,5,8),true,(171757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[118, 5, 9, 152, 118],⟨areaIndex (2,8,9),false,(67741/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,9, false⟩,[119, 6, 10, 153, 119],⟨areaIndex (4,8,9),false,(386303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,5,9, false⟩,[120, 7, 11, 154, 119, 139],⟨areaIndex (5,8,9),false,(38439/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(38439/100000)⟩, ⟨areaIndex (4,8,9),false,(386303/1000000)⟩, ⟨areaIndex (2,8,9),false,(67741/125000)⟩,
   ⟨areaIndex (1,5,8),true,(171757/1000000)⟩, ⟨areaIndex (0,5,8),true,(139889/1000000)⟩, ⟨areaIndex (2,5,7),false,(59169/100000)⟩,
   ⟨areaIndex (0,1,7),true,(91607/500000)⟩, ⟨areaIndex (3,5,7),true,(103841/500000)⟩, ⟨areaIndex (4,8,9),true,(195069/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(169997/250000)⟩, ⟨areaIndex (2,4,5),false,(75387/250000)⟩, ⟨areaIndex (0,2,5),true,(16209/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 136, 34, 25, 50, 149, 54],⟨areaIndex (3,4,8),true,(214979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[6, 137, 35, 26, 155, 141, 33],⟨areaIndex (4,8,9),true,(101893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[4, 136, 77, 36, 52, 1, 148],⟨areaIndex (3,4,7),true,(231903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[5, 137, 78, 37, 52, 31, 148],⟨areaIndex (3,5,7),true,(111819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[6, 138, 79, 38, 158, 2],⟨areaIndex (4,7,9),true,(88787/500000)⟩⟩, .regular ⟨.polynomial 43,[25, 26],⟨areaIndex (2,3,4),true,(700647/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[26, 142],⟨areaIndex (2,3,5),true,(43753/62500)⟩⟩, .regular ⟨.polynomial 45,[13, 192, 178],⟨areaIndex (0,1,3),true,(184607/500000)⟩⟩,
   .regular ⟨.polynomial 46,[192, 30, 7],⟨areaIndex (0,3,4),true,(201687/500000)⟩⟩, .regular ⟨.polynomial 70,[193, 13, 37],⟨areaIndex (0,3,5),true,(83813/200000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 188, 146],⟨areaIndex (0,5,7),true,(325889/1000000)⟩⟩, .regular ⟨.polynomial 48,[14, 46, 147],⟨areaIndex (1,5,7),true,(370701/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(370701/1000000)⟩, ⟨areaIndex (0,5,7),true,(325889/1000000)⟩, ⟨areaIndex (0,3,5),true,(83813/200000)⟩,
   ⟨areaIndex (0,3,4),true,(201687/500000)⟩, ⟨areaIndex (0,1,3),true,(184607/500000)⟩, ⟨areaIndex (2,3,5),true,(43753/62500)⟩,
   ⟨areaIndex (2,3,4),true,(700647/1000000)⟩, ⟨areaIndex (4,7,9),true,(88787/500000)⟩, ⟨areaIndex (3,5,7),true,(111819/500000)⟩,
   ⟨areaIndex (3,4,7),true,(231903/1000000)⟩, ⟨areaIndex (4,8,9),true,(101893/500000)⟩, ⟨areaIndex (3,4,8),true,(214979/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 2,[133, 87, 7],⟨areaIndex (2,4,7),false,(99383/200000)⟩⟩, .regular ⟨.polynomial 3,[134, 168, 11],⟨areaIndex (2,8,9),false,(533211/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[205, 167, 25, 188, 145],⟨areaIndex (1,2,5),true,(13797/125000)⟩⟩, .regular ⟨.polynomial 71,[145, 25, 202, 164, 9],⟨areaIndex (0,4,5),false,(42449/125000)⟩⟩,
   .regular ⟨.polynomial 72,[19, 150, 33, 152, 16],⟨areaIndex (1,7,8),true,(118081/1000000)⟩⟩, .regular ⟨.polynomial 73,[172, 44, 29, 158, 18],⟨areaIndex (2,5,8),true,(7921/62500)⟩⟩,
   .regular ⟨.polynomial 55,[0, 152, 30, 154, 18],⟨areaIndex (2,7,8),true,(11551/100000)⟩⟩, .regular ⟨.polynomial 12,[173, 153, 94, 17, 5],⟨areaIndex (4,7,9),true,(180477/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[173, 154, 95, 47, 6],⟨areaIndex (5,7,9),true,(86149/500000)⟩⟩, .regular ⟨.polynomial 57,[166, 197, 174, 192, 179, 9, 100],⟨areaIndex (1,7,9),true,(23741/200000)⟩⟩,
   .regular ⟨.polynomial 58,[18, 177, 158, 16, 42, 179, 9],⟨areaIndex (3,5,8),true,(48581/250000)⟩⟩, .regular ⟨.polynomial 24,[159, 177, 157, 180, 2, 178, 10],⟨areaIndex (5,8,9),true,(181939/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(181939/1000000)⟩, ⟨areaIndex (3,5,8),true,(48581/250000)⟩, ⟨areaIndex (1,7,9),true,(23741/200000)⟩,
   ⟨areaIndex (5,7,9),true,(86149/500000)⟩, ⟨areaIndex (4,7,9),true,(180477/1000000)⟩, ⟨areaIndex (2,7,8),true,(11551/100000)⟩,
   ⟨areaIndex (2,5,8),true,(7921/62500)⟩, ⟨areaIndex (1,7,8),true,(118081/1000000)⟩, ⟨areaIndex (0,4,5),false,(42449/125000)⟩,
   ⟨areaIndex (1,2,5),true,(13797/125000)⟩, ⟨areaIndex (2,8,9),false,(533211/1000000)⟩, ⟨areaIndex (2,4,7),false,(99383/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 59,[16, 39, 15, 200, 213, 47, 151],⟨areaIndex (0,2,7),true,(10871/62500)⟩⟩, .regular ⟨.polynomial 27,[139, 169, 179, 196, 199, 22, 150],⟨areaIndex (2,3,7),true,(21723/200000)⟩⟩,
   .regular ⟨.polynomial 74,[45, 167, 16, 181, 37, 25, 105],⟨areaIndex (0,4,8),true,(110823/1000000)⟩⟩, .regular ⟨.polynomial 63,[21, 163, 176, 8, 184, 47, 106],⟨areaIndex (4,7,8),true,(95377/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[22, 162, 174, 9, 186, 0, 149],⟨areaIndex (3,7,8),true,(12767/125000)⟩⟩, .regular ⟨.polynomial 64,[4, 214, 3],⟨areaIndex (0,2,3),true,(375551/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[33, 13, 166],⟨areaIndex (1,5,7),true,(191419/500000)⟩⟩, .regular ⟨.polynomial 65,[14, 9, 165],⟨areaIndex (1,8,9),true,(164893/500000)⟩⟩,
   .regular ⟨.polynomial 66,[111, 6, 28],⟨areaIndex (2,5,7),false,(574747/1000000)⟩⟩, .regular ⟨.polynomial 67,[188, 14, 5],⟨areaIndex (2,4,7),true,(303887/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[155, 109, 14],⟨areaIndex (2,4,7),false,(123503/250000)⟩⟩, .regular ⟨.polynomial 38,[17, 16, 171],⟨areaIndex (2,5,7),true,(167623/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(167623/500000)⟩, ⟨areaIndex (2,4,7),false,(123503/250000)⟩, ⟨areaIndex (2,4,7),true,(303887/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(574747/1000000)⟩, ⟨areaIndex (1,8,9),true,(164893/500000)⟩, ⟨areaIndex (1,5,7),true,(191419/500000)⟩,
   ⟨areaIndex (0,2,3),true,(375551/1000000)⟩, ⟨areaIndex (3,7,8),true,(12767/125000)⟩, ⟨areaIndex (4,7,8),true,(95377/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(110823/1000000)⟩, ⟨areaIndex (2,3,7),true,(21723/200000)⟩, ⟨areaIndex (0,2,7),true,(10871/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 39,[17, 111, 170],⟨areaIndex (2,8,9),true,(182009/500000)⟩⟩, .support 69 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [26, 4] ⟨areaIndex (0,2,5),true,(35699/250000)⟩,
   .regular ⟨.polynomial 76,[22],⟨areaIndex (0,1,5),false,(42449/125000)⟩⟩, .regular ⟨.polynomial 41,[33],⟨areaIndex (2,4,5),false,(299353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[119, 36, 4, 14, 231, 32, 228],⟨areaIndex (0,1,7),true,(97547/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[6, 13, 22, 196, 3, 223, 30],⟨areaIndex (0,5,8),true,(18307/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[163, 40, 5, 197, 27, 210, 207],⟨areaIndex (1,5,8),true,(43213/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,9, false⟩,[164, 41, 6, 198, 164],⟨areaIndex (4,8,9),false,(372979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,5,9, false⟩,[165, 42, 7, 199, 164, 184],⟨areaIndex (5,8,9),false,(92071/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 181, 26, 27, 39, 194, 42],⟨areaIndex (3,4,8),true,(3468/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[13, 182, 27, 28, 200, 186, 26],⟨areaIndex (4,8,9),true,(209537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[33, 181, 122, 28, 41, 1, 193],⟨areaIndex (3,4,7),true,(23659/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(23659/100000)⟩, ⟨areaIndex (4,8,9),true,(209537/1000000)⟩, ⟨areaIndex (3,4,8),true,(3468/15625)⟩,
   ⟨areaIndex (5,8,9),false,(92071/250000)⟩, ⟨areaIndex (4,8,9),false,(372979/1000000)⟩, ⟨areaIndex (1,5,8),true,(43213/250000)⟩,
   ⟨areaIndex (0,5,8),true,(18307/125000)⟩, ⟨areaIndex (0,1,7),true,(97547/500000)⟩, ⟨areaIndex (2,4,5),false,(299353/1000000)⟩,
   ⟨areaIndex (0,1,5),false,(42449/125000)⟩, ⟨areaIndex (0,2,5),true,(35699/250000)⟩, ⟨areaIndex (2,8,9),true,(182009/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[34, 182, 123, 29, 41, 25, 193],⟨areaIndex (3,5,7),true,(57107/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[35, 183, 124, 30, 203, 2],⟨areaIndex (4,7,9),true,(91077/500000)⟩⟩,
   .regular ⟨.polynomial 77,[21, 22],⟨areaIndex (1,3,4),true,(704363/1000000)⟩⟩, .regular ⟨.polynomial 43,[22, 23],⟨areaIndex (2,3,4),true,(704363/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[23, 188],⟨areaIndex (2,3,5),true,(350993/500000)⟩⟩, .regular ⟨.polynomial 78,[25, 187],⟨areaIndex (2,4,9),true,(695227/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 239, 225],⟨areaIndex (0,1,3),true,(190547/500000)⟩⟩, .regular ⟨.polynomial 46,[239, 28, 9],⟨areaIndex (0,3,4),true,(17031/40000)⟩⟩,
   .regular ⟨.polynomial 70,[240, 14, 33],⟨areaIndex (0,3,5),true,(21689/50000)⟩⟩, .regular ⟨.polynomial 47,[15, 235, 193],⟨areaIndex (0,5,7),true,(41557/125000)⟩⟩,
   .regular ⟨.polynomial 79,[229, 27, 9],⟨areaIndex (1,3,5),true,(352133/500000)⟩⟩, .regular ⟨.polynomial 48,[16, 42, 195],⟨areaIndex (1,5,7),true,(383933/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(383933/1000000)⟩, ⟨areaIndex (1,3,5),true,(352133/500000)⟩, ⟨areaIndex (0,5,7),true,(41557/125000)⟩,
   ⟨areaIndex (0,3,5),true,(21689/50000)⟩, ⟨areaIndex (0,3,4),true,(17031/40000)⟩, ⟨areaIndex (0,1,3),true,(190547/500000)⟩,
   ⟨areaIndex (2,4,9),true,(695227/1000000)⟩, ⟨areaIndex (2,3,5),true,(350993/500000)⟩, ⟨areaIndex (2,3,4),true,(704363/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(704363/1000000)⟩, ⟨areaIndex (4,7,9),true,(91077/500000)⟩, ⟨areaIndex (3,5,7),true,(57107/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 2,[181, 135, 10],⟨areaIndex (2,4,7),false,(98467/200000)⟩⟩, .regular ⟨.polynomial 3,[182, 216, 14],⟨areaIndex (2,8,9),false,(26373/50000)⟩⟩,
   .regular ⟨.polynomial 80,[7, 230, 250, 11, 188],⟨areaIndex (0,1,4),true,(10689/100000)⟩⟩, .regular ⟨.polynomial 5,[254, 9, 250, 237, 194],⟨areaIndex (1,2,4),true,(118569/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[255, 217, 26, 238, 195],⟨areaIndex (1,2,5),true,(22427/200000)⟩⟩, .regular ⟨.polynomial 71,[195, 25, 252, 214, 13],⟨areaIndex (0,4,5),false,(335159/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[193, 26, 2, 215, 14],⟨areaIndex (1,4,5),false,(91091/250000)⟩⟩, .regular ⟨.polynomial 72,[24, 201, 35, 203, 22],⟨areaIndex (1,7,8),true,(126927/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[223, 44, 31, 209, 24],⟨areaIndex (2,5,8),true,(13613/100000)⟩⟩, .regular ⟨.polynomial 55,[0, 203, 32, 205, 24],⟨areaIndex (2,7,8),true,(63149/500000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 204, 145, 23, 8],⟨areaIndex (4,7,9),true,(46089/250000)⟩⟩, .regular ⟨.polynomial 13,[224, 205, 146, 47, 9],⟨areaIndex (5,7,9),true,(176003/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(176003/1000000)⟩, ⟨areaIndex (4,7,9),true,(46089/250000)⟩, ⟨areaIndex (2,7,8),true,(63149/500000)⟩,
   ⟨areaIndex (2,5,8),true,(13613/100000)⟩, ⟨areaIndex (1,7,8),true,(126927/1000000)⟩, ⟨areaIndex (1,4,5),false,(91091/250000)⟩,
   ⟨areaIndex (0,4,5),false,(335159/1000000)⟩, ⟨areaIndex (1,2,5),true,(22427/200000)⟩, ⟨areaIndex (1,2,4),true,(118569/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(10689/100000)⟩, ⟨areaIndex (2,8,9),false,(26373/50000)⟩, ⟨areaIndex (2,4,7),false,(98467/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 57,[217, 248, 225, 243, 230, 12, 151],⟨areaIndex (1,7,9),true,(60031/500000)⟩⟩, .regular ⟨.polynomial 58,[24, 228, 209, 21, 44, 230, 12],⟨areaIndex (3,5,8),true,(39631/200000)⟩⟩,
   .regular ⟨.polynomial 24,[210, 20, 208, 231, 2, 229, 13],⟨areaIndex (5,8,9),true,(184563/1000000)⟩⟩, .regular ⟨.polynomial 59,[20, 41, 19, 251, 12, 49, 202],⟨areaIndex (0,2,7),true,(5837/31250)⟩⟩,
   .regular ⟨.polynomial 27,[12, 220, 22, 247, 250, 28, 201],⟨areaIndex (2,3,7),true,(1707/15625)⟩⟩, .regular ⟨.polynomial 74,[47, 218, 20, 232, 39, 31, 156],⟨areaIndex (0,4,8),true,(117929/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[255, 219, 19, 233, 13, 32, 157],⟨areaIndex (1,4,8),true,(27297/250000)⟩⟩, .regular ⟨.polynomial 63,[27, 215, 228, 9, 236, 50, 158],⟨areaIndex (4,7,8),true,(9709/100000)⟩⟩,
   .regular ⟨.polynomial 31,[28, 214, 226, 10, 238, 0, 201],⟨areaIndex (3,7,8),true,(103953/1000000)⟩⟩, .regular ⟨.polynomial 82,[42, 263, 14],⟨areaIndex (0,1,4),false,(152739/250000)⟩⟩,
   .regular ⟨.polynomial 64,[6, 267, 5],⟨areaIndex (0,2,3),true,(48629/125000)⟩⟩, .regular ⟨.polynomial 34,[4, 15, 3],⟨areaIndex (1,4,7),true,(66641/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(66641/200000)⟩, ⟨areaIndex (0,2,3),true,(48629/125000)⟩, ⟨areaIndex (0,1,4),false,(152739/250000)⟩,
   ⟨areaIndex (3,7,8),true,(103953/1000000)⟩, ⟨areaIndex (4,7,8),true,(9709/100000)⟩, ⟨areaIndex (1,4,8),true,(27297/250000)⟩,
   ⟨areaIndex (0,4,8),true,(117929/1000000)⟩, ⟨areaIndex (2,3,7),true,(1707/15625)⟩, ⟨areaIndex (0,2,7),true,(5837/31250)⟩,
   ⟨areaIndex (5,8,9),true,(184563/1000000)⟩, ⟨areaIndex (3,5,8),true,(39631/200000)⟩, ⟨areaIndex (1,7,9),true,(60031/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 75,[41, 16, 220],⟨areaIndex (1,5,7),true,(392779/1000000)⟩⟩, .regular ⟨.polynomial 65,[17, 12, 219],⟨areaIndex (1,8,9),true,(339989/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[165, 9, 37],⟨areaIndex (2,5,7),false,(142331/250000)⟩⟩, .regular ⟨.polynomial 67,[242, 17, 7],⟨areaIndex (2,4,7),true,(79097/250000)⟩⟩,
   .regular ⟨.polynomial 68,[209, 163, 17],⟨areaIndex (2,4,7),false,(490133/1000000)⟩⟩, .regular ⟨.polynomial 38,[20, 19, 225],⟨areaIndex (2,5,7),true,(88857/250000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 165, 224],⟨areaIndex (2,8,9),true,(187403/500000)⟩⟩, .support 69 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [33, 4] ⟨areaIndex (0,2,5),true,(36859/250000)⟩,
   .regular ⟨.polynomial 76,[26],⟨areaIndex (0,1,5),false,(335159/1000000)⟩⟩, .regular ⟨.polynomial 41,[41],⟨areaIndex (2,4,5),false,(295637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[221, 46, 10, 265, 12, 224],⟨areaIndex (0,4,7),false,(174193/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[222, 47, 11, 266, 269, 253, 41],⟨areaIndex (2,7,9),true,(38909/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(38909/250000)⟩, ⟨areaIndex (0,4,7),false,(174193/250000)⟩, ⟨areaIndex (2,4,5),false,(295637/1000000)⟩,
   ⟨areaIndex (0,1,5),false,(335159/1000000)⟩, ⟨areaIndex (0,2,5),true,(36859/250000)⟩, ⟨areaIndex (2,8,9),true,(187403/500000)⟩,
   ⟨areaIndex (2,5,7),true,(88857/250000)⟩, ⟨areaIndex (2,4,7),false,(490133/1000000)⟩, ⟨areaIndex (2,4,7),true,(79097/250000)⟩,
   ⟨areaIndex (2,5,7),false,(142331/250000)⟩, ⟨areaIndex (1,8,9),true,(339989/1000000)⟩, ⟨areaIndex (1,5,7),true,(392779/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[175, 47, 6, 19, 287, 41, 284],⟨areaIndex (0,1,7),true,(25737/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[176, 48, 7, 20, 176],⟨areaIndex (3,5,7),false,(110581/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[9, 18, 28, 253, 6, 280, 40],⟨areaIndex (0,5,8),true,(74609/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[220, 52, 8, 254, 34, 267, 264],⟨areaIndex (1,5,8),true,(173327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,9, false⟩,[221, 53, 9, 255, 221],⟨areaIndex (4,8,9),false,(362191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,5,9, false⟩,[222, 54, 10, 256, 221, 241],⟨areaIndex (5,8,9),false,(355243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 238, 32, 33, 50, 251, 54],⟨areaIndex (3,4,8),true,(142/625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[16, 239, 33, 34, 49, 243, 32],⟨areaIndex (4,8,9),true,(106609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[42, 238, 8, 34, 52, 1, 250],⟨areaIndex (3,4,7),true,(240391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[43, 239, 9, 35, 52, 31, 250],⟨areaIndex (3,5,7),true,(115701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[44, 240, 10, 36, 52, 2],⟨areaIndex (4,7,9),true,(185493/1000000)⟩⟩, .regular ⟨.polynomial 77,[26, 27],⟨areaIndex (1,3,4),true,(707893/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(707893/1000000)⟩, ⟨areaIndex (4,7,9),true,(185493/1000000)⟩, ⟨areaIndex (3,5,7),true,(115701/500000)⟩,
   ⟨areaIndex (3,4,7),true,(240391/1000000)⟩, ⟨areaIndex (4,8,9),true,(106609/500000)⟩, ⟨areaIndex (3,4,8),true,(142/625)⟩,
   ⟨areaIndex (5,8,9),false,(355243/1000000)⟩, ⟨areaIndex (4,8,9),false,(362191/1000000)⟩, ⟨areaIndex (1,5,8),true,(173327/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(74609/500000)⟩, ⟨areaIndex (3,5,7),false,(110581/250000)⟩, ⟨areaIndex (0,1,7),true,(25737/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 43,[27, 28],⟨areaIndex (2,3,4),true,(707893/1000000)⟩⟩, .regular ⟨.polynomial 44,[28, 245],⟨areaIndex (2,3,5),true,(703803/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[30, 244],⟨areaIndex (2,4,9),true,(34847/50000)⟩⟩, .regular ⟨.polynomial 45,[14, 296, 282],⟨areaIndex (0,1,3),true,(48987/125000)⟩⟩,
   .regular ⟨.polynomial 46,[296, 34, 9],⟨areaIndex (0,3,4),true,(438129/1000000)⟩⟩, .regular ⟨.polynomial 70,[297, 14, 39],⟨areaIndex (0,3,5),true,(440373/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 292, 250],⟨areaIndex (0,5,7),true,(167609/500000)⟩⟩, .regular ⟨.polynomial 79,[286, 30, 9],⟨areaIndex (1,3,5),true,(717181/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 48, 252],⟨areaIndex (1,5,7),true,(196627/500000)⟩⟩, .regular ⟨.polynomial 2,[238, 21, 10],⟨areaIndex (2,4,7),false,(122217/250000)⟩⟩,
   .regular ⟨.polynomial 3,[239, 273, 14],⟨areaIndex (2,8,9),false,(523779/1000000)⟩⟩, .regular ⟨.polynomial 83,[50, 28, 44],⟨areaIndex (2,5,9),true,(695499/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(695499/1000000)⟩, ⟨areaIndex (2,8,9),false,(523779/1000000)⟩, ⟨areaIndex (2,4,7),false,(122217/250000)⟩,
   ⟨areaIndex (1,5,7),true,(196627/500000)⟩, ⟨areaIndex (1,3,5),true,(717181/1000000)⟩, ⟨areaIndex (0,5,7),true,(167609/500000)⟩,
   ⟨areaIndex (0,3,5),true,(440373/1000000)⟩, ⟨areaIndex (0,3,4),true,(438129/1000000)⟩, ⟨areaIndex (0,1,3),true,(48987/125000)⟩,
   ⟨areaIndex (2,4,9),true,(34847/50000)⟩, ⟨areaIndex (2,3,5),true,(703803/1000000)⟩, ⟨areaIndex (2,3,4),true,(707893/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 51,[50, 24, 254],⟨areaIndex (2,8,9),true,(187467/500000)⟩⟩, .regular ⟨.polynomial 80,[9, 289, 309, 13, 247],⟨areaIndex (0,1,4),true,(13547/125000)⟩⟩,
   .regular ⟨.polynomial 5,[313, 11, 309, 296, 253],⟨areaIndex (1,2,4),true,(59399/500000)⟩⟩, .regular ⟨.polynomial 6,[314, 3, 31, 297, 254],⟨areaIndex (1,2,5),true,(56479/500000)⟩⟩,
   .regular ⟨.polynomial 84,[10, 268, 309, 269, 26],⟨areaIndex (0,3,9),true,(112143/1000000)⟩⟩, .regular ⟨.polynomial 71,[255, 31, 312, 274, 16],⟨areaIndex (0,4,5),false,(329039/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[253, 32, 3, 275, 17],⟨areaIndex (1,4,5),false,(357823/1000000)⟩⟩, .regular ⟨.polynomial 72,[27, 261, 41, 263, 25],⟨areaIndex (1,7,8),true,(67191/500000)⟩⟩,
   .regular ⟨.polynomial 73,[283, 53, 7, 269, 27],⟨areaIndex (2,5,8),true,(71831/500000)⟩⟩, .regular ⟨.polynomial 55,[0, 263, 8, 265, 27],⟨areaIndex (2,7,8),true,(33941/250000)⟩⟩,
   .regular ⟨.polynomial 12,[19, 264, 34, 26, 11],⟨areaIndex (4,7,9),true,(187101/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 265, 35, 56, 12],⟨areaIndex (5,7,9),true,(178331/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(178331/1000000)⟩, ⟨areaIndex (4,7,9),true,(187101/1000000)⟩, ⟨areaIndex (2,7,8),true,(33941/250000)⟩,
   ⟨areaIndex (2,5,8),true,(71831/500000)⟩, ⟨areaIndex (1,7,8),true,(67191/500000)⟩, ⟨areaIndex (1,4,5),false,(357823/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(329039/1000000)⟩, ⟨areaIndex (0,3,9),true,(112143/1000000)⟩, ⟨areaIndex (1,2,5),true,(56479/500000)⟩,
   ⟨areaIndex (1,2,4),true,(59399/500000)⟩, ⟨areaIndex (0,1,4),true,(13547/125000)⟩, ⟨areaIndex (2,8,9),true,(187467/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 57,[277, 308, 12, 303, 290, 15, 211],⟨areaIndex (1,7,9),true,(30293/250000)⟩⟩, .regular ⟨.polynomial 58,[27, 288, 269, 24, 52, 290, 15],⟨areaIndex (3,5,8),true,(201191/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[270, 23, 268, 291, 2, 289, 16],⟨areaIndex (5,8,9),true,(2333/12500)⟩⟩, .regular ⟨.polynomial 59,[23, 47, 22, 311, 13, 58, 262],⟨areaIndex (0,2,7),true,(49369/250000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 280, 25, 307, 310, 31, 261],⟨areaIndex (2,3,7),true,(21969/200000)⟩⟩, .regular ⟨.polynomial 74,[54, 278, 23, 292, 45, 34, 216],⟨areaIndex (0,4,8),true,(4879/40000)⟩⟩,
   .regular ⟨.polynomial 81,[315, 279, 22, 293, 14, 35, 217],⟨areaIndex (1,4,8),true,(13921/125000)⟩⟩, .regular ⟨.polynomial 63,[30, 275, 288, 9, 296, 58, 218],⟨areaIndex (4,7,8),true,(49317/500000)⟩⟩,
   .regular ⟨.polynomial 31,[31, 274, 286, 10, 298, 0, 261],⟨areaIndex (3,7,8),true,(52791/500000)⟩⟩, .regular ⟨.polynomial 82,[48, 323, 14],⟨areaIndex (0,1,4),false,(299991/500000)⟩⟩,
   .regular ⟨.polynomial 64,[6, 327, 5],⟨areaIndex (0,2,3),true,(400321/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 15, 3],⟨areaIndex (1,4,7),true,(5381/15625)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(5381/15625)⟩, ⟨areaIndex (0,2,3),true,(400321/1000000)⟩, ⟨areaIndex (0,1,4),false,(299991/500000)⟩,
   ⟨areaIndex (3,7,8),true,(52791/500000)⟩, ⟨areaIndex (4,7,8),true,(49317/500000)⟩, ⟨areaIndex (1,4,8),true,(13921/125000)⟩,
   ⟨areaIndex (0,4,8),true,(4879/40000)⟩, ⟨areaIndex (2,3,7),true,(21969/200000)⟩, ⟨areaIndex (0,2,7),true,(49369/250000)⟩,
   ⟨areaIndex (5,8,9),true,(2333/12500)⟩, ⟨areaIndex (3,5,8),true,(201191/1000000)⟩, ⟨areaIndex (1,7,9),true,(30293/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 75,[44, 16, 280],⟨areaIndex (1,5,7),true,(400709/1000000)⟩⟩, .regular ⟨.polynomial 36,[0, 12, 13],⟨areaIndex (1,5,9),true,(175053/250000)⟩⟩,
   .regular ⟨.polynomial 65,[18, 13, 280],⟨areaIndex (1,8,9),true,(174277/500000)⟩⟩, .regular ⟨.polynomial 66,[226, 10, 41],⟨areaIndex (2,5,7),false,(565753/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[303, 18, 8],⟨areaIndex (2,4,7),true,(163699/500000)⟩⟩, .regular ⟨.polynomial 68,[270, 53, 18],⟨areaIndex (2,4,7),false,(24363/50000)⟩⟩,
   .regular ⟨.polynomial 38,[21, 20, 286],⟨areaIndex (2,5,7),true,(186213/500000)⟩⟩, .regular ⟨.polynomial 85,[0, 55, 19],⟨areaIndex (2,5,9),true,(706393/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[22, 56, 286],⟨areaIndex (2,8,9),true,(961/2500)⟩⟩, .support 69 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [38, 5] ⟨areaIndex (0,2,5),true,(149831/1000000)⟩,
   .regular ⟨.polynomial 76,[28],⟨areaIndex (0,1,5),false,(329039/1000000)⟩⟩, .regular ⟨.polynomial 41,[46],⟨areaIndex (2,4,5),false,(292107/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(292107/1000000)⟩, ⟨areaIndex (0,1,5),false,(329039/1000000)⟩, ⟨areaIndex (0,2,5),true,(149831/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(961/2500)⟩, ⟨areaIndex (2,5,9),true,(706393/1000000)⟩, ⟨areaIndex (2,5,7),true,(186213/500000)⟩,
   ⟨areaIndex (2,4,7),false,(24363/50000)⟩, ⟨areaIndex (2,4,7),true,(163699/500000)⟩, ⟨areaIndex (2,5,7),false,(565753/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(174277/500000)⟩, ⟨areaIndex (1,5,9),true,(175053/250000)⟩, ⟨areaIndex (1,5,7),true,(400709/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[61, 16, 334, 18, 31, 302, 300],⟨areaIndex (3,8,9),true,(95709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[284, 52, 13, 328, 15, 287],⟨areaIndex (0,4,7),false,(43301/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[285, 53, 14, 329, 332, 316, 47],⟨areaIndex (2,7,9),true,(77907/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[238, 53, 8, 22, 350, 47, 347],⟨areaIndex (0,1,7),true,(21573/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[239, 54, 9, 23, 239],⟨areaIndex (3,5,7),false,(424729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[11, 21, 31, 316, 7, 343, 46],⟨areaIndex (0,5,8),true,(75367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[283, 58, 9, 317, 38, 330, 16],⟨areaIndex (1,5,8),true,(174263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,9, false⟩,[284, 59, 10, 318, 284],⟨areaIndex (4,8,9),false,(352597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,5,9, false⟩,[285, 60, 11, 319, 284, 304],⟨areaIndex (5,8,9),false,(171823/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[17, 301, 35, 36, 56, 314, 60],⟨areaIndex (3,4,8),true,(14469/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[18, 302, 36, 37, 55, 306, 35],⟨areaIndex (4,8,9),true,(54043/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[48, 301, 8, 37, 58, 1, 313],⟨areaIndex (3,4,7),true,(12169/50000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(12169/50000)⟩, ⟨areaIndex (4,8,9),true,(54043/250000)⟩, ⟨areaIndex (3,4,8),true,(14469/62500)⟩,
   ⟨areaIndex (5,8,9),false,(171823/500000)⟩, ⟨areaIndex (4,8,9),false,(352597/1000000)⟩, ⟨areaIndex (1,5,8),true,(174263/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(75367/500000)⟩, ⟨areaIndex (3,5,7),false,(424729/1000000)⟩, ⟨areaIndex (0,1,7),true,(21573/100000)⟩,
   ⟨areaIndex (2,7,9),true,(77907/500000)⟩, ⟨areaIndex (0,4,7),false,(43301/62500)⟩, ⟨areaIndex (3,8,9),true,(95709/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[49, 302, 9, 38, 58, 34, 313],⟨areaIndex (3,5,7),true,(58409/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[50, 303, 10, 39, 58, 2],⟨areaIndex (4,7,9),true,(47013/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[51, 304, 11, 40, 18, 35],⟨areaIndex (5,7,9),true,(36189/200000)⟩⟩, .regular ⟨.polynomial 77,[30, 31],⟨areaIndex (1,3,4),true,(355533/500000)⟩⟩,
   .regular ⟨.polynomial 43,[31, 32],⟨areaIndex (2,3,4),true,(355533/500000)⟩⟩, .regular ⟨.polynomial 78,[33, 307],⟨areaIndex (2,4,9),true,(174621/250000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 359, 345],⟨areaIndex (0,1,3),true,(40173/100000)⟩⟩, .regular ⟨.polynomial 46,[359, 37, 9],⟨areaIndex (0,3,4),true,(446479/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[360, 14, 42],⟨areaIndex (0,3,5),true,(17797/40000)⟩⟩, .regular ⟨.polynomial 47,[15, 355, 313],⟨areaIndex (0,5,7),true,(168367/500000)⟩⟩,
   .regular ⟨.polynomial 79,[349, 33, 9],⟨areaIndex (1,3,5),true,(145469/200000)⟩⟩, .regular ⟨.polynomial 48,[16, 51, 315],⟨areaIndex (1,5,7),true,(80329/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(80329/200000)⟩, ⟨areaIndex (1,3,5),true,(145469/200000)⟩, ⟨areaIndex (0,5,7),true,(168367/500000)⟩,
   ⟨areaIndex (0,3,5),true,(17797/40000)⟩, ⟨areaIndex (0,3,4),true,(446479/1000000)⟩, ⟨areaIndex (0,1,3),true,(40173/100000)⟩,
   ⟨areaIndex (2,4,9),true,(174621/250000)⟩, ⟨areaIndex (2,3,4),true,(355533/500000)⟩, ⟨areaIndex (1,3,4),true,(355533/500000)⟩,
   ⟨areaIndex (5,7,9),true,(36189/200000)⟩, ⟨areaIndex (4,7,9),true,(47013/250000)⟩, ⟨areaIndex (3,5,7),true,(58409/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 49,[43, 29, 11],⟨areaIndex (2,3,5),true,(715907/1000000)⟩⟩, .regular ⟨.polynomial 2,[302, 22, 11],⟨areaIndex (2,4,7),false,(486131/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[303, 337, 15],⟨areaIndex (2,8,9),false,(20833/40000)⟩⟩, .regular ⟨.polynomial 83,[54, 30, 48],⟨areaIndex (2,5,9),true,(357351/500000)⟩⟩,
   .regular ⟨.polynomial 51,[54, 25, 318],⟨areaIndex (2,8,9),true,(192289/500000)⟩⟩, .regular ⟨.polynomial 80,[10, 353, 373, 13, 311],⟨areaIndex (0,1,4),true,(4389/40000)⟩⟩,
   .regular ⟨.polynomial 5,[377, 12, 373, 360, 317],⟨areaIndex (1,2,4),true,(23801/200000)⟩⟩, .regular ⟨.polynomial 6,[378, 3, 33, 361, 318],⟨areaIndex (1,2,5),true,(28963/250000)⟩⟩,
   .regular ⟨.polynomial 86,[1, 346, 362, 15, 309],⟨areaIndex (1,2,3),true,(5813/62500)⟩⟩, .regular ⟨.polynomial 84,[12, 333, 374, 334, 28],⟨areaIndex (0,3,9),true,(23557/200000)⟩⟩,
   .regular ⟨.polynomial 52,[317, 34, 3, 339, 17],⟨areaIndex (1,4,5),false,(351761/1000000)⟩⟩, .regular ⟨.polynomial 87,[362, 20, 11, 335, 30],⟨areaIndex (1,7,9),true,(25513/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(25513/200000)⟩, ⟨areaIndex (1,4,5),false,(351761/1000000)⟩, ⟨areaIndex (0,3,9),true,(23557/200000)⟩,
   ⟨areaIndex (1,2,3),true,(5813/62500)⟩, ⟨areaIndex (1,2,5),true,(28963/250000)⟩, ⟨areaIndex (1,2,4),true,(23801/200000)⟩,
   ⟨areaIndex (0,1,4),true,(4389/40000)⟩, ⟨areaIndex (2,8,9),true,(192289/500000)⟩, ⟨areaIndex (2,5,9),true,(357351/500000)⟩,
   ⟨areaIndex (2,8,9),false,(20833/40000)⟩, ⟨areaIndex (2,4,7),false,(486131/1000000)⟩, ⟨areaIndex (2,3,5),true,(715907/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 72,[29, 326, 45, 328, 27],⟨areaIndex (1,7,8),true,(8843/62500)⟩⟩, .regular ⟨.polynomial 73,[348, 58, 8, 334, 29],⟨areaIndex (2,5,8),true,(75331/500000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 328, 9, 330, 29],⟨areaIndex (2,7,8),true,(2897/20000)⟩⟩, .regular ⟨.polynomial 12,[21, 329, 36, 28, 12],⟨areaIndex (4,7,9),true,(94697/500000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 330, 37, 61, 13],⟨areaIndex (5,7,9),true,(36691/200000)⟩⟩, .regular ⟨.polynomial 58,[28, 352, 333, 24, 56, 354, 15],⟨areaIndex (3,5,8),true,(203713/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[334, 24, 332, 355, 1, 353, 16],⟨areaIndex (5,8,9),true,(188967/1000000)⟩⟩, .regular ⟨.polynomial 59,[24, 50, 23, 375, 13, 62, 326],⟨areaIndex (0,2,7),true,(207009/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 344, 26, 371, 374, 32, 325],⟨areaIndex (2,3,7),true,(55169/500000)⟩⟩, .regular ⟨.polynomial 74,[58, 342, 24, 356, 47, 35, 280],⟨areaIndex (0,4,8),true,(124911/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[13, 343, 23, 357, 14, 36, 281],⟨areaIndex (1,4,8),true,(22737/200000)⟩⟩, .regular ⟨.polynomial 63,[30, 339, 352, 8, 360, 62, 282],⟨areaIndex (4,7,8),true,(100081/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(100081/1000000)⟩, ⟨areaIndex (1,4,8),true,(22737/200000)⟩, ⟨areaIndex (0,4,8),true,(124911/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(55169/500000)⟩, ⟨areaIndex (0,2,7),true,(207009/1000000)⟩, ⟨areaIndex (5,8,9),true,(188967/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(203713/1000000)⟩, ⟨areaIndex (5,7,9),true,(36691/200000)⟩, ⟨areaIndex (4,7,9),true,(94697/500000)⟩,
   ⟨areaIndex (2,7,8),true,(2897/20000)⟩, ⟨areaIndex (2,5,8),true,(75331/500000)⟩, ⟨areaIndex (1,7,8),true,(8843/62500)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 31,[31, 338, 350, 9, 362, 0, 325],⟨areaIndex (3,7,8),true,(53559/500000)⟩⟩, .regular ⟨.polynomial 88,[24, 339, 54, 48, 4, 6, 22],⟨areaIndex (3,5,7),true,(118153/500000)⟩⟩,
   .regular ⟨.polynomial 82,[51, 388, 15],⟨areaIndex (0,1,4),false,(2939/5000)⟩⟩, .regular ⟨.polynomial 64,[7, 392, 6],⟨areaIndex (0,2,3),true,(410347/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 15, 4],⟨areaIndex (1,4,7),true,(177627/500000)⟩⟩, .regular ⟨.polynomial 75,[46, 16, 345],⟨areaIndex (1,5,7),true,(408751/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 18, 13],⟨areaIndex (1,5,9),true,(719771/1000000)⟩⟩, .regular ⟨.polynomial 65,[18, 19, 345],⟨areaIndex (1,8,9),true,(362053/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[11, 61, 6],⟨areaIndex (2,3,5),true,(71907/100000)⟩⟩, .regular ⟨.polynomial 66,[292, 12, 7],⟨areaIndex (2,5,7),false,(140089/250000)⟩⟩,
   .regular ⟨.polynomial 68,[335, 55, 18],⟨areaIndex (2,4,7),false,(484789/1000000)⟩⟩, .regular ⟨.polynomial 38,[21, 20, 351],⟨areaIndex (2,5,7),true,(12141/31250)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(12141/31250)⟩, ⟨areaIndex (2,4,7),false,(484789/1000000)⟩, ⟨areaIndex (2,5,7),false,(140089/250000)⟩,
   ⟨areaIndex (2,3,5),true,(71907/100000)⟩, ⟨areaIndex (1,8,9),true,(362053/1000000)⟩, ⟨areaIndex (1,5,9),true,(719771/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(408751/1000000)⟩, ⟨areaIndex (1,4,7),true,(177627/500000)⟩, ⟨areaIndex (0,2,3),true,(410347/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(2939/5000)⟩, ⟨areaIndex (3,5,7),true,(118153/500000)⟩, ⟨areaIndex (3,7,8),true,(53559/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 85,[0, 57, 19],⟨areaIndex (2,5,9),true,(727781/1000000)⟩⟩, .regular ⟨.polynomial 39,[22, 58, 351],⟨areaIndex (2,8,9),true,(6151/15625)⟩⟩,
   .support 69 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [40, 4] ⟨areaIndex (0,2,5),true,(30457/200000)⟩, .regular ⟨.polynomial 41,[46],⟨areaIndex (2,4,5),false,(144467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[62, 16, 398, 18, 30, 366, 364],⟨areaIndex (3,8,9),true,(4829/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[348, 53, 12, 392, 395, 379, 47],⟨areaIndex (2,7,9),true,(77987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,4, false⟩,[347, 26, 30, 13, 15, 351],⟨areaIndex (0,4,7),false,(687893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[302, 17, 7, 22, 302],⟨areaIndex (3,5,7),false,(8163/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[9, 20, 29, 379, 5, 406, 46],⟨areaIndex (0,5,8),true,(30399/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[346, 58, 7, 380, 36, 352, 394],⟨areaIndex (1,3,8),false,(526447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[347, 59, 8, 381, 38, 394, 15],⟨areaIndex (1,5,8),true,(88617/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,9, false⟩,[348, 60, 9, 382, 348],⟨areaIndex (4,8,9),false,(343333/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(343333/1000000)⟩, ⟨areaIndex (1,5,8),true,(88617/500000)⟩, ⟨areaIndex (1,3,8),false,(526447/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(30399/200000)⟩, ⟨areaIndex (3,5,7),false,(8163/20000)⟩, ⟨areaIndex (0,4,7),false,(687893/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(77987/500000)⟩, ⟨areaIndex (3,8,9),true,(4829/50000)⟩, ⟨areaIndex (2,4,5),false,(144467/500000)⟩,
   ⟨areaIndex (0,2,5),true,(30457/200000)⟩, ⟨areaIndex (2,8,9),true,(6151/15625)⟩, ⟨areaIndex (2,5,9),true,(727781/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,5,9, false⟩,[349, 61, 10, 383, 348, 368],⟨areaIndex (5,8,9),false,(332447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 365, 34, 35, 56, 378, 61],⟨areaIndex (3,4,8),true,(23601/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[16, 366, 35, 36, 56, 370, 34],⟨areaIndex (4,8,9),true,(219407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[48, 365, 9, 36, 58, 1, 377],⟨areaIndex (3,4,7),true,(246191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[49, 366, 10, 37, 19, 34, 377],⟨areaIndex (3,5,7),true,(59487/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[50, 367, 11, 38, 59, 2],⟨areaIndex (4,7,9),true,(19043/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[51, 368, 12, 39, 17, 35],⟨areaIndex (5,7,9),true,(37309/200000)⟩⟩, .regular ⟨.polynomial 43,[30, 31],⟨areaIndex (2,3,4),true,(714049/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[420, 11, 38],⟨areaIndex (0,3,5),true,(112177/250000)⟩⟩, .regular ⟨.polynomial 47,[12, 415, 373],⟨areaIndex (0,5,7),true,(67599/200000)⟩⟩,
   .regular ⟨.polynomial 79,[409, 28, 5],⟨areaIndex (1,3,5),true,(739699/1000000)⟩⟩, .regular ⟨.polynomial 48,[12, 46, 375],⟨areaIndex (1,5,7),true,(205861/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(205861/500000)⟩, ⟨areaIndex (1,3,5),true,(739699/1000000)⟩, ⟨areaIndex (0,5,7),true,(67599/200000)⟩,
   ⟨areaIndex (0,3,5),true,(112177/250000)⟩, ⟨areaIndex (2,3,4),true,(714049/1000000)⟩, ⟨areaIndex (5,7,9),true,(37309/200000)⟩,
   ⟨areaIndex (4,7,9),true,(19043/100000)⟩, ⟨areaIndex (3,5,7),true,(59487/250000)⟩, ⟨areaIndex (3,4,7),true,(246191/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(219407/1000000)⟩, ⟨areaIndex (3,4,8),true,(23601/100000)⟩, ⟨areaIndex (5,8,9),false,(332447/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 49,[39, 24, 7],⟨areaIndex (2,3,5),true,(368399/500000)⟩⟩, .regular ⟨.polynomial 2,[362, 19, 7],⟨areaIndex (2,4,7),false,(483593/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[397, 24, 11],⟨areaIndex (2,4,9),true,(706071/1000000)⟩⟩, .regular ⟨.polynomial 3,[364, 398, 12],⟨areaIndex (2,8,9),false,(51759/100000)⟩⟩,
   .regular ⟨.polynomial 83,[50, 26, 45],⟨areaIndex (2,5,9),true,(733293/1000000)⟩⟩, .regular ⟨.polynomial 51,[50, 23, 379],⟨areaIndex (2,8,9),true,(12307/31250)⟩⟩,
   .regular ⟨.polynomial 51,[2, 24, 380],⟨areaIndex (2,7,8),false,(33577/125000)⟩⟩, .regular ⟨.polynomial 5,[438, 4, 434, 421, 378],⟨areaIndex (1,2,4),true,(60011/500000)⟩⟩,
   .regular ⟨.polynomial 6,[439, 3, 29, 422, 379],⟨areaIndex (1,2,5),true,(7417/62500)⟩⟩, .regular ⟨.polynomial 86,[1, 407, 423, 13, 370],⟨areaIndex (1,2,3),true,(5841/62500)⟩⟩,
   .regular ⟨.polynomial 84,[13, 394, 435, 395, 26],⟨areaIndex (0,3,9),true,(15429/125000)⟩⟩, .regular ⟨.polynomial 71,[381, 31, 438, 400, 15],⟨areaIndex (0,4,5),false,(159123/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(159123/500000)⟩, ⟨areaIndex (0,3,9),true,(15429/125000)⟩, ⟨areaIndex (1,2,3),true,(5841/62500)⟩,
   ⟨areaIndex (1,2,5),true,(7417/62500)⟩, ⟨areaIndex (1,2,4),true,(60011/500000)⟩, ⟨areaIndex (2,7,8),false,(33577/125000)⟩,
   ⟨areaIndex (2,8,9),true,(12307/31250)⟩, ⟨areaIndex (2,5,9),true,(733293/1000000)⟩, ⟨areaIndex (2,8,9),false,(51759/100000)⟩,
   ⟨areaIndex (2,4,9),true,(706071/1000000)⟩, ⟨areaIndex (2,4,7),false,(483593/1000000)⟩, ⟨areaIndex (2,3,5),true,(368399/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 87,[423, 17, 12, 396, 28],⟨areaIndex (1,7,9),true,(136319/1000000)⟩⟩, .regular ⟨.polynomial 72,[26, 387, 41, 389, 24],⟨areaIndex (1,7,8),true,(75431/500000)⟩⟩,
   .regular ⟨.polynomial 73,[409, 55, 8, 395, 26],⟨areaIndex (2,5,8),true,(78931/500000)⟩⟩, .regular ⟨.polynomial 55,[0, 389, 9, 391, 26],⟨areaIndex (2,7,8),true,(15433/100000)⟩⟩,
   .regular ⟨.polynomial 55,[1, 390, 10, 392, 9],⟨areaIndex (5,8,9),true,(47751/250000)⟩⟩, .regular ⟨.polynomial 12,[14, 391, 35, 26, 13],⟨areaIndex (4,7,9),true,(192983/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[13, 392, 36, 1, 14],⟨areaIndex (5,7,9),true,(37863/200000)⟩⟩, .regular ⟨.polynomial 24,[395, 16, 393, 416, 0, 414, 17],⟨areaIndex (5,8,9),true,(38509/200000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 404, 17, 431, 434, 28, 385],⟨areaIndex (2,3,7),true,(4461/40000)⟩⟩, .regular ⟨.polynomial 74,[53, 402, 24, 416, 42, 31, 340],⟨areaIndex (0,4,8),true,(127709/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[12, 403, 23, 417, 13, 32, 341],⟨areaIndex (1,4,8),true,(116307/1000000)⟩⟩, .regular ⟨.polynomial 63,[27, 399, 412, 7, 420, 58, 342],⟨areaIndex (4,7,8),true,(101539/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(101539/1000000)⟩, ⟨areaIndex (1,4,8),true,(116307/1000000)⟩, ⟨areaIndex (0,4,8),true,(127709/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(4461/40000)⟩, ⟨areaIndex (5,8,9),true,(38509/200000)⟩, ⟨areaIndex (5,7,9),true,(37863/200000)⟩,
   ⟨areaIndex (4,7,9),true,(192983/1000000)⟩, ⟨areaIndex (5,8,9),true,(47751/250000)⟩, ⟨areaIndex (2,7,8),true,(15433/100000)⟩,
   ⟨areaIndex (2,5,8),true,(78931/500000)⟩, ⟨areaIndex (1,7,8),true,(75431/500000)⟩, ⟨areaIndex (1,7,9),true,(136319/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 31,[28, 398, 410, 8, 422, 0, 385],⟨areaIndex (3,7,8),true,(54339/500000)⟩⟩, .regular ⟨.polynomial 88,[24, 399, 49, 44, 4, 5, 21],⟨areaIndex (3,5,7),true,(246369/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 12, 2],⟨areaIndex (1,4,7),true,(92177/250000)⟩⟩, .regular ⟨.polynomial 75,[40, 13, 403],⟨areaIndex (1,5,7),true,(52637/125000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 15, 9],⟨areaIndex (1,5,9),true,(74673/100000)⟩⟩, .regular ⟨.polynomial 65,[15, 16, 403],⟨areaIndex (1,8,9),true,(380181/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[349, 9, 4],⟨areaIndex (2,5,7),false,(274553/500000)⟩⟩, .regular ⟨.polynomial 68,[392, 49, 13],⟨areaIndex (2,4,7),false,(6013/12500)⟩⟩,
   .regular ⟨.polynomial 89,[427, 26, 41],⟨areaIndex (2,4,9),true,(706231/1000000)⟩⟩, .regular ⟨.polynomial 38,[18, 17, 409],⟨areaIndex (2,5,7),true,(50649/125000)⟩⟩,
   .regular ⟨.polynomial 85,[0, 52, 15],⟨areaIndex (2,5,9),true,(750481/1000000)⟩⟩, .regular ⟨.polynomial 39,[19, 53, 409],⟨areaIndex (2,8,9),true,(50413/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(50413/125000)⟩, ⟨areaIndex (2,5,9),true,(750481/1000000)⟩, ⟨areaIndex (2,5,7),true,(50649/125000)⟩,
   ⟨areaIndex (2,4,9),true,(706231/1000000)⟩, ⟨areaIndex (2,4,7),false,(6013/12500)⟩, ⟨areaIndex (2,5,7),false,(274553/500000)⟩,
   ⟨areaIndex (1,8,9),true,(380181/1000000)⟩, ⟨areaIndex (1,5,9),true,(74673/100000)⟩, ⟨areaIndex (1,5,7),true,(52637/125000)⟩,
   ⟨areaIndex (1,4,7),true,(92177/250000)⟩, ⟨areaIndex (3,5,7),true,(246369/1000000)⟩, ⟨areaIndex (3,7,8),true,(54339/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.support 69 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [38, 5] ⟨areaIndex (0,2,5),true,(39143/250000)⟩, .regular ⟨.polynomial 76,[25],⟨areaIndex (0,1,5),false,(159123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[55, 14, 456, 16, 27, 424, 422],⟨areaIndex (3,8,9),true,(24373/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[406, 47, 12, 450, 453, 437, 6],⟨areaIndex (2,7,9),true,(7839/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[54, 15, 26, 451, 448, 429, 421],⟨areaIndex (4,5,7),true,(95649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,0,5, false⟩,[405, 22, 28, 13, 3, 409],⟨areaIndex (0,5,7),false,(646901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[361, 16, 8, 21, 361],⟨areaIndex (3,5,7),false,(390283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[11, 19, 27, 438, 6, 465, 45],⟨areaIndex (0,5,8),true,(19223/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[405, 53, 8, 439, 35, 452, 15],⟨areaIndex (1,5,8),true,(181039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,9, false⟩,[406, 54, 9, 440, 406],⟨areaIndex (4,8,9),false,(333693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,5,9, false⟩,[407, 55, 10, 441, 406, 426],⟨areaIndex (5,8,9),false,(160397/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[16, 423, 31, 32, 51, 436, 55],⟨areaIndex (3,4,8),true,(9689/40000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(9689/40000)⟩, ⟨areaIndex (5,8,9),false,(160397/500000)⟩, ⟨areaIndex (4,8,9),false,(333693/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(181039/1000000)⟩, ⟨areaIndex (0,5,8),true,(19223/125000)⟩, ⟨areaIndex (3,5,7),false,(390283/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(646901/1000000)⟩, ⟨areaIndex (4,5,7),true,(95649/1000000)⟩, ⟨areaIndex (2,7,9),true,(7839/50000)⟩,
   ⟨areaIndex (3,8,9),true,(24373/250000)⟩, ⟨areaIndex (0,1,5),false,(159123/500000)⟩, ⟨areaIndex (0,2,5),true,(39143/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[17, 424, 32, 33, 15, 428, 30],⟨areaIndex (4,8,9),true,(56401/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[45, 423, 9, 33, 53, 1, 435],⟨areaIndex (3,4,7),true,(24979/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[46, 424, 10, 34, 15, 30],⟨areaIndex (5,7,9),true,(12073/62500)⟩⟩, .regular ⟨.polynomial 43,[26, 27],⟨areaIndex (2,3,4),true,(717067/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 470, 428],⟨areaIndex (0,5,7),true,(42473/125000)⟩⟩, .regular ⟨.polynomial 79,[464, 25, 27],⟨areaIndex (1,3,5),true,(152093/200000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 40, 430],⟨areaIndex (1,5,7),true,(424901/1000000)⟩⟩, .regular ⟨.polynomial 49,[34, 21, 29],⟨areaIndex (2,3,5),true,(381543/500000)⟩⟩,
   .regular ⟨.polynomial 3,[451, 20, 7],⟨areaIndex (2,4,9),true,(180477/250000)⟩⟩, .regular ⟨.polynomial 3,[418, 452, 8],⟨areaIndex (2,8,9),false,(511393/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[24, 18, 7],⟨areaIndex (2,5,9),true,(37757/50000)⟩⟩, .regular ⟨.polynomial 51,[43, 19, 433],⟨areaIndex (2,8,9),true,(40411/100000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(40411/100000)⟩, ⟨areaIndex (2,5,9),true,(37757/50000)⟩, ⟨areaIndex (2,8,9),false,(511393/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(180477/250000)⟩, ⟨areaIndex (2,3,5),true,(381543/500000)⟩, ⟨areaIndex (1,5,7),true,(424901/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(152093/200000)⟩, ⟨areaIndex (0,5,7),true,(42473/125000)⟩, ⟨areaIndex (2,3,4),true,(717067/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(12073/62500)⟩, ⟨areaIndex (3,4,7),true,(24979/100000)⟩, ⟨areaIndex (4,8,9),true,(56401/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 51,[2, 20, 434],⟨areaIndex (2,7,8),false,(261613/1000000)⟩⟩, .regular ⟨.polynomial 5,[492, 4, 488, 475, 432],⟨areaIndex (1,2,4),true,(3817/31250)⟩⟩,
   .regular ⟨.polynomial 6,[493, 3, 25, 476, 433],⟨areaIndex (1,2,5),true,(61087/500000)⟩⟩, .regular ⟨.polynomial 86,[1, 461, 477, 11, 424],⟨areaIndex (1,2,3),true,(5877/62500)⟩⟩,
   .regular ⟨.polynomial 87,[475, 13, 9, 448, 21],⟨areaIndex (1,7,9),true,(73639/500000)⟩⟩, .regular ⟨.polynomial 54,[31, 439, 25, 441, 4],⟨areaIndex (5,7,9),true,(199773/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[21, 440, 36, 442, 19],⟨areaIndex (1,7,8),true,(1627/10000)⟩⟩, .regular ⟨.polynomial 73,[462, 47, 7, 448, 21],⟨areaIndex (2,5,8),true,(166287/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 442, 8, 444, 21],⟨areaIndex (2,7,8),true,(165361/1000000)⟩⟩, .regular ⟨.polynomial 55,[1, 443, 9, 445, 8],⟨areaIndex (5,8,9),true,(12673/62500)⟩⟩,
   .regular ⟨.polynomial 12,[13, 444, 30, 21, 12],⟨areaIndex (4,7,9),true,(200447/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 455, 14, 482, 485, 21, 436],⟨areaIndex (2,3,7),true,(113767/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(113767/1000000)⟩, ⟨areaIndex (4,7,9),true,(200447/1000000)⟩, ⟨areaIndex (5,8,9),true,(12673/62500)⟩,
   ⟨areaIndex (2,7,8),true,(165361/1000000)⟩, ⟨areaIndex (2,5,8),true,(166287/1000000)⟩, ⟨areaIndex (1,7,8),true,(1627/10000)⟩,
   ⟨areaIndex (5,7,9),true,(199773/1000000)⟩, ⟨areaIndex (1,7,9),true,(73639/500000)⟩, ⟨areaIndex (1,2,3),true,(5877/62500)⟩,
   ⟨areaIndex (1,2,5),true,(61087/500000)⟩, ⟨areaIndex (1,2,4),true,(3817/31250)⟩, ⟨areaIndex (2,7,8),false,(261613/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 81,[8, 453, 18, 467, 9, 24, 391],⟨areaIndex (1,4,8),true,(30061/250000)⟩⟩, .regular ⟨.polynomial 28,[468, 7, 13, 32, 16, 449, 42],⟨areaIndex (4,8,9),true,(226493/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[22, 450, 463, 5, 471, 49, 393],⟨areaIndex (4,7,8),true,(103161/1000000)⟩⟩, .regular ⟨.polynomial 31,[23, 449, 461, 6, 473, 0, 436],⟨areaIndex (3,7,8),true,(110433/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[20, 450, 42, 37, 4, 6, 18],⟨areaIndex (3,5,7),true,(130563/500000)⟩⟩, .regular ⟨.polynomial 34,[4, 10, 2],⟨areaIndex (1,4,7),true,(77221/200000)⟩⟩,
   .regular ⟨.polynomial 75,[33, 11, 454],⟨areaIndex (1,5,7),true,(436739/1000000)⟩⟩, .regular ⟨.polynomial 36,[0, 14, 13],⟨areaIndex (1,5,9),true,(78379/100000)⟩⟩,
   .regular ⟨.polynomial 65,[13, 15, 454],⟨areaIndex (1,8,9),true,(201489/500000)⟩⟩, .regular ⟨.polynomial 66,[400, 9, 4],⟨areaIndex (2,5,7),false,(532107/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 13, 6],⟨areaIndex (2,3,8),true,(389561/1000000)⟩⟩, .regular ⟨.polynomial 89,[478, 444, 9],⟨areaIndex (2,8,9),false,(63813/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(63813/125000)⟩, ⟨areaIndex (2,3,8),true,(389561/1000000)⟩, ⟨areaIndex (2,5,7),false,(532107/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(201489/500000)⟩, ⟨areaIndex (1,5,9),true,(78379/100000)⟩, ⟨areaIndex (1,5,7),true,(436739/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(77221/200000)⟩, ⟨areaIndex (3,5,7),true,(130563/500000)⟩, ⟨areaIndex (3,7,8),true,(110433/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(103161/1000000)⟩, ⟨areaIndex (4,8,9),true,(226493/1000000)⟩, ⟨areaIndex (1,4,8),true,(30061/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 89,[479, 24, 10],⟨areaIndex (2,4,9),true,(723603/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 16, 461],⟨areaIndex (2,5,7),true,(53081/125000)⟩⟩,
   .regular ⟨.polynomial 85,[0, 46, 20],⟨areaIndex (2,5,9),true,(781201/1000000)⟩⟩, .regular ⟨.polynomial 39,[18, 47, 461],⟨areaIndex (2,8,9),true,(415141/1000000)⟩⟩,
   .support 69 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [35, 6] ⟨areaIndex (0,2,5),true,(163047/1000000)⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[47, 465, 507, 45, 520, 26, 505],⟨areaIndex (1,2,8),true,(48597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[457, 40, 12, 501, 504, 488, 5],⟨areaIndex (2,7,9),true,(158587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[410, 14, 5, 19, 410],⟨areaIndex (3,5,7),false,(73717/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[453, 18, 4, 487, 29, 500, 12],⟨areaIndex (1,5,8),true,(186257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,9, false⟩,[454, 19, 5, 488, 454],⟨areaIndex (4,8,9),false,(5029/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,5,9, false⟩,[455, 20, 6, 489, 454, 474],⟨areaIndex (5,8,9),false,(153243/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 471, 26, 27, 43, 484, 45],⟨areaIndex (3,4,8),true,(25107/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(25107/100000)⟩, ⟨areaIndex (5,8,9),false,(153243/500000)⟩, ⟨areaIndex (4,8,9),false,(5029/15625)⟩,
   ⟨areaIndex (1,5,8),true,(186257/1000000)⟩, ⟨areaIndex (3,5,7),false,(73717/200000)⟩, ⟨areaIndex (2,7,9),true,(158587/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(48597/500000)⟩, ⟨areaIndex (0,2,5),true,(163047/1000000)⟩, ⟨areaIndex (2,8,9),true,(415141/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(781201/1000000)⟩, ⟨areaIndex (2,5,7),true,(53081/125000)⟩, ⟨areaIndex (2,4,9),true,(723603/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[14, 472, 27, 28, 11, 476, 25],⟨areaIndex (4,8,9),true,(29599/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[13, 471, 6, 28, 10, 27],⟨areaIndex (5,7,9),true,(205303/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[509, 19, 21],⟨areaIndex (1,3,5),true,(158173/200000)⟩⟩, .regular ⟨.polynomial 48,[6, 32, 475],⟨areaIndex (1,5,7),true,(441957/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[17, 495, 4],⟨areaIndex (2,3,4),true,(733631/1000000)⟩⟩, .regular ⟨.polynomial 3,[496, 13, 4],⟨areaIndex (2,4,9),true,(744933/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[463, 497, 5],⟨areaIndex (2,8,9),false,(100041/200000)⟩⟩, .regular ⟨.polynomial 4,[17, 12, 5],⟨areaIndex (2,5,9),true,(394269/500000)⟩⟩,
   .regular ⟨.polynomial 51,[35, 13, 478],⟨areaIndex (2,8,9),true,(104237/250000)⟩⟩, .regular ⟨.polynomial 51,[2, 14, 479],⟨areaIndex (2,7,8),false,(124309/500000)⟩⟩,
   .regular ⟨.polynomial 5,[537, 4, 533, 520, 477],⟨areaIndex (1,2,4),true,(12523/100000)⟩⟩, .regular ⟨.polynomial 6,[538, 3, 18, 521, 478],⟨areaIndex (1,2,5),true,(127517/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(127517/1000000)⟩, ⟨areaIndex (1,2,4),true,(12523/100000)⟩, ⟨areaIndex (2,7,8),false,(124309/500000)⟩,
   ⟨areaIndex (2,8,9),true,(104237/250000)⟩, ⟨areaIndex (2,5,9),true,(394269/500000)⟩, ⟨areaIndex (2,8,9),false,(100041/200000)⟩,
   ⟨areaIndex (2,4,9),true,(744933/1000000)⟩, ⟨areaIndex (2,3,4),true,(733631/1000000)⟩, ⟨areaIndex (1,5,7),true,(441957/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(158173/200000)⟩, ⟨areaIndex (5,7,9),true,(205303/1000000)⟩, ⟨areaIndex (4,8,9),true,(29599/125000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 86,[1, 506, 522, 7, 469],⟨areaIndex (1,2,3),true,(48117/500000)⟩⟩, .regular ⟨.polynomial 87,[520, 11, 9, 493, 17],⟨areaIndex (1,7,9),true,(81657/500000)⟩⟩,
   .regular ⟨.polynomial 90,[38, 12, 24, 494, 18],⟨areaIndex (2,7,9),true,(85257/500000)⟩⟩, .regular ⟨.polynomial 54,[25, 485, 0, 487, 5],⟨areaIndex (5,7,9),true,(22263/100000)⟩⟩,
   .regular ⟨.polynomial 91,[22, 15, 31, 507, 9],⟨areaIndex (1,4,8),true,(120933/1000000)⟩⟩, .regular ⟨.polynomial 92,[0, 43, 32, 494, 19],⟨areaIndex (1,5,8),true,(192627/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[0, 488, 33, 490, 19],⟨areaIndex (1,7,8),true,(18073/100000)⟩⟩, .regular ⟨.polynomial 73,[510, 45, 10, 496, 21],⟨areaIndex (2,5,8),true,(89533/500000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 490, 11, 492, 21],⟨areaIndex (2,7,8),true,(90427/500000)⟩⟩, .regular ⟨.polynomial 12,[15, 491, 6, 20, 14],⟨areaIndex (4,7,9),true,(10961/50000)⟩⟩,
   .regular ⟨.polynomial 81,[9, 499, 19, 513, 10, 22, 437],⟨areaIndex (1,4,8),true,(126257/1000000)⟩⟩, .regular ⟨.polynomial 63,[18, 495, 508, 2, 516, 43, 438],⟨areaIndex (4,7,8),true,(106653/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(106653/1000000)⟩, ⟨areaIndex (1,4,8),true,(126257/1000000)⟩, ⟨areaIndex (4,7,9),true,(10961/50000)⟩,
   ⟨areaIndex (2,7,8),true,(90427/500000)⟩, ⟨areaIndex (2,5,8),true,(89533/500000)⟩, ⟨areaIndex (1,7,8),true,(18073/100000)⟩,
   ⟨areaIndex (1,5,8),true,(192627/1000000)⟩, ⟨areaIndex (1,4,8),true,(120933/1000000)⟩, ⟨areaIndex (5,7,9),true,(22263/100000)⟩,
   ⟨areaIndex (2,7,9),true,(85257/500000)⟩, ⟨areaIndex (1,7,9),true,(81657/500000)⟩, ⟨areaIndex (1,2,3),true,(48117/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 34,[1, 5, 0],⟨areaIndex (1,4,7),true,(10341/25000)⟩⟩, .regular ⟨.polynomial 93,[0, 11, 3],⟨areaIndex (1,4,9),true,(398087/500000)⟩⟩,
   .regular ⟨.polynomial 36,[486, 12, 10],⟨areaIndex (1,5,7),false,(588541/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 12, 497],⟨areaIndex (2,8,9),true,(27773/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[1, 500, 9, 10, 2, 504, 6],⟨areaIndex (4,8,9),true,(9817/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[486, 0, 1, 520, 486],⟨areaIndex (2,8,9),false,(122893/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,5,9, false⟩,[487, 1, 2, 521, 486, 506],⟨areaIndex (5,8,9),false,(54231/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,8, true⟩,[1, 501, 16, 10, 11, 0],⟨areaIndex (5,7,8),false,(45961/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(45961/500000)⟩, ⟨areaIndex (5,8,9),false,(54231/200000)⟩, ⟨areaIndex (2,8,9),false,(122893/250000)⟩,
   ⟨areaIndex (4,8,9),true,(9817/40000)⟩, ⟨areaIndex (2,8,9),true,(27773/62500)⟩, ⟨areaIndex (1,5,7),false,(588541/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(398087/500000)⟩, ⟨areaIndex (1,4,7),true,(10341/25000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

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
  exact false_of_endpoints (l := 504) (u := 0)
    (index := areaIndex (5,7,8)) (low := (93/1000))
    (high := (45961/500000)) hb41
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmmStage0
