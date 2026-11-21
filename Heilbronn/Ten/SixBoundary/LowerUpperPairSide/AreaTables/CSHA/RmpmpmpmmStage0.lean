module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmpmmStage0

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
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,5,9),false,(76497038633/78500000000)⟩, ⟨areaIndex (1,4,9),false,(447083/500000)⟩,
   ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩, ⟨areaIndex (1,3,4),false,(447083/500000)⟩, ⟨areaIndex (0,5,9),false,(878701/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(10909519949/12500000000)⟩, ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,9),false,(28603284870041/39250000000000)⟩, ⟨areaIndex (0,1,3),false,(204024386513/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(52917/500000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(9391223549/100000000000)⟩,
   ⟨areaIndex (0,1,9),true,(20199922179/200000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(52917/500000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (9391223549/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,3,4) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (1,4,9) 8

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,4,5,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 5 7 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 9 1 2 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 9 1 4 5 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 3 4 5 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 4 7 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 3 5 7 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 4 0 5 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 4 3 5 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 5 0 1 3 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 5 1 3 7 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 5 7 0 4 8 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 0 4 5 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 8 9 1 3 4 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 8 9 1 3 5 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,1,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,4,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,5,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,5,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,2,4,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,5,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,7,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,1,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,5,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,2,4) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,4,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,8,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 1 4 5 7 8 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 1 7 2 3 5 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 8 1 3 4 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 3 7 1 2 4 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 5 9 0 1 4 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,3,4,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,4,7,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def terms53 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .fan (1,3,5) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 1 8 0 4 5 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 4 1 3 7 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,3,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def terms61 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms62 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation63 : Relation := .six 7 8 1 3 4 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 4 8 0 1 5 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (1,4,7,8)

def clause65 : Clause := [(relation65.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   clause61_holds S hs,
   clause62_holds S hs,
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 52, 15],⟨areaIndex (0,4,7),false,(343381/500000)⟩⟩, .regular ⟨.polynomial 1,[7, 57, 15],⟨areaIndex (0,8,9),false,(343381/500000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 54, 14],⟨areaIndex (0,5,7),false,(692701/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 49, 28],⟨areaIndex (1,4,7),false,(354083/500000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 45, 28],⟨areaIndex (1,3,8),false,(354083/500000)⟩⟩, .regular ⟨.polynomial 5,[7, 46, 19],⟨areaIndex (1,8,9),false,(354083/500000)⟩⟩,
   .regular ⟨.polynomial 6,[73, 60, 70, 68, 15],⟨areaIndex (0,2,5),true,(2011/20000)⟩⟩, .regular ⟨.polynomial 7,[64, 58, 63, 61, 13],⟨areaIndex (0,5,8),true,(103681/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[75, 36, 1, 57, 16],⟨areaIndex (1,2,5),true,(53237/500000)⟩⟩, .regular ⟨.polynomial 9,[70, 55, 69, 56, 19],⟨areaIndex (3,5,7),true,(693/6250)⟩⟩,
   .regular ⟨.polynomial 10,[74, 38, 64, 1, 11],⟨areaIndex (0,2,5),true,(142059/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 23, 65, 24, 8],⟨areaIndex (5,8,9),true,(53547/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(53547/500000)⟩, ⟨areaIndex (0,2,5),true,(142059/1000000)⟩, ⟨areaIndex (3,5,7),true,(693/6250)⟩,
   ⟨areaIndex (1,2,5),true,(53237/500000)⟩, ⟨areaIndex (0,5,8),true,(103681/1000000)⟩, ⟨areaIndex (0,2,5),true,(2011/20000)⟩,
   ⟨areaIndex (1,8,9),false,(354083/500000)⟩, ⟨areaIndex (1,3,8),false,(354083/500000)⟩, ⟨areaIndex (1,4,7),false,(354083/500000)⟩,
   ⟨areaIndex (0,5,7),false,(692701/1000000)⟩, ⟨areaIndex (0,8,9),false,(343381/500000)⟩, ⟨areaIndex (0,4,7),false,(343381/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45, 34, 40, 38, 12],⟨areaIndex (4,5,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 13,[76, 41, 67, 62, 14],⟨areaIndex (0,2,9),true,(1727/12500)⟩⟩,
   .regular ⟨.polynomial 14,[72, 1, 68, 37, 20],⟨areaIndex (3,5,9),true,(51957/500000)⟩⟩, .regular ⟨.polynomial 15,[69, 26, 67, 3, 13],⟨areaIndex (5,7,9),true,(54241/500000)⟩⟩,
   .regular ⟨.polynomial 16,[29, 71, 27, 73, 0, 72, 15],⟨areaIndex (5,8,9),true,(7579/62500)⟩⟩, .regular ⟨.polynomial 17,[67, 68, 48, 80, 58, 3, 23],⟨areaIndex (1,2,8),true,(114673/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[61, 69, 35, 81, 59, 72, 24],⟨areaIndex (1,5,8),true,(59273/500000)⟩⟩, .regular ⟨.polynomial 19,[36, 63, 2, 67, 6, 64, 22],⟨areaIndex (4,8,9),true,(120139/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[36, 64, 31, 68, 0, 66, 15],⟨areaIndex (4,7,9),true,(11913/100000)⟩⟩, .regular ⟨.polynomial 21,[34, 65, 32, 68, 4, 67, 16],⟨areaIndex (5,7,9),true,(119277/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 87, 73, 65, 76, 63, 24],⟨areaIndex (0,5,8),true,(29889/250000)⟩⟩, .regular ⟨.polynomial 23,[13, 64, 36, 71, 44, 66, 19],⟨areaIndex (3,5,8),true,(119599/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(119599/1000000)⟩, ⟨areaIndex (0,5,8),true,(29889/250000)⟩, ⟨areaIndex (5,7,9),true,(119277/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(11913/100000)⟩, ⟨areaIndex (4,8,9),true,(120139/1000000)⟩, ⟨areaIndex (1,5,8),true,(59273/500000)⟩,
   ⟨areaIndex (1,2,8),true,(114673/1000000)⟩, ⟨areaIndex (5,8,9),true,(7579/62500)⟩, ⟨areaIndex (5,7,9),true,(54241/500000)⟩,
   ⟨areaIndex (3,5,9),true,(51957/500000)⟩, ⟨areaIndex (0,2,9),true,(1727/12500)⟩, ⟨areaIndex (4,5,9),true,(93731/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[90, 54, 70, 13, 84, 15, 24],⟨areaIndex (0,1,7),true,(26143/250000)⟩⟩, .regular ⟨.polynomial 25,[71, 53, 45, 16, 69, 55, 25],⟨areaIndex (1,7,9),true,(25997/250000)⟩⟩,
   .regular ⟨.polynomial 26,[82, 4, 77, 44, 81, 39, 23],⟨areaIndex (4,8,9),true,(29329/200000)⟩⟩, .regular ⟨.polynomial 27,[84, 38, 14, 80, 82, 40, 32],⟨areaIndex (4,7,8),true,(46607/500000)⟩⟩,
   .regular ⟨.polynomial 28,[76, 39, 70, 47, 74, 1, 22],⟨areaIndex (3,4,7),true,(147037/1000000)⟩⟩, .regular ⟨.polynomial 29,[76, 40, 68, 48, 75, 12, 23],⟨areaIndex (3,5,7),true,(17963/125000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 90, 76],⟨areaIndex (0,1,3),true,(72643/250000)⟩⟩, .regular ⟨.polynomial 31,[87, 84, 3],⟨areaIndex (0,4,7),true,(139607/500000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 85, 45],⟨areaIndex (0,5,7),true,(76389/250000)⟩⟩, .regular ⟨.polynomial 33,[38, 85, 11],⟨areaIndex (0,5,7),false,(83303/125000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 75, 65],⟨areaIndex (1,2,4),true,(300673/1000000)⟩⟩, .regular ⟨.polynomial 35,[16, 72, 48],⟨areaIndex (1,5,7),true,(152273/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(152273/500000)⟩, ⟨areaIndex (1,2,4),true,(300673/1000000)⟩, ⟨areaIndex (0,5,7),false,(83303/125000)⟩,
   ⟨areaIndex (0,5,7),true,(76389/250000)⟩, ⟨areaIndex (0,4,7),true,(139607/500000)⟩, ⟨areaIndex (0,1,3),true,(72643/250000)⟩,
   ⟨areaIndex (3,5,7),true,(17963/125000)⟩, ⟨areaIndex (3,4,7),true,(147037/1000000)⟩, ⟨areaIndex (4,7,8),true,(46607/500000)⟩,
   ⟨areaIndex (4,8,9),true,(29329/200000)⟩, ⟨areaIndex (1,7,9),true,(25997/250000)⟩, ⟨areaIndex (0,1,7),true,(26143/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[73, 10, 47],⟨areaIndex (1,8,9),true,(72497/250000)⟩⟩, .regular ⟨.polynomial 37,[63],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 38,[71],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[45, 18, 91, 7, 106, 4, 88],⟨areaIndex (1,2,7),true,(115129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[46, 13, 91, 96, 107, 5, 89],⟨areaIndex (1,2,8),true,(159387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[7, 54, 94, 18, 96, 28, 20],⟨areaIndex (4,8,9),true,(36411/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[47, 20, 94, 9, 106, 43],⟨areaIndex (1,5,7),false,(145289/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[46, 13, 7, 89, 92, 77, 71],⟨areaIndex (2,7,9),true,(18681/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[46, 2, 7, 85, 109, 99],⟨areaIndex (0,4,8),true,(93729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[47, 3, 8, 86, 109, 102, 99],⟨areaIndex (0,5,8),true,(38877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[48, 4, 9, 87, 109, 52],⟨areaIndex (0,8,9),false,(583727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[49, 5, 10, 88, 51, 91],⟨areaIndex (1,3,8),false,(609439/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(609439/1000000)⟩, ⟨areaIndex (0,8,9),false,(583727/1000000)⟩, ⟨areaIndex (0,5,8),true,(38877/250000)⟩,
   ⟨areaIndex (0,4,8),true,(93729/1000000)⟩, ⟨areaIndex (2,7,9),true,(18681/125000)⟩, ⟨areaIndex (1,5,7),false,(145289/200000)⟩,
   ⟨areaIndex (4,8,9),true,(36411/200000)⟩, ⟨areaIndex (1,2,8),true,(159387/1000000)⟩, ⟨areaIndex (1,2,7),true,(115129/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,8,9),true,(72497/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[50, 6, 11, 89, 50],⟨areaIndex (1,8,9),false,(619111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[6, 62, 86, 30, 97, 75, 20],⟨areaIndex (3,4,8),true,(89379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 61, 24, 87, 98, 0, 73],⟨areaIndex (3,4,7),true,(197683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[2, 62, 25, 88, 98, 27, 36],⟨areaIndex (3,5,7),true,(48797/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[3, 63, 26, 89, 92, 10],⟨areaIndex (4,7,9),true,(33707/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,5,9, true⟩,[4, 64, 27, 90, 91, 36],⟨areaIndex (5,7,9),true,(124617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 2, 84, 90, 121, 23, 118],⟨areaIndex (0,1,7),true,(76887/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[17, 31, 84, 90, 122, 24, 119],⟨areaIndex (0,1,8),true,(56629/500000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 116, 102],⟨areaIndex (0,1,3),true,(169887/500000)⟩⟩, .regular ⟨.polynomial 0,[63, 109, 4],⟨areaIndex (0,4,7),false,(322467/500000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 111, 71],⟨areaIndex (0,5,7),true,(85377/250000)⟩⟩, .regular ⟨.polynomial 2,[64, 111, 5],⟨areaIndex (0,5,7),false,(165271/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(165271/250000)⟩, ⟨areaIndex (0,5,7),true,(85377/250000)⟩, ⟨areaIndex (0,4,7),false,(322467/500000)⟩,
   ⟨areaIndex (0,1,3),true,(169887/500000)⟩, ⟨areaIndex (0,1,8),true,(56629/500000)⟩, ⟨areaIndex (0,1,7),true,(76887/500000)⟩,
   ⟨areaIndex (5,7,9),true,(124617/1000000)⟩, ⟨areaIndex (4,7,9),true,(33707/250000)⟩, ⟨areaIndex (3,5,7),true,(48797/250000)⟩,
   ⟨areaIndex (3,4,7),true,(197683/1000000)⟩, ⟨areaIndex (3,4,8),true,(89379/500000)⟩, ⟨areaIndex (1,8,9),false,(619111/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[19, 101, 91],⟨areaIndex (1,2,4),true,(345387/1000000)⟩⟩, .regular ⟨.polynomial 3,[65, 107, 10],⟨areaIndex (1,4,7),false,(603483/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[94, 18, 9],⟨areaIndex (2,4,9),true,(94319/250000)⟩⟩, .regular ⟨.polynomial 43,[90, 19, 74],⟨areaIndex (2,8,9),true,(41931/125000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 108, 113, 112, 66],⟨areaIndex (1,2,3),true,(13513/125000)⟩⟩, .regular ⟨.polynomial 45,[0, 88, 113, 99, 26],⟨areaIndex (1,3,9),true,(103461/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[20, 12, 120, 79, 6],⟨areaIndex (5,8,9),true,(3967/31250)⟩⟩, .regular ⟨.polynomial 12,[100, 52, 95, 93, 29],⟨areaIndex (4,5,9),true,(25781/250000)⟩⟩,
   .regular ⟨.polynomial 14,[126, 0, 122, 91, 74],⟨areaIndex (3,5,9),true,(106917/1000000)⟩⟩, .regular ⟨.polynomial 15,[123, 80, 121, 2, 22],⟨areaIndex (5,7,9),true,(130793/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[83, 125, 81, 127, 0, 25, 12],⟨areaIndex (5,8,9),true,(66247/500000)⟩⟩, .regular ⟨.polynomial 20,[43, 5, 82, 119, 29, 117, 23],⟨areaIndex (4,7,9),true,(149509/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(149509/1000000)⟩, ⟨areaIndex (5,8,9),true,(66247/500000)⟩, ⟨areaIndex (5,7,9),true,(130793/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(106917/1000000)⟩, ⟨areaIndex (4,5,9),true,(25781/250000)⟩, ⟨areaIndex (5,8,9),true,(3967/31250)⟩,
   ⟨areaIndex (1,3,9),true,(103461/1000000)⟩, ⟨areaIndex (1,2,3),true,(13513/125000)⟩, ⟨areaIndex (2,8,9),true,(41931/125000)⟩,
   ⟨areaIndex (2,4,9),true,(94319/250000)⟩, ⟨areaIndex (1,4,7),false,(603483/1000000)⟩, ⟨areaIndex (1,2,4),true,(345387/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[85, 6, 83, 119, 1, 118, 24],⟨areaIndex (5,7,9),true,(14191/100000)⟩⟩, .regular ⟨.polynomial 23,[21, 114, 86, 121, 94, 116, 11],⟨areaIndex (3,5,8),true,(76669/500000)⟩⟩,
   .regular ⟨.polynomial 46,[87, 114, 85, 117, 1, 115, 12],⟨areaIndex (5,8,9),true,(145127/1000000)⟩⟩, .regular ⟨.polynomial 47,[6, 35, 103, 121, 109, 39, 37],⟨areaIndex (1,7,9),true,(57979/500000)⟩⟩,
   .regular ⟨.polynomial 48,[124, 12, 99, 35, 10, 107, 78],⟨areaIndex (2,3,8),true,(287693/1000000)⟩⟩, .regular ⟨.polynomial 49,[16, 97, 14, 123, 126, 26, 79],⟨areaIndex (2,3,7),true,(47861/500000)⟩⟩,
   .regular ⟨.polynomial 50,[143, 3, 119, 132, 22, 10, 79],⟨areaIndex (0,4,8),true,(46989/500000)⟩⟩, .regular ⟨.polynomial 27,[136, 90, 11, 132, 134, 92, 84],⟨areaIndex (4,7,8),true,(1472/15625)⟩⟩,
   .regular ⟨.polynomial 31,[1, 133, 0],⟨areaIndex (0,4,7),true,(140593/500000)⟩⟩, .regular ⟨.polynomial 33,[86, 133, 8],⟨areaIndex (0,5,7),false,(643791/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[119, 6, 93],⟨areaIndex (1,8,9),true,(150979/500000)⟩⟩, .regular ⟨.polynomial 51,[5, 115, 32],⟨areaIndex (2,3,4),true,(77281/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(77281/200000)⟩, ⟨areaIndex (1,8,9),true,(150979/500000)⟩, ⟨areaIndex (0,5,7),false,(643791/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(140593/500000)⟩, ⟨areaIndex (4,7,8),true,(1472/15625)⟩, ⟨areaIndex (0,4,8),true,(46989/500000)⟩,
   ⟨areaIndex (2,3,7),true,(47861/500000)⟩, ⟨areaIndex (2,3,8),true,(287693/1000000)⟩, ⟨areaIndex (1,7,9),true,(57979/500000)⟩,
   ⟨areaIndex (5,8,9),true,(145127/1000000)⟩, ⟨areaIndex (3,5,8),true,(76669/500000)⟩, ⟨areaIndex (5,7,9),true,(14191/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[116, 40, 12],⟨areaIndex (2,4,9),true,(391957/1000000)⟩⟩, .regular ⟨.polynomial 38,[1],⟨areaIndex (2,4,5),false,(122719/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[92, 14, 138, 5, 153, 25, 135],⟨areaIndex (1,2,7),true,(119893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[93, 45, 138, 8, 154, 26, 136],⟨areaIndex (1,2,8),true,(173681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[6, 101, 141, 42, 143, 20, 16],⟨areaIndex (4,8,9),true,(49921/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[94, 16, 141, 30, 153, 90],⟨areaIndex (1,5,7),false,(698949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[92, 1, 7, 131, 153, 96],⟨areaIndex (0,8,9),false,(564529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[93, 2, 8, 132, 95, 25],⟨areaIndex (1,3,8),false,(295361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[94, 3, 9, 133, 94],⟨areaIndex (1,8,9),false,(300741/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 106, 130, 74, 141, 119, 42],⟨areaIndex (3,4,8),true,(95361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[1, 105, 18, 131, 157, 3],⟨areaIndex (0,7,9),false,(18717/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[2, 106, 19, 132, 143, 1, 118],⟨areaIndex (3,4,7),true,(40953/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(40953/200000)⟩, ⟨areaIndex (0,7,9),false,(18717/50000)⟩, ⟨areaIndex (3,4,8),true,(95361/500000)⟩,
   ⟨areaIndex (1,8,9),false,(300741/500000)⟩, ⟨areaIndex (1,3,8),false,(295361/500000)⟩, ⟨areaIndex (0,8,9),false,(564529/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(698949/1000000)⟩, ⟨areaIndex (4,8,9),true,(49921/250000)⟩, ⟨areaIndex (1,2,8),true,(173681/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(119893/1000000)⟩, ⟨areaIndex (2,4,5),false,(122719/200000)⟩, ⟨areaIndex (2,4,9),true,(391957/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[3, 107, 20, 133, 143, 22, 27],⟨areaIndex (3,5,7),true,(2583/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[59, 0, 127, 19, 164, 40, 161],⟨areaIndex (0,1,7),true,(168909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[60, 24, 127, 21, 165, 41, 162],⟨areaIndex (0,1,8),true,(118303/1000000)⟩⟩, .regular ⟨.polynomial 53,[19, 110],⟨areaIndex (0,4,9),true,(347029/500000)⟩⟩,
   .regular ⟨.polynomial 54,[121, 20],⟨areaIndex (1,3,4),true,(347029/500000)⟩⟩, .regular ⟨.polynomial 55,[21, 112],⟨areaIndex (1,4,9),true,(347029/500000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 162, 148],⟨areaIndex (0,1,3),true,(354909/1000000)⟩⟩, .regular ⟨.polynomial 41,[15, 144, 134],⟨areaIndex (1,2,4),true,(359681/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[108, 150, 8],⟨areaIndex (1,4,7),false,(596401/1000000)⟩⟩, .regular ⟨.polynomial 56,[108, 151, 8],⟨areaIndex (1,5,7),false,(345259/500000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 40, 155, 5, 108],⟨areaIndex (1,2,3),true,(28451/250000)⟩⟩, .regular ⟨.polynomial 45,[0, 130, 6, 141, 68],⟨areaIndex (1,3,9),true,(26051/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(26051/250000)⟩, ⟨areaIndex (1,2,3),true,(28451/250000)⟩, ⟨areaIndex (1,5,7),false,(345259/500000)⟩,
   ⟨areaIndex (1,4,7),false,(596401/1000000)⟩, ⟨areaIndex (1,2,4),true,(359681/1000000)⟩, ⟨areaIndex (0,1,3),true,(354909/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(347029/500000)⟩, ⟨areaIndex (1,3,4),true,(347029/500000)⟩, ⟨areaIndex (0,4,9),true,(347029/500000)⟩,
   ⟨areaIndex (0,1,8),true,(118303/1000000)⟩, ⟨areaIndex (0,1,7),true,(168909/1000000)⟩, ⟨areaIndex (3,5,7),true,(2583/12500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 57,[173, 19, 8, 149, 110],⟨areaIndex (0,4,8),true,(95821/1000000)⟩⟩, .regular ⟨.polynomial 12,[142, 40, 137, 135, 71],⟨areaIndex (4,5,9),true,(6503/62500)⟩⟩,
   .regular ⟨.polynomial 14,[168, 0, 164, 133, 116],⟨areaIndex (3,5,9),true,(107213/1000000)⟩⟩, .regular ⟨.polynomial 20,[31, 3, 122, 10, 22, 157, 19],⟨areaIndex (4,7,9),true,(39331/250000)⟩⟩,
   .regular ⟨.polynomial 21,[125, 4, 123, 159, 37, 158, 20],⟨areaIndex (5,7,9),true,(4641/31250)⟩⟩, .regular ⟨.polynomial 23,[16, 154, 126, 12, 134, 156, 8],⟨areaIndex (3,5,8),true,(156953/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[127, 12, 125, 157, 1, 155, 9],⟨areaIndex (5,8,9),true,(147889/1000000)⟩⟩, .regular ⟨.polynomial 47,[4, 28, 143, 161, 149, 79, 77],⟨areaIndex (1,7,9),true,(58279/500000)⟩⟩,
   .regular ⟨.polynomial 58,[173, 33, 6, 17, 170, 157, 122],⟨areaIndex (1,5,8),true,(120231/1000000)⟩⟩, .regular ⟨.polynomial 59,[163, 148, 138, 13, 162, 149, 78],⟨areaIndex (1,7,8),true,(94377/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[17, 54, 141, 30, 10, 149, 120],⟨areaIndex (2,3,8),true,(289279/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 139, 34, 165, 168, 23, 121],⟨areaIndex (2,3,7),true,(99473/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(99473/1000000)⟩, ⟨areaIndex (2,3,8),true,(289279/1000000)⟩, ⟨areaIndex (1,7,8),true,(94377/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(120231/1000000)⟩, ⟨areaIndex (1,7,9),true,(58279/500000)⟩, ⟨areaIndex (5,8,9),true,(147889/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(156953/1000000)⟩, ⟨areaIndex (5,7,9),true,(4641/31250)⟩, ⟨areaIndex (4,7,9),true,(39331/250000)⟩,
   ⟨areaIndex (3,5,9),true,(107213/1000000)⟩, ⟨areaIndex (4,5,9),true,(6503/62500)⟩, ⟨areaIndex (0,4,8),true,(95821/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 27,[177, 131, 10, 173, 20, 133, 125],⟨areaIndex (4,7,8),true,(11789/125000)⟩⟩, .regular ⟨.polynomial 33,[126, 173, 8],⟨areaIndex (0,5,7),false,(637189/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[168, 4, 143],⟨areaIndex (1,3,8),true,(280377/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 7, 134],⟨areaIndex (1,8,9),true,(60787/200000)⟩⟩,
   .regular ⟨.polynomial 51,[4, 156, 28],⟨areaIndex (2,3,4),true,(198619/500000)⟩⟩, .regular ⟨.polynomial 52,[157, 81, 13],⟨areaIndex (2,4,9),true,(99943/250000)⟩⟩,
   .support 61 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [22, 40] ⟨areaIndex (1,2,5),true,(17993/125000)⟩, .support 62 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [29, 32] ⟨areaIndex (0,1,9),true,(107101/1000000)⟩,
   .regular ⟨.polynomial 38,[3],⟨areaIndex (2,4,5),false,(301381/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[135, 40, 180, 20, 196, 25, 178],⟨areaIndex (1,2,8),true,(178251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[8, 143, 183, 84, 30, 20, 18],⟨areaIndex (4,8,9),true,(50791/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[133, 0, 7, 172, 3, 137],⟨areaIndex (0,8,9),false,(559353/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(559353/1000000)⟩, ⟨areaIndex (4,8,9),true,(50791/250000)⟩, ⟨areaIndex (1,2,8),true,(178251/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(301381/500000)⟩, ⟨areaIndex (0,1,9),true,(107101/1000000)⟩, ⟨areaIndex (1,2,5),true,(17993/125000)⟩,
   ⟨areaIndex (2,4,9),true,(99943/250000)⟩, ⟨areaIndex (2,3,4),true,(198619/500000)⟩, ⟨areaIndex (1,8,9),true,(60787/200000)⟩,
   ⟨areaIndex (1,3,8),true,(280377/1000000)⟩, ⟨areaIndex (0,5,7),false,(637189/1000000)⟩, ⟨areaIndex (4,7,8),true,(11789/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[134, 1, 8, 173, 136, 24],⟨areaIndex (1,3,8),false,(146791/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[135, 2, 9, 174, 135],⟨areaIndex (1,8,9),false,(299001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[28, 147, 16, 17, 33, 160, 38],⟨areaIndex (3,4,8),true,(193411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[1, 146, 19, 17, 7, 3],⟨areaIndex (0,7,9),false,(367431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[2, 147, 20, 18, 35, 1, 159],⟨areaIndex (3,4,7),true,(103023/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[3, 148, 21, 19, 184, 23, 26],⟨areaIndex (3,5,7),true,(208163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[100, 0, 168, 18, 205, 35, 202],⟨areaIndex (0,1,7),true,(34713/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[101, 25, 168, 20, 206, 36, 203],⟨areaIndex (0,1,8),true,(23971/200000)⟩⟩,
   .regular ⟨.polynomial 53,[19, 151],⟨areaIndex (0,4,9),true,(347081/500000)⟩⟩, .regular ⟨.polynomial 54,[162, 20],⟨areaIndex (1,3,4),true,(347081/500000)⟩⟩,
   .regular ⟨.polynomial 55,[21, 153],⟨areaIndex (1,4,9),true,(347081/500000)⟩⟩, .regular ⟨.polynomial 39,[4, 203, 189],⟨areaIndex (0,1,3),true,(71913/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(71913/200000)⟩, ⟨areaIndex (1,4,9),true,(347081/500000)⟩, ⟨areaIndex (1,3,4),true,(347081/500000)⟩,
   ⟨areaIndex (0,4,9),true,(347081/500000)⟩, ⟨areaIndex (0,1,8),true,(23971/200000)⟩, ⟨areaIndex (0,1,7),true,(34713/200000)⟩,
   ⟨areaIndex (3,5,7),true,(208163/1000000)⟩, ⟨areaIndex (3,4,7),true,(103023/500000)⟩, ⟨areaIndex (0,7,9),false,(367431/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(193411/1000000)⟩, ⟨areaIndex (1,8,9),false,(299001/500000)⟩, ⟨areaIndex (1,3,8),false,(146791/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 41,[14, 185, 175],⟨areaIndex (1,2,4),true,(364251/1000000)⟩⟩, .regular ⟨.polynomial 3,[149, 191, 8],⟨areaIndex (1,4,7),false,(7439/12500)⟩⟩,
   .regular ⟨.polynomial 56,[149, 192, 8],⟨areaIndex (1,5,7),false,(137799/200000)⟩⟩, .regular ⟨.polynomial 44,[2, 39, 196, 5, 149],⟨areaIndex (1,2,3),true,(114647/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 171, 6, 182, 109],⟨areaIndex (1,3,9),true,(52163/500000)⟩⟩, .regular ⟨.polynomial 57,[214, 18, 8, 190, 151],⟨areaIndex (0,4,8),true,(24061/250000)⟩⟩,
   .regular ⟨.polynomial 12,[183, 39, 178, 176, 112],⟨areaIndex (4,5,9),true,(104139/1000000)⟩⟩, .regular ⟨.polynomial 14,[209, 0, 205, 174, 157],⟨areaIndex (3,5,9),true,(53621/500000)⟩⟩,
   .regular ⟨.polynomial 20,[31, 3, 163, 10, 21, 198, 19],⟨areaIndex (4,7,9),true,(158883/1000000)⟩⟩, .regular ⟨.polynomial 21,[166, 4, 164, 200, 38, 199, 20],⟨areaIndex (5,7,9),true,(149869/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 195, 167, 12, 175, 197, 8],⟨areaIndex (3,5,8),true,(78773/500000)⟩⟩, .regular ⟨.polynomial 46,[168, 12, 166, 198, 1, 196, 9],⟨areaIndex (5,8,9),true,(37109/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(37109/250000)⟩, ⟨areaIndex (3,5,8),true,(78773/500000)⟩, ⟨areaIndex (5,7,9),true,(149869/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(158883/1000000)⟩, ⟨areaIndex (3,5,9),true,(53621/500000)⟩, ⟨areaIndex (4,5,9),true,(104139/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(24061/250000)⟩, ⟨areaIndex (1,3,9),true,(52163/500000)⟩, ⟨areaIndex (1,2,3),true,(114647/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(137799/200000)⟩, ⟨areaIndex (1,4,7),false,(7439/12500)⟩, ⟨areaIndex (1,2,4),true,(364251/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 58,[213, 32, 5, 16, 210, 197, 162],⟨areaIndex (1,5,8),true,(120639/1000000)⟩⟩, .regular ⟨.polynomial 59,[203, 188, 178, 12, 34, 189, 118],⟨areaIndex (1,7,8),true,(11893/125000)⟩⟩,
   .regular ⟨.polynomial 25,[204, 186, 178, 31, 9, 188, 120],⟨areaIndex (1,7,9),true,(11801/100000)⟩⟩, .regular ⟨.polynomial 48,[17, 95, 182, 29, 10, 190, 161],⟨areaIndex (2,3,8),true,(144903/500000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 180, 34, 206, 209, 23, 162],⟨areaIndex (2,3,7),true,(50447/500000)⟩⟩, .regular ⟨.polynomial 27,[218, 172, 10, 214, 20, 174, 166],⟨areaIndex (4,7,8),true,(94333/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[20, 173, 185, 4, 13, 0, 164],⟨areaIndex (3,7,8),true,(93099/1000000)⟩⟩, .regular ⟨.polynomial 33,[168, 215, 9],⟨areaIndex (0,5,7),false,(79479/125000)⟩⟩,
   .regular ⟨.polynomial 60,[210, 6, 1],⟨areaIndex (1,3,8),true,(281243/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 6, 176],⟨areaIndex (1,8,9),true,(153077/500000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 198, 29],⟨areaIndex (2,3,4),true,(19997/50000)⟩⟩, .regular ⟨.polynomial 52,[199, 123, 14],⟨areaIndex (2,4,9),true,(401331/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(401331/1000000)⟩, ⟨areaIndex (2,3,4),true,(19997/50000)⟩, ⟨areaIndex (1,8,9),true,(153077/500000)⟩,
   ⟨areaIndex (1,3,8),true,(281243/1000000)⟩, ⟨areaIndex (0,5,7),false,(79479/125000)⟩, ⟨areaIndex (3,7,8),true,(93099/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(94333/1000000)⟩, ⟨areaIndex (2,3,7),true,(50447/500000)⟩, ⟨areaIndex (2,3,8),true,(144903/500000)⟩,
   ⟨areaIndex (1,7,9),true,(11801/100000)⟩, ⟨areaIndex (1,7,8),true,(11893/125000)⟩, ⟨areaIndex (1,5,8),true,(120639/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.support 61 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [23, 39] ⟨areaIndex (1,2,5),true,(14963/100000)⟩, .support 62 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [30, 33] ⟨areaIndex (0,1,9),true,(4449/40000)⟩,
   .regular ⟨.polynomial 38,[3],⟨areaIndex (2,4,5),false,(30003/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[177, 40, 222, 21, 238, 26, 220],⟨areaIndex (1,2,8),true,(2808/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[8, 185, 225, 126, 31, 21, 19],⟨areaIndex (4,8,9),true,(203827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[175, 0, 7, 214, 3, 179],⟨areaIndex (0,8,9),false,(557687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[176, 1, 8, 215, 178, 25],⟨areaIndex (1,3,8),false,(586489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[177, 2, 9, 216, 177],⟨areaIndex (1,8,9),false,(597339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[29, 189, 18, 19, 34, 202, 39],⟨areaIndex (3,4,8),true,(96969/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[1, 188, 18, 19, 7, 3],⟨areaIndex (0,7,9),false,(91179/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[2, 189, 19, 20, 36, 1, 201],⟨areaIndex (3,4,7),true,(25817/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[3, 190, 20, 21, 226, 24, 27],⟨areaIndex (3,5,7),true,(52133/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(52133/250000)⟩, ⟨areaIndex (3,4,7),true,(25817/125000)⟩, ⟨areaIndex (0,7,9),false,(91179/250000)⟩,
   ⟨areaIndex (3,4,8),true,(96969/500000)⟩, ⟨areaIndex (1,8,9),false,(597339/1000000)⟩, ⟨areaIndex (1,3,8),false,(586489/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(557687/1000000)⟩, ⟨areaIndex (4,8,9),true,(203827/1000000)⟩, ⟨areaIndex (1,2,8),true,(2808/15625)⟩,
   ⟨areaIndex (2,4,5),false,(30003/50000)⟩, ⟨areaIndex (0,1,9),true,(4449/40000)⟩, ⟨areaIndex (1,2,5),true,(14963/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[142, 0, 210, 19, 247, 36, 244],⟨areaIndex (0,1,7),true,(174997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[143, 26, 210, 21, 248, 37, 245],⟨areaIndex (0,1,8),true,(30083/250000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 193],⟨areaIndex (0,4,9),true,(694183/1000000)⟩⟩, .regular ⟨.polynomial 54,[20, 21],⟨areaIndex (1,3,4),true,(347141/500000)⟩⟩,
   .regular ⟨.polynomial 55,[22, 195],⟨areaIndex (1,4,9),true,(694183/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 245, 231],⟨areaIndex (0,1,3),true,(360997/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 227, 217],⟨areaIndex (1,2,4),true,(22857/62500)⟩⟩, .regular ⟨.polynomial 3,[191, 233, 8],⟨areaIndex (1,4,7),false,(59463/100000)⟩⟩,
   .regular ⟨.polynomial 56,[191, 234, 8],⟨areaIndex (1,5,7),false,(344313/500000)⟩⟩, .regular ⟨.polynomial 44,[2, 40, 238, 5, 191],⟨areaIndex (1,2,3),true,(114879/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 213, 6, 224, 151],⟨areaIndex (1,3,9),true,(104371/1000000)⟩⟩, .regular ⟨.polynomial 57,[256, 18, 8, 232, 193],⟨areaIndex (0,4,8),true,(3853/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(3853/40000)⟩, ⟨areaIndex (1,3,9),true,(104371/1000000)⟩, ⟨areaIndex (1,2,3),true,(114879/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(344313/500000)⟩, ⟨areaIndex (1,4,7),false,(59463/100000)⟩, ⟨areaIndex (1,2,4),true,(22857/62500)⟩,
   ⟨areaIndex (0,1,3),true,(360997/1000000)⟩, ⟨areaIndex (1,4,9),true,(694183/1000000)⟩, ⟨areaIndex (1,3,4),true,(347141/500000)⟩,
   ⟨areaIndex (0,4,9),true,(694183/1000000)⟩, ⟨areaIndex (0,1,8),true,(30083/250000)⟩, ⟨areaIndex (0,1,7),true,(174997/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 12,[225, 40, 220, 218, 154],⟨areaIndex (4,5,9),true,(26037/250000)⟩⟩, .regular ⟨.polynomial 14,[251, 0, 247, 216, 199],⟨areaIndex (3,5,9),true,(26811/250000)⟩⟩,
   .regular ⟨.polynomial 20,[32, 3, 205, 10, 21, 240, 19],⟨areaIndex (4,7,9),true,(159201/1000000)⟩⟩, .regular ⟨.polynomial 21,[208, 4, 206, 242, 39, 241, 20],⟨areaIndex (5,7,9),true,(30027/200000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 237, 209, 12, 33, 239, 8],⟨areaIndex (3,5,8),true,(157769/1000000)⟩⟩, .regular ⟨.polynomial 46,[210, 12, 208, 240, 1, 238, 9],⟨areaIndex (5,8,9),true,(148603/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[255, 32, 5, 16, 252, 239, 204],⟨areaIndex (1,5,8),true,(60467/500000)⟩⟩, .regular ⟨.polynomial 59,[245, 230, 36, 12, 34, 231, 160],⟨areaIndex (1,7,8),true,(19099/200000)⟩⟩,
   .regular ⟨.polynomial 25,[246, 228, 220, 31, 9, 230, 162],⟨areaIndex (1,7,9),true,(118607/1000000)⟩⟩, .regular ⟨.polynomial 48,[17, 137, 224, 29, 10, 232, 203],⟨areaIndex (2,3,8),true,(290007/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 222, 34, 248, 251, 23, 204],⟨areaIndex (2,3,7),true,(101259/1000000)⟩⟩, .regular ⟨.polynomial 27,[260, 214, 10, 256, 20, 216, 208],⟨areaIndex (4,7,8),true,(1474/15625)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(1474/15625)⟩, ⟨areaIndex (2,3,7),true,(101259/1000000)⟩, ⟨areaIndex (2,3,8),true,(290007/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(118607/1000000)⟩, ⟨areaIndex (1,7,8),true,(19099/200000)⟩, ⟨areaIndex (1,5,8),true,(60467/500000)⟩,
   ⟨areaIndex (5,8,9),true,(148603/1000000)⟩, ⟨areaIndex (3,5,8),true,(157769/1000000)⟩, ⟨areaIndex (5,7,9),true,(30027/200000)⟩,
   ⟨areaIndex (4,7,9),true,(159201/1000000)⟩, ⟨areaIndex (3,5,9),true,(26811/250000)⟩, ⟨areaIndex (4,5,9),true,(26037/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 63,[20, 215, 227, 4, 13, 0, 206],⟨areaIndex (3,7,8),true,(46577/500000)⟩⟩, .regular ⟨.polynomial 33,[210, 257, 9],⟨areaIndex (0,5,7),false,(317783/500000)⟩⟩,
   .regular ⟨.polynomial 60,[252, 6, 1],⟨areaIndex (1,3,8),true,(281649/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 6, 218],⟨areaIndex (1,8,9),true,(153551/500000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 240, 29],⟨areaIndex (2,3,4),true,(80159/200000)⟩⟩, .regular ⟨.polynomial 52,[241, 165, 14],⟨areaIndex (2,4,9),true,(401649/1000000)⟩⟩,
   .support 61 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [23, 39] ⟨areaIndex (1,2,5),true,(37799/250000)⟩, .support 62 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [30, 33] ⟨areaIndex (0,1,9),true,(112607/1000000)⟩,
   .regular ⟨.polynomial 38,[3],⟨areaIndex (2,4,5),false,(119841/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[219, 40, 264, 21, 280, 26, 262],⟨areaIndex (1,2,8),true,(180179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[8, 227, 267, 168, 31, 21, 19],⟨areaIndex (4,8,9),true,(40791/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[217, 0, 7, 256, 3, 221],⟨areaIndex (0,8,9),false,(55723/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(55723/100000)⟩, ⟨areaIndex (4,8,9),true,(40791/200000)⟩, ⟨areaIndex (1,2,8),true,(180179/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(119841/200000)⟩, ⟨areaIndex (0,1,9),true,(112607/1000000)⟩, ⟨areaIndex (1,2,5),true,(37799/250000)⟩,
   ⟨areaIndex (2,4,9),true,(401649/1000000)⟩, ⟨areaIndex (2,3,4),true,(80159/200000)⟩, ⟨areaIndex (1,8,9),true,(153551/500000)⟩,
   ⟨areaIndex (1,3,8),true,(281649/1000000)⟩, ⟨areaIndex (0,5,7),false,(317783/500000)⟩, ⟨areaIndex (3,7,8),true,(46577/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[218, 1, 8, 257, 220, 25],⟨areaIndex (1,3,8),false,(146589/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[219, 2, 9, 258, 219],⟨areaIndex (1,8,9),false,(597211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[29, 231, 18, 19, 34, 244, 39],⟨areaIndex (3,4,8),true,(97071/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[1, 230, 18, 19, 7, 3],⟨areaIndex (0,7,9),false,(363819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[2, 231, 19, 20, 36, 1, 243],⟨areaIndex (3,4,7),true,(646/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[3, 232, 20, 21, 268, 24, 27],⟨areaIndex (3,5,7),true,(4173/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[184, 0, 252, 19, 289, 36, 286],⟨areaIndex (0,1,7),true,(175437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[185, 26, 252, 21, 290, 37, 287],⟨areaIndex (0,1,8),true,(120479/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 235],⟨areaIndex (0,4,9),true,(347093/500000)⟩⟩, .regular ⟨.polynomial 54,[20, 21],⟨areaIndex (1,3,4),true,(34717/50000)⟩⟩,
   .regular ⟨.polynomial 55,[22, 237],⟨areaIndex (1,4,9),true,(347093/500000)⟩⟩, .regular ⟨.polynomial 39,[4, 287, 273],⟨areaIndex (0,1,3),true,(361437/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(361437/1000000)⟩, ⟨areaIndex (1,4,9),true,(347093/500000)⟩, ⟨areaIndex (1,3,4),true,(34717/50000)⟩,
   ⟨areaIndex (0,4,9),true,(347093/500000)⟩, ⟨areaIndex (0,1,8),true,(120479/1000000)⟩, ⟨areaIndex (0,1,7),true,(175437/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(4173/20000)⟩, ⟨areaIndex (3,4,7),true,(646/3125)⟩, ⟨areaIndex (0,7,9),false,(363819/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(97071/500000)⟩, ⟨areaIndex (1,8,9),false,(597211/1000000)⟩, ⟨areaIndex (1,3,8),false,(146589/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 41,[14, 269, 259],⟨areaIndex (1,2,4),true,(366179/1000000)⟩⟩, .regular ⟨.polynomial 3,[233, 275, 8],⟨areaIndex (1,4,7),false,(297223/500000)⟩⟩,
   .regular ⟨.polynomial 56,[233, 276, 8],⟨areaIndex (1,5,7),false,(172127/250000)⟩⟩, .regular ⟨.polynomial 44,[2, 40, 280, 5, 233],⟨areaIndex (1,2,3),true,(57479/500000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 255, 6, 266, 193],⟨areaIndex (1,3,9),true,(104389/1000000)⟩⟩, .regular ⟨.polynomial 20,[29, 0, 244, 7, 18, 279, 16],⟨areaIndex (4,7,9),true,(15927/100000)⟩⟩,
   .regular ⟨.polynomial 21,[247, 1, 245, 281, 36, 280, 17],⟨areaIndex (5,7,9),true,(150199/1000000)⟩⟩, .regular ⟨.polynomial 23,[13, 276, 248, 9, 30, 278, 5],⟨areaIndex (3,5,8),true,(4933/31250)⟩⟩,
   .regular ⟨.polynomial 46,[249, 9, 247, 279, 1, 277, 6],⟨areaIndex (5,8,9),true,(7433/50000)⟩⟩, .regular ⟨.polynomial 58,[294, 29, 44, 13, 291, 278, 243],⟨areaIndex (1,5,8),true,(30263/250000)⟩⟩,
   .regular ⟨.polynomial 59,[284, 269, 33, 9, 31, 270, 199],⟨areaIndex (1,7,8),true,(19127/200000)⟩⟩, .regular ⟨.polynomial 25,[285, 267, 259, 28, 6, 269, 201],⟨areaIndex (1,7,9),true,(118773/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(118773/1000000)⟩, ⟨areaIndex (1,7,8),true,(19127/200000)⟩, ⟨areaIndex (1,5,8),true,(30263/250000)⟩,
   ⟨areaIndex (5,8,9),true,(7433/50000)⟩, ⟨areaIndex (3,5,8),true,(4933/31250)⟩, ⟨areaIndex (5,7,9),true,(150199/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(15927/100000)⟩, ⟨areaIndex (1,3,9),true,(104389/1000000)⟩, ⟨areaIndex (1,2,3),true,(57479/500000)⟩,
   ⟨areaIndex (1,5,7),false,(172127/250000)⟩, ⟨areaIndex (1,4,7),false,(297223/500000)⟩, ⟨areaIndex (1,2,4),true,(366179/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 48,[14, 176, 263, 26, 7, 271, 242],⟨areaIndex (2,3,8),true,(1813/6250)⟩⟩, .regular ⟨.polynomial 49,[12, 261, 31, 287, 290, 20, 243],⟨areaIndex (2,3,7),true,(1267/12500)⟩⟩,
   .regular ⟨.polynomial 64,[306, 27, 296, 283, 30, 259, 243],⟨areaIndex (0,4,8),true,(96443/1000000)⟩⟩, .regular ⟨.polynomial 27,[300, 254, 50, 296, 18, 256, 248],⟨areaIndex (4,7,8),true,(94337/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[18, 255, 267, 5, 11, 0, 246],⟨areaIndex (3,7,8),true,(11647/125000)⟩⟩, .regular ⟨.polynomial 33,[250, 297, 10],⟨areaIndex (0,5,7),false,(317751/500000)⟩⟩,
   .regular ⟨.polynomial 60,[292, 7, 1],⟨areaIndex (1,3,8),true,(281811/1000000)⟩⟩, .regular ⟨.polynomial 36,[8, 7, 258],⟨areaIndex (1,8,9),true,(19213/62500)⟩⟩,
   .regular ⟨.polynomial 51,[6, 280, 27],⟨areaIndex (2,3,4),true,(10027/25000)⟩⟩, .regular ⟨.polynomial 52,[281, 205, 15],⟨areaIndex (2,4,9),true,(200859/500000)⟩⟩,
   .support 61 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [21, 37] ⟨areaIndex (1,2,5),true,(30339/200000)⟩, .support 62 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [28, 31] ⟨areaIndex (0,1,9),true,(28261/250000)⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(28261/250000)⟩, ⟨areaIndex (1,2,5),true,(30339/200000)⟩, ⟨areaIndex (2,4,9),true,(200859/500000)⟩,
   ⟨areaIndex (2,3,4),true,(10027/25000)⟩, ⟨areaIndex (1,8,9),true,(19213/62500)⟩, ⟨areaIndex (1,3,8),true,(281811/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(317751/500000)⟩, ⟨areaIndex (3,7,8),true,(11647/125000)⟩, ⟨areaIndex (4,7,8),true,(94337/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(96443/1000000)⟩, ⟨areaIndex (2,3,7),true,(1267/12500)⟩, ⟨areaIndex (2,3,8),true,(1813/6250)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 38,[3],⟨areaIndex (2,4,5),false,(14973/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[259, 38, 304, 10, 320, 24, 302],⟨areaIndex (1,2,8),true,(22541/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[8, 267, 307, 208, 29, 61, 20],⟨areaIndex (4,8,9),true,(203983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[257, 0, 7, 296, 3, 261],⟨areaIndex (0,8,9),false,(5571/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[258, 1, 8, 297, 260, 23],⟨areaIndex (1,3,8),false,(293163/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[259, 2, 9, 298, 259],⟨areaIndex (1,8,9),false,(597183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[27, 271, 19, 20, 32, 284, 37],⟨areaIndex (3,4,8),true,(194219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[1, 270, 19, 20, 7, 3],⟨areaIndex (0,7,9),false,(181761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[2, 271, 20, 21, 34, 1, 283],⟨areaIndex (3,4,7),true,(103389/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[3, 272, 21, 22, 308, 25, 67],⟨areaIndex (3,5,7),true,(104343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[224, 0, 292, 20, 329, 34, 326],⟨areaIndex (0,1,7),true,(175573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[225, 27, 292, 22, 330, 35, 327],⟨areaIndex (0,1,8),true,(30131/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(30131/250000)⟩, ⟨areaIndex (0,1,7),true,(175573/1000000)⟩, ⟨areaIndex (3,5,7),true,(104343/500000)⟩,
   ⟨areaIndex (3,4,7),true,(103389/500000)⟩, ⟨areaIndex (0,7,9),false,(181761/500000)⟩, ⟨areaIndex (3,4,8),true,(194219/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(597183/1000000)⟩, ⟨areaIndex (1,3,8),false,(293163/500000)⟩, ⟨areaIndex (0,8,9),false,(5571/10000)⟩,
   ⟨areaIndex (4,8,9),true,(203983/1000000)⟩, ⟨areaIndex (1,2,8),true,(22541/125000)⟩, ⟨areaIndex (2,4,5),false,(14973/25000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 53,[20, 275],⟨areaIndex (0,4,9),true,(694187/1000000)⟩⟩, .regular ⟨.polynomial 54,[20, 21],⟨areaIndex (1,3,4),true,(694363/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[22, 277],⟨areaIndex (1,4,9),true,(694187/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 327, 313],⟨areaIndex (0,1,3),true,(361573/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 309, 299],⟨areaIndex (1,2,4),true,(45791/125000)⟩⟩, .regular ⟨.polynomial 3,[273, 315, 8],⟨areaIndex (1,4,7),false,(148597/250000)⟩⟩,
   .regular ⟨.polynomial 56,[273, 316, 8],⟨areaIndex (1,5,7),false,(86059/125000)⟩⟩, .regular ⟨.polynomial 44,[2, 38, 320, 5, 273],⟨areaIndex (1,2,3),true,(22997/200000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 295, 6, 306, 233],⟨areaIndex (1,3,9),true,(20879/200000)⟩⟩, .regular ⟨.polynomial 20,[29, 0, 284, 7, 18, 319, 16],⟨areaIndex (4,7,9),true,(159287/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[287, 1, 285, 321, 37, 320, 17],⟨areaIndex (5,7,9),true,(18777/125000)⟩⟩, .regular ⟨.polynomial 23,[13, 316, 288, 9, 30, 318, 5],⟨areaIndex (3,5,8),true,(39471/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(39471/250000)⟩, ⟨areaIndex (5,7,9),true,(18777/125000)⟩, ⟨areaIndex (4,7,9),true,(159287/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(20879/200000)⟩, ⟨areaIndex (1,2,3),true,(22997/200000)⟩, ⟨areaIndex (1,5,7),false,(86059/125000)⟩,
   ⟨areaIndex (1,4,7),false,(148597/250000)⟩, ⟨areaIndex (1,2,4),true,(45791/125000)⟩, ⟨areaIndex (0,1,3),true,(361573/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(694187/1000000)⟩, ⟨areaIndex (1,3,4),true,(694363/1000000)⟩, ⟨areaIndex (0,4,9),true,(694187/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 46,[289, 9, 287, 319, 1, 317, 6],⟨areaIndex (5,8,9),true,(148677/1000000)⟩⟩, .regular ⟨.polynomial 58,[334, 29, 84, 13, 331, 318, 283],⟨areaIndex (1,5,8),true,(12109/100000)⟩⟩,
   .regular ⟨.polynomial 59,[324, 309, 33, 9, 31, 310, 239],⟨areaIndex (1,7,8),true,(95687/1000000)⟩⟩, .regular ⟨.polynomial 25,[325, 307, 299, 28, 6, 309, 241],⟨areaIndex (1,7,9),true,(59413/500000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 216, 303, 26, 7, 311, 282],⟨areaIndex (2,3,8),true,(36263/125000)⟩⟩, .regular ⟨.polynomial 49,[12, 301, 31, 327, 330, 20, 283],⟨areaIndex (2,3,7),true,(101389/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[346, 27, 336, 323, 30, 299, 283],⟨areaIndex (0,4,8),true,(96487/1000000)⟩⟩, .regular ⟨.polynomial 63,[17, 294, 306, 4, 10, 39, 285],⟨areaIndex (3,7,8),true,(18637/200000)⟩⟩,
   .regular ⟨.polynomial 33,[289, 336, 9],⟨areaIndex (0,5,7),false,(127097/200000)⟩⟩, .regular ⟨.polynomial 60,[331, 6, 1],⟨areaIndex (1,3,8),true,(17617/62500)⟩⟩,
   .regular ⟨.polynomial 36,[7, 6, 297],⟨areaIndex (1,8,9),true,(307513/1000000)⟩⟩, .regular ⟨.polynomial 51,[5, 319, 26],⟨areaIndex (2,3,4),true,(401167/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(401167/1000000)⟩, ⟨areaIndex (1,8,9),true,(307513/1000000)⟩, ⟨areaIndex (1,3,8),true,(17617/62500)⟩,
   ⟨areaIndex (0,5,7),false,(127097/200000)⟩, ⟨areaIndex (3,7,8),true,(18637/200000)⟩, ⟨areaIndex (0,4,8),true,(96487/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(101389/1000000)⟩, ⟨areaIndex (2,3,8),true,(36263/125000)⟩, ⟨areaIndex (1,7,9),true,(59413/500000)⟩,
   ⟨areaIndex (1,7,8),true,(95687/1000000)⟩, ⟨areaIndex (1,5,8),true,(12109/100000)⟩, ⟨areaIndex (5,8,9),true,(148677/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 52,[320, 244, 14],⟨areaIndex (2,4,9),true,(80347/200000)⟩⟩, .support 61 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [20, 36] ⟨areaIndex (1,2,5),true,(151859/1000000)⟩,
   .support 62 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [27, 30] ⟨areaIndex (0,1,9),true,(113183/1000000)⟩, .regular ⟨.polynomial 38,[3],⟨areaIndex (2,4,5),false,(598833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[298, 37, 343, 9, 359, 23, 341],⟨areaIndex (1,2,8),true,(22547/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[8, 306, 346, 247, 28, 100, 19],⟨areaIndex (4,8,9),true,(20399/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[296, 0, 7, 335, 3, 300],⟨areaIndex (0,8,9),false,(27853/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[297, 1, 8, 336, 299, 22],⟨areaIndex (1,3,8),false,(586319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[298, 2, 9, 337, 298],⟨areaIndex (1,8,9),false,(74647/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[26, 310, 18, 19, 31, 323, 36],⟨areaIndex (3,4,8),true,(48561/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[1, 309, 18, 19, 7, 3],⟨areaIndex (0,7,9),false,(181711/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[2, 310, 19, 20, 33, 1, 322],⟨areaIndex (3,4,7),true,(206797/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(206797/1000000)⟩, ⟨areaIndex (0,7,9),false,(181711/500000)⟩, ⟨areaIndex (3,4,8),true,(48561/250000)⟩,
   ⟨areaIndex (1,8,9),false,(74647/125000)⟩, ⟨areaIndex (1,3,8),false,(586319/1000000)⟩, ⟨areaIndex (0,8,9),false,(27853/50000)⟩,
   ⟨areaIndex (4,8,9),true,(20399/100000)⟩, ⟨areaIndex (1,2,8),true,(22547/125000)⟩, ⟨areaIndex (2,4,5),false,(598833/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(113183/1000000)⟩, ⟨areaIndex (1,2,5),true,(151859/1000000)⟩, ⟨areaIndex (2,4,9),true,(80347/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[3, 311, 20, 21, 347, 24, 106],⟨areaIndex (3,5,7),true,(208697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[263, 0, 331, 19, 368, 33, 365],⟨areaIndex (0,1,7),true,(35123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[264, 26, 331, 21, 369, 34, 366],⟨areaIndex (0,1,8),true,(60269/500000)⟩⟩, .regular ⟨.polynomial 54,[19, 59],⟨areaIndex (1,3,4),true,(173593/250000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 364, 350],⟨areaIndex (0,1,3),true,(72323/200000)⟩⟩, .regular ⟨.polynomial 41,[12, 346, 336],⟨areaIndex (1,2,4),true,(45797/125000)⟩⟩,
   .regular ⟨.polynomial 3,[310, 352, 6],⟨areaIndex (1,4,7),false,(594369/1000000)⟩⟩, .regular ⟨.polynomial 56,[310, 353, 6],⟨areaIndex (1,5,7),false,(688461/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 35, 357, 4, 310],⟨areaIndex (1,2,3),true,(57497/500000)⟩⟩, .regular ⟨.polynomial 45,[0, 332, 5, 343, 270],⟨areaIndex (1,3,9),true,(52199/500000)⟩⟩,
   .regular ⟨.polynomial 20,[66, 0, 321, 6, 16, 356, 14],⟨areaIndex (4,7,9),true,(39823/250000)⟩⟩, .regular ⟨.polynomial 21,[324, 1, 322, 358, 34, 357, 15],⟨areaIndex (5,7,9),true,(150221/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(150221/1000000)⟩, ⟨areaIndex (4,7,9),true,(39823/250000)⟩, ⟨areaIndex (1,3,9),true,(52199/500000)⟩,
   ⟨areaIndex (1,2,3),true,(57497/500000)⟩, ⟨areaIndex (1,5,7),false,(688461/1000000)⟩, ⟨areaIndex (1,4,7),false,(594369/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(45797/125000)⟩, ⟨areaIndex (0,1,3),true,(72323/200000)⟩, ⟨areaIndex (1,3,4),true,(173593/250000)⟩,
   ⟨areaIndex (0,1,8),true,(60269/500000)⟩, ⟨areaIndex (0,1,7),true,(35123/200000)⟩, ⟨areaIndex (3,5,7),true,(208697/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 23,[11, 353, 325, 8, 28, 355, 5],⟨areaIndex (3,5,8),true,(78947/500000)⟩⟩, .regular ⟨.polynomial 46,[326, 46, 324, 356, 1, 354, 6],⟨areaIndex (5,8,9),true,(74341/500000)⟩⟩,
   .regular ⟨.polynomial 58,[371, 27, 121, 11, 368, 355, 320],⟨areaIndex (1,5,8),true,(121103/1000000)⟩⟩, .regular ⟨.polynomial 59,[361, 346, 31, 9, 29, 347, 276],⟨areaIndex (1,7,8),true,(19141/200000)⟩⟩,
   .regular ⟨.polynomial 25,[362, 344, 336, 26, 6, 346, 278],⟨areaIndex (1,7,9),true,(29711/250000)⟩⟩, .regular ⟨.polynomial 48,[13, 253, 340, 24, 7, 348, 319],⟨areaIndex (2,3,8),true,(290113/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 338, 29, 364, 367, 18, 320],⟨areaIndex (2,3,7),true,(101397/1000000)⟩⟩, .regular ⟨.polynomial 64,[383, 25, 373, 360, 28, 336, 320],⟨areaIndex (0,4,8),true,(96501/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[16, 331, 343, 4, 10, 76, 322],⟨areaIndex (3,7,8),true,(23297/250000)⟩⟩, .regular ⟨.polynomial 33,[326, 373, 9],⟨areaIndex (0,5,7),false,(15887/25000)⟩⟩,
   .regular ⟨.polynomial 60,[368, 6, 1],⟨areaIndex (1,3,8),true,(281893/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 6, 334],⟨areaIndex (1,8,9),true,(307549/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(307549/1000000)⟩, ⟨areaIndex (1,3,8),true,(281893/1000000)⟩, ⟨areaIndex (0,5,7),false,(15887/25000)⟩,
   ⟨areaIndex (3,7,8),true,(23297/250000)⟩, ⟨areaIndex (0,4,8),true,(96501/1000000)⟩, ⟨areaIndex (2,3,7),true,(101397/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(290113/1000000)⟩, ⟨areaIndex (1,7,9),true,(29711/250000)⟩, ⟨areaIndex (1,7,8),true,(19141/200000)⟩,
   ⟨areaIndex (1,5,8),true,(121103/1000000)⟩, ⟨areaIndex (5,8,9),true,(74341/500000)⟩, ⟨areaIndex (3,5,8),true,(78947/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.support 61 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [18, 32] ⟨areaIndex (1,2,5),true,(15191/100000)⟩, .support 62 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [23, 26] ⟨areaIndex (0,1,9),true,(113227/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[332, 32, 377, 6, 393, 20, 375],⟨areaIndex (1,2,8),true,(180391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[5, 340, 380, 281, 62, 134, 16],⟨areaIndex (4,8,9),true,(25499/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[330, 0, 4, 369, 2, 334],⟨areaIndex (0,8,9),false,(69631/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[331, 1, 5, 370, 333, 19],⟨areaIndex (1,3,8),false,(146579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[332, 2, 6, 371, 332],⟨areaIndex (1,8,9),false,(298587/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[23, 344, 15, 16, 27, 357, 31],⟨areaIndex (3,4,8),true,(194253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[1, 343, 15, 16, 6, 3],⟨areaIndex (0,7,9),false,(36339/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[2, 344, 16, 17, 29, 1, 356],⟨areaIndex (3,4,7),true,(51701/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[3, 345, 17, 18, 381, 21, 140],⟨areaIndex (3,5,7),true,(208701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[297, 0, 365, 16, 402, 30, 399],⟨areaIndex (0,1,7),true,(175627/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(175627/1000000)⟩, ⟨areaIndex (3,5,7),true,(208701/1000000)⟩, ⟨areaIndex (3,4,7),true,(51701/250000)⟩,
   ⟨areaIndex (0,7,9),false,(36339/100000)⟩, ⟨areaIndex (3,4,8),true,(194253/1000000)⟩, ⟨areaIndex (1,8,9),false,(298587/500000)⟩,
   ⟨areaIndex (1,3,8),false,(146579/250000)⟩, ⟨areaIndex (0,8,9),false,(69631/125000)⟩, ⟨areaIndex (4,8,9),true,(25499/125000)⟩,
   ⟨areaIndex (1,2,8),true,(180391/1000000)⟩, ⟨areaIndex (0,1,9),true,(113227/1000000)⟩, ⟨areaIndex (1,2,5),true,(15191/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[298, 23, 365, 18, 403, 31, 400],⟨areaIndex (0,1,8),true,(60271/500000)⟩⟩, .regular ⟨.polynomial 54,[16, 93],⟨areaIndex (1,3,4),true,(1111/1600)⟩⟩,
   .regular ⟨.polynomial 41,[11, 379, 369],⟨areaIndex (1,2,4),true,(366391/1000000)⟩⟩, .regular ⟨.polynomial 56,[342, 385, 4],⟨areaIndex (1,5,7),false,(688457/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 30, 389, 2, 342],⟨areaIndex (1,2,3),true,(57499/500000)⟩⟩, .regular ⟨.polynomial 45,[0, 364, 3, 375, 302],⟨areaIndex (1,3,9),true,(104399/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[98, 0, 353, 4, 14, 388, 12],⟨areaIndex (4,7,9),true,(79647/500000)⟩⟩, .regular ⟨.polynomial 21,[356, 1, 354, 390, 29, 389, 13],⟨areaIndex (5,7,9),true,(150223/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[401, 20, 151, 7, 398, 385, 350],⟨areaIndex (1,5,8),true,(121107/1000000)⟩⟩, .regular ⟨.polynomial 59,[391, 376, 24, 6, 22, 377, 306],⟨areaIndex (1,7,8),true,(95711/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[392, 374, 366, 21, 4, 376, 308],⟨areaIndex (1,7,9),true,(2377/20000)⟩⟩, .regular ⟨.polynomial 64,[411, 19, 401, 388, 21, 364, 348],⟨areaIndex (0,4,8),true,(19301/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(19301/200000)⟩, ⟨areaIndex (1,7,9),true,(2377/20000)⟩, ⟨areaIndex (1,7,8),true,(95711/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(121107/1000000)⟩, ⟨areaIndex (5,7,9),true,(150223/1000000)⟩, ⟨areaIndex (4,7,9),true,(79647/500000)⟩,
   ⟨areaIndex (1,3,9),true,(104399/1000000)⟩, ⟨areaIndex (1,2,3),true,(57499/500000)⟩, ⟨areaIndex (1,5,7),false,(688457/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(366391/1000000)⟩, ⟨areaIndex (1,3,4),true,(1111/1600)⟩, ⟨areaIndex (0,1,8),true,(60271/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 63,[10, 359, 371, 2, 6, 104, 350],⟨areaIndex (3,7,8),true,(93189/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 402, 105],⟨areaIndex (0,4,7),true,(141921/500000)⟩⟩,
   .regular ⟨.polynomial 33,[355, 402, 6],⟨areaIndex (0,5,7),false,(317739/500000)⟩⟩, .regular ⟨.polynomial 60,[397, 5, 2],⟨areaIndex (1,3,8),true,(2819/10000)⟩⟩,
   .support 62 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [16, 19] ⟨areaIndex (0,1,9),true,(2831/25000)⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[359, 10, 405, 3, 420, 14, 402],⟨areaIndex (1,2,7),true,(30533/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[360, 26, 405, 6, 421, 15, 403],⟨areaIndex (1,2,8),true,(45099/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[4, 368, 408, 309, 413, 161, 375],⟨areaIndex (3,8,9),true,(24461/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[16, 369, 10, 11, 18, 382, 22],⟨areaIndex (3,4,8),true,(38851/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[26, 368, 10, 11, 19, 0, 380],⟨areaIndex (3,4,7),true,(103403/500000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 114],⟨areaIndex (1,3,4),true,(86797/125000)⟩⟩, .regular ⟨.polynomial 41,[4, 400, 390],⟨areaIndex (1,2,4),true,(91599/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(91599/250000)⟩, ⟨areaIndex (1,3,4),true,(86797/125000)⟩, ⟨areaIndex (3,4,7),true,(103403/500000)⟩,
   ⟨areaIndex (3,4,8),true,(38851/200000)⟩, ⟨areaIndex (3,8,9),true,(24461/200000)⟩, ⟨areaIndex (1,2,8),true,(45099/250000)⟩,
   ⟨areaIndex (1,2,7),true,(30533/250000)⟩, ⟨areaIndex (0,1,9),true,(2831/25000)⟩, ⟨areaIndex (1,3,8),true,(2819/10000)⟩,
   ⟨areaIndex (0,5,7),false,(317739/500000)⟩, ⟨areaIndex (0,4,7),true,(141921/500000)⟩, ⟨areaIndex (3,7,8),true,(93189/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 3,[364, 406, 2],⟨areaIndex (1,4,7),false,(14859/25000)⟩⟩, .regular ⟨.polynomial 46,[374, 94, 372, 404, 17, 402, 0],⟨areaIndex (5,8,9),true,(29737/200000)⟩⟩,
   .regular ⟨.polynomial 59,[408, 393, 13, 2, 10, 394, 323],⟨areaIndex (1,7,8),true,(95713/1000000)⟩⟩, .regular ⟨.polynomial 64,[427, 35, 417, 404, 10, 380, 364],⟨areaIndex (0,4,8),true,(48253/500000)⟩⟩,
   .regular ⟨.polynomial 65,[405, 1, 120],⟨areaIndex (1,4,7),true,(5661/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[371, 37, 416, 1, 432, 5, 414],⟨areaIndex (1,2,8),true,(180397/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(180397/1000000)⟩, ⟨areaIndex (1,4,7),true,(5661/20000)⟩, ⟨areaIndex (0,4,8),true,(48253/500000)⟩,
   ⟨areaIndex (1,7,8),true,(95713/1000000)⟩, ⟨areaIndex (5,8,9),true,(29737/200000)⟩, ⟨areaIndex (1,4,7),false,(14859/25000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),false,(878701/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(694187/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(85377/250000)⟩, ⟨areaIndex (0,5,8),true,(38877/250000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(91599/250000)⟩, ⟨areaIndex (1,2,7),true,(30533/250000)⟩, ⟨areaIndex (1,2,8),true,(180397/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(86797/125000)⟩, ⟨areaIndex (1,4,7),true,(5661/20000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(694187/1000000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(24461/200000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(150223/1000000)⟩, ⟨areaIndex (5,8,9),true,(29737/200000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmpmmStage0
