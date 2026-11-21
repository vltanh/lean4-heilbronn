module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmmHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((89649/250000),(597329/1000000)), ((21139/200000),(361109/1000000)), ((626163/1000000),(881577/1000000)), ((38039/50000),(907/1000)), ((25139/62500),(671769/1000000)), ((38039/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((649983/1000000),(86617/100000)), ((83277/200000),(667279/1000000)), ((64649/200000),(76051/125000)), ((420027/1000000),(192117/250000)), ((389051/500000),(1)), ((119863/1000000),(233637/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,7,9) false,
   Bracket.fact (6,8,9) false, Bracket.fact (1,5,6) false, Bracket.fact (0,3,6) false,
   Bracket.fact (0,6,7) true, Bracket.fact (1,4,6) true, Bracket.fact (0,4,6) false,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false,
   Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) true,
   Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(125864347437/250000000000)⟩, ⟨areaIndex (3,5,9),false,(403886757/500000000)⟩, ⟨areaIndex (2,3,5),false,(941766841/1000000000)⟩,
   ⟨areaIndex (1,5,7),false,(166200610781/200000000000)⟩, ⟨areaIndex (1,4,7),false,(127400954467/200000000000)⟩, ⟨areaIndex (1,4,5),false,(671769/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(33435583369/50000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,7,9),false,(51546636261/100000000000)⟩, ⟨areaIndex (0,5,7),false,(13889122567/25000000000)⟩, ⟨areaIndex (0,3,5),false,(160351/250000)⟩,
   ⟨areaIndex (0,3,4),false,(3747155803/7812500000)⟩, ⟨areaIndex (0,1,8),false,(425219575383/1000000000000)⟩, ⟨areaIndex (0,1,7),false,(6783100431/12500000000)⟩,
   ⟨areaIndex (0,1,5),false,(57904189259/250000000000)⟩, ⟨areaIndex (0,1,2),false,(231728409589/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,6,7),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(8364273219/62500000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(25139/62500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(38039/50000)⟩,
   ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(16564416631/50000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(38039/50000)⟩,
   ⟨areaIndex (1,3,4),true,(17856119/50000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(55664918229/500000000000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(9192095229/20000000000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(76303592499/125000000000)⟩,
   ⟨areaIndex (0,1,9),true,(38563125979/200000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(10027620947/25000000000)⟩,
   ⟨areaIndex (0,1,2),true,(11880913023/125000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (125864347437/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (403886757/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (941766841/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (166200610781/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (127400954467/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (671769/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (33435583369/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,7,9) false false
      [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12])] (51546636261/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (13889122567/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (160351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (3747155803/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (425219575383/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (6783100431/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (57904189259/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (231728409589/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (8364273219/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (25139/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (38039/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (16564416631/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (38039/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (17856119/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (55664918229/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (9192095229/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (76303592499/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (38563125979/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (10027620947/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (11880913023/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,7) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,4,7) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (3,5,9) 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,4,5,6,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 3 1 2 4 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 3 1 5 7 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 3 2 5 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 3 5 7 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 6 1 3 5 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 7 1 4 5 6

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 7 1 5 6 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 0 8 1 2 3 5

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 0 8 1 3 5 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 1 4 0 3 5 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 5 0 4 6 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 1 8 2 3 5 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 3 5 2 4 7 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 3 5 2 4 8 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 5 7 0 1 3 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 5 7 0 1 4 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 5 7 0 3 4 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 5 7 0 3 6 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 6 8 1 3 5 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,1,4,6)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,1,6,7)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,3,5,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,4,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,2,3,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,3,4,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,3,7,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,4,5,6)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,4,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (1,4,8,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,5,6,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,3,4,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,5,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (3,7,8,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (4,6,7,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (5,7,8,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def terms56 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms57 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms58 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,7)]), ((1),[(1,6,8)]), ((-1),[(6,7,8)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 7 8 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation59 : Relation := .fan (0,1,3) 6

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,1,4) 6

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (0,4,7) 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (1,4,9) 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (2,3,4) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (2,5,7) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (4,6,7) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨1,3,5,7,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨1,5,6,7,8⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨9,1,2,4,7⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 0 8 1 3 5 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 1 3 2 4 7 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 1 3 4 5 7 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 1 4 0 5 7 8

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 2 3 1 5 7 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 4 8 2 3 5 9

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 5 8 1 2 7 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,4,8,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (1,5,7,9)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (0,1,7) 6

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (1,3,5) 8

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (5,6,7) 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 1 3 5 7 8 9

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 1 4 5 6 7 8

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (1,3,5,8)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (1,5,7,8)

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (5,6,7,8)

def clause89 : Clause := [(relation89.index facts true).getD []]

def terms90 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause90 : Clause := [(terms90.index facts).getD []]

theorem clause90_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause90).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms90 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms90,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation91 : Relation := .fan (0,3,5) 8

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .fan (1,4,5) 6

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨3,0,1,5,9⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨5,0,1,6,7⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .fan (1,3,9) 7

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨6,1,4,5,7⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨9,1,2,5,7⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .six 1 3 2 5 7 8

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 1 5 0 4 6 8

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 7 9 1 2 3 5

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .affine (0,1,7,9)

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .six 1 6 0 5 7 8

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .plucker ⟨6,0,1,4,7⟩

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .affine (2,3,7,8)

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .fan (2,3,8) 7

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .plucker ⟨3,1,2,7,8⟩

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .plucker ⟨7,0,1,5,9⟩

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .six 5 8 1 2 3 7

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .fan (0,3,9) 7

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .fan (1,5,7) 8

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .six 7 8 0 1 5 6

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .affine (2,3,5,7)

def clause116 : Clause := [(relation116.index facts true).getD []]

def terms117 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause117 : Clause := [(terms117.index facts).getD []]

theorem clause117_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause117).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms117 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms117,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation118 : Relation := .affine (0,1,3,8)

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .affine (0,2,5,8)

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .affine (0,3,4,8)

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .affine (0,5,7,8)

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .affine (0,5,8,9)

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .affine (3,4,6,8)

def clause123 : Clause := [(relation123.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   clause56_holds S hs,
   clause57_holds S hs,
   clause58_holds S hs,
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   clause90_holds S hs,
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   clause117_holds S hs,
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 55, 22],⟨areaIndex (0,5,8),false,(73913/200000)⟩⟩, .regular ⟨.polynomial 1,[12, 50, 41],⟨areaIndex (1,2,7),false,(127/250)⟩⟩,
   .regular ⟨.polynomial 2,[55, 48, 39],⟨areaIndex (1,2,4),true,(297329/1000000)⟩⟩, .regular ⟨.polynomial 3,[11, 49, 35],⟨areaIndex (1,3,8),false,(60339/125000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 50, 29],⟨areaIndex (1,7,8),false,(90201/200000)⟩⟩, .regular ⟨.polynomial 5,[6, 34, 26],⟨areaIndex (3,5,7),false,(217887/500000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 50, 55, 54, 13],⟨areaIndex (1,4,7),true,(140709/500000)⟩⟩, .regular ⟨.polynomial 7,[54, 51, 0, 52, 12],⟨areaIndex (1,6,7),true,(135037/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[80, 47, 73, 60, 19],⟨areaIndex (0,2,9),true,(94537/1000000)⟩⟩, .regular ⟨.polynomial 9,[63, 48, 61, 50, 20],⟨areaIndex (2,5,9),true,(17417/125000)⟩⟩,
   .regular ⟨.polynomial 10,[81, 50, 75, 59, 21],⟨areaIndex (0,3,7),true,(135551/1000000)⟩⟩, .regular ⟨.polynomial 11,[76, 42, 74, 50, 13],⟨areaIndex (0,3,9),true,(59673/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(59673/125000)⟩, ⟨areaIndex (0,3,7),true,(135551/1000000)⟩, ⟨areaIndex (2,5,9),true,(17417/125000)⟩,
   ⟨areaIndex (0,2,9),true,(94537/1000000)⟩, ⟨areaIndex (1,6,7),true,(135037/1000000)⟩, ⟨areaIndex (1,4,7),true,(140709/500000)⟩,
   ⟨areaIndex (3,5,7),false,(217887/500000)⟩, ⟨areaIndex (1,7,8),false,(90201/200000)⟩, ⟨areaIndex (1,3,8),false,(60339/125000)⟩,
   ⟨areaIndex (1,2,4),true,(297329/1000000)⟩, ⟨areaIndex (1,2,7),false,(127/250)⟩, ⟨areaIndex (0,5,8),false,(73913/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 52, 61, 53, 6],⟨areaIndex (1,2,3),true,(324721/1000000)⟩⟩, .regular ⟨.polynomial 12,[63, 53, 62, 54, 24],⟨areaIndex (3,5,7),true,(203897/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[64, 36, 57, 0, 17],⟨areaIndex (3,5,8),true,(153597/1000000)⟩⟩, .regular ⟨.polynomial 14,[56, 36, 5, 1, 16],⟨areaIndex (2,5,7),true,(297939/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[57, 36, 6, 1, 17],⟨areaIndex (2,5,8),true,(28521/250000)⟩⟩, .regular ⟨.polynomial 16,[3, 37, 48, 39, 17],⟨areaIndex (3,5,8),true,(165861/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[67, 2, 62, 58, 12],⟨areaIndex (1,2,7),true,(211693/1000000)⟩⟩, .regular ⟨.polynomial 18,[68, 40, 63, 48, 13],⟨areaIndex (1,7,9),true,(207651/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[87, 2, 82, 63, 16],⟨areaIndex (0,5,8),true,(149617/1000000)⟩⟩, .regular ⟨.polynomial 19,[88, 3, 83, 64, 20],⟨areaIndex (1,3,8),true,(6107/31250)⟩⟩,
   .regular ⟨.polynomial 20,[13, 46, 82, 58, 34],⟨areaIndex (2,4,9),true,(99977/1000000)⟩⟩, .regular ⟨.polynomial 21,[20, 85, 60, 94, 69, 88, 38],⟨areaIndex (1,2,8),true,(31723/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(31723/125000)⟩, ⟨areaIndex (2,4,9),true,(99977/1000000)⟩, ⟨areaIndex (1,3,8),true,(6107/31250)⟩,
   ⟨areaIndex (0,5,8),true,(149617/1000000)⟩, ⟨areaIndex (1,7,9),true,(207651/1000000)⟩, ⟨areaIndex (1,2,7),true,(211693/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(165861/1000000)⟩, ⟨areaIndex (2,5,8),true,(28521/250000)⟩, ⟨areaIndex (2,5,7),true,(297939/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(153597/1000000)⟩, ⟨areaIndex (3,5,7),true,(203897/1000000)⟩, ⟨areaIndex (1,2,3),true,(324721/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[68, 86, 46, 95, 67, 13, 38],⟨areaIndex (1,7,8),true,(108873/500000)⟩⟩, .regular ⟨.polynomial 22,[69, 87, 47, 96, 68, 14, 20],⟨areaIndex (0,3,5),true,(309671/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 88, 48, 91, 9, 15, 40],⟨areaIndex (2,7,8),true,(77909/500000)⟩⟩, .regular ⟨.polynomial 24,[49, 15, 47, 16, 48, 89, 41],⟨areaIndex (7,8,9),true,(5173/40000)⟩⟩,
   .regular ⟨.polynomial 25,[78, 85, 14, 96, 77, 87, 31],⟨areaIndex (0,3,6),true,(118367/1000000)⟩⟩, .regular ⟨.polynomial 26,[77, 86, 74, 90, 76, 87, 46],⟨areaIndex (4,5,6),true,(152407/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[75, 85, 72, 88, 73, 87, 47],⟨areaIndex (5,6,8),true,(111569/1000000)⟩⟩, .regular ⟨.polynomial 28,[18, 10, 72, 98, 85, 93, 38],⟨areaIndex (0,2,8),true,(57927/200000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 99, 76, 94, 81, 11, 39],⟨areaIndex (0,7,8),true,(136687/1000000)⟩⟩, .regular ⟨.polynomial 30,[7, 79, 15, 103, 95, 81, 41],⟨areaIndex (0,5,8),true,(7917/50000)⟩⟩,
   .regular ⟨.polynomial 31,[61, 103, 91, 82, 95, 79, 37],⟨areaIndex (0,4,6),true,(49761/500000)⟩⟩, .regular ⟨.polynomial 32,[66, 11, 25, 13, 74, 78, 37],⟨areaIndex (1,8,9),true,(243481/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(243481/1000000)⟩, ⟨areaIndex (0,4,6),true,(49761/500000)⟩, ⟨areaIndex (0,5,8),true,(7917/50000)⟩,
   ⟨areaIndex (0,7,8),true,(136687/1000000)⟩, ⟨areaIndex (0,2,8),true,(57927/200000)⟩, ⟨areaIndex (5,6,8),true,(111569/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(152407/1000000)⟩, ⟨areaIndex (0,3,6),true,(118367/1000000)⟩, ⟨areaIndex (7,8,9),true,(5173/40000)⟩,
   ⟨areaIndex (2,7,8),true,(77909/500000)⟩, ⟨areaIndex (0,3,5),true,(309671/1000000)⟩, ⟨areaIndex (1,7,8),true,(108873/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[60, 77, 72, 70, 13, 22, 37],⟨areaIndex (2,4,7),true,(30883/250000)⟩⟩, .regular ⟨.polynomial 34,[74, 68, 72, 71, 14, 19, 39],⟨areaIndex (4,8,9),true,(23831/250000)⟩⟩,
   .regular ⟨.polynomial 35,[109, 60, 100, 82, 105, 24, 51],⟨areaIndex (1,3,8),true,(17857/62500)⟩⟩, .regular ⟨.polynomial 35,[110, 61, 101, 83, 106, 25, 35],⟨areaIndex (0,5,7),true,(328833/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[110, 62, 86, 0, 107, 68, 43],⟨areaIndex (0,4,8),true,(22591/200000)⟩⟩, .regular ⟨.polynomial 37,[105, 63, 0, 27, 103, 69, 54],⟨areaIndex (3,4,8),true,(110561/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 64, 98, 28, 104, 65, 55],⟨areaIndex (3,6,8),true,(100649/1000000)⟩⟩, .regular ⟨.polynomial 39,[29, 85, 87, 0, 92, 12, 50],⟨areaIndex (6,7,8),true,(100173/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[112, 9, 91],⟨areaIndex (0,1,4),true,(142761/500000)⟩⟩, .regular ⟨.polynomial 41,[113, 102, 37],⟨areaIndex (0,1,7),true,(321037/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[108, 12, 28],⟨areaIndex (0,3,5),true,(417201/1000000)⟩⟩, .regular ⟨.polynomial 43,[6, 14, 72],⟨areaIndex (0,4,7),true,(171321/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(171321/500000)⟩, ⟨areaIndex (0,3,5),true,(417201/1000000)⟩, ⟨areaIndex (0,1,7),true,(321037/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(142761/500000)⟩, ⟨areaIndex (6,7,8),true,(100173/1000000)⟩, ⟨areaIndex (3,6,8),true,(100649/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(110561/1000000)⟩, ⟨areaIndex (0,4,8),true,(22591/200000)⟩, ⟨areaIndex (0,5,7),true,(328833/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(17857/62500)⟩, ⟨areaIndex (4,8,9),true,(23831/250000)⟩, ⟨areaIndex (2,4,7),true,(30883/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 44,[29, 97, 88],⟨areaIndex (1,2,3),true,(397693/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 95, 7],⟨areaIndex (1,3,4),true,(489273/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[99, 30, 79],⟨areaIndex (1,3,9),true,(393651/1000000)⟩⟩, .regular ⟨.polynomial 47,[98, 96, 21],⟨areaIndex (1,4,5),true,(338407/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[98, 27, 77],⟨areaIndex (1,4,7),true,(201873/500000)⟩⟩, .regular ⟨.polynomial 49,[99, 17, 15],⟨areaIndex (1,4,9),true,(86361/200000)⟩⟩,
   .regular ⟨.polynomial 50,[99, 96, 23],⟨areaIndex (1,5,8),true,(297569/1000000)⟩⟩, .regular ⟨.polynomial 51,[95, 18, 88],⟨areaIndex (2,3,4),true,(77383/250000)⟩⟩,
   .regular ⟨.polynomial 52,[39, 29, 78],⟨areaIndex (2,5,7),true,(181451/500000)⟩⟩, .regular ⟨.polynomial 53,[87, 86, 29],⟨areaIndex (3,8,9),true,(12613/40000)⟩⟩,
   .regular ⟨.polynomial 54,[84, 83, 14],⟨areaIndex (4,6,7),true,(286173/1000000)⟩⟩, .regular ⟨.polynomial 55,[81, 79, 31],⟨areaIndex (5,7,9),true,(12613/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(12613/40000)⟩, ⟨areaIndex (4,6,7),true,(286173/1000000)⟩, ⟨areaIndex (3,8,9),true,(12613/40000)⟩,
   ⟨areaIndex (2,5,7),true,(181451/500000)⟩, ⟨areaIndex (2,3,4),true,(77383/250000)⟩, ⟨areaIndex (1,5,8),true,(297569/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(86361/200000)⟩, ⟨areaIndex (1,4,7),true,(201873/500000)⟩, ⟨areaIndex (1,4,5),true,(338407/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(393651/1000000)⟩, ⟨areaIndex (1,3,4),true,(489273/1000000)⟩, ⟨areaIndex (1,2,3),true,(397693/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 56,[11],⟨areaIndex (1,2,5),true,(397693/1000000)⟩⟩, .regular ⟨.polynomial 57,[95],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,0,4, true⟩,[79, 54, 119, 130, 17, 14],⟨areaIndex (0,4,6),true,(21531/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[79, 105, 119, 131, 52, 112, 93],⟨areaIndex (3,6,7),true,(51153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[79, 22, 23, 126, 130, 13, 10],⟨areaIndex (1,8,9),true,(71613/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[80, 23, 24, 127, 122, 1, 6],⟨areaIndex (6,7,8),true,(132647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[80, 48, 32, 128, 20, 115, 110],⟨areaIndex (1,7,8),true,(239109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[80, 89, 34, 33, 136, 70],⟨areaIndex (1,5,8),false,(235937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[79, 108, 117, 49, 135, 36, 130],⟨areaIndex (0,7,8),true,(5771/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[80, 109, 118, 50, 78, 76],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,9, true⟩,[81, 110, 119, 51, 122, 76],⟨areaIndex (1,7,9),false,(251407/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[82, 111, 120, 52, 21, 15],⟨areaIndex (3,4,7),true,(26761/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(26761/250000)⟩, ⟨areaIndex (1,7,9),false,(251407/500000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩,
   ⟨areaIndex (0,7,8),true,(5771/40000)⟩, ⟨areaIndex (1,5,8),false,(235937/500000)⟩, ⟨areaIndex (1,7,8),true,(239109/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(132647/1000000)⟩, ⟨areaIndex (1,8,9),true,(71613/250000)⟩, ⟨areaIndex (3,6,7),true,(51153/500000)⟩,
   ⟨areaIndex (0,4,6),true,(21531/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(397693/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[83, 112, 121, 53, 20, 110, 106],⟨areaIndex (4,5,7),true,(167323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 95, 6, 18, 23, 107, 1],⟨areaIndex (3,4,8),true,(14251/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,5, false⟩,[4, 96, 7, 19, 22, 1],⟨areaIndex (4,5,8),true,(98051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,7, true⟩,[5, 97, 8, 20, 22, 2],⟨areaIndex (4,7,8),true,(93581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,1,3, false⟩,[8, 45, 118, 121, 126, 37],⟨areaIndex (1,3,6),true,(206249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,7, true⟩,[9, 46, 119, 122, 126, 63, 107],⟨areaIndex (3,6,7),true,(14357/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[16, 64, 21, 118, 88, 86, 26],⟨areaIndex (1,4,7),false,(154687/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[80, 19, 108, 65, 30, 18, 131],⟨areaIndex (1,2,7),true,(12351/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[81, 20, 109, 66, 81],⟨areaIndex (3,5,7),false,(399449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[82, 101, 23, 63, 122, 71],⟨areaIndex (2,5,8),true,(116199/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[124, 16],⟨areaIndex (1,5,7),true,(732497/1000000)⟩⟩, .regular ⟨.polynomial 59,[151, 54, 6],⟨areaIndex (0,1,3),true,(26101/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(26101/62500)⟩, ⟨areaIndex (1,5,7),true,(732497/1000000)⟩, ⟨areaIndex (2,5,8),true,(116199/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(399449/1000000)⟩, ⟨areaIndex (1,2,7),true,(12351/50000)⟩, ⟨areaIndex (1,4,7),false,(154687/250000)⟩,
   ⟨areaIndex (3,6,7),true,(14357/125000)⟩, ⟨areaIndex (1,3,6),true,(206249/1000000)⟩, ⟨areaIndex (4,7,8),true,(93581/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(98051/1000000)⟩, ⟨areaIndex (3,4,8),true,(14251/100000)⟩, ⟨areaIndex (4,5,7),true,(167323/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 60,[152, 21, 131],⟨areaIndex (0,1,4),true,(58731/200000)⟩⟩, .regular ⟨.polynomial 61,[44, 16, 9],⟨areaIndex (0,4,7),true,(350811/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[52, 17, 108],⟨areaIndex (0,5,7),true,(79123/200000)⟩⟩, .regular ⟨.polynomial 1,[7, 136, 127],⟨areaIndex (1,2,3),true,(21651/50000)⟩⟩,
   .regular ⟨.polynomial 3,[49, 134, 14],⟨areaIndex (1,3,4),true,(260611/500000)⟩⟩, .regular ⟨.polynomial 3,[97, 135, 15],⟨areaIndex (1,3,8),false,(216601/500000)⟩⟩,
   .regular ⟨.polynomial 62,[136, 25, 52],⟨areaIndex (1,4,9),true,(59347/125000)⟩⟩, .regular ⟨.polynomial 63,[131, 54, 19],⟨areaIndex (2,3,4),true,(40447/125000)⟩⟩,
   .regular ⟨.polynomial 64,[10, 65, 114],⟨areaIndex (2,5,7),true,(365017/1000000)⟩⟩, .regular ⟨.polynomial 65,[119, 17, 27],⟨areaIndex (4,6,7),true,(79807/250000)⟩⟩,
   .regular ⟨.polynomial 66,[143, 39, 55, 11, 101],⟨areaIndex (1,7,8),true,(239309/1000000)⟩⟩, .regular ⟨.polynomial 67,[140, 0, 12, 137, 27],⟨areaIndex (1,6,7),true,(191529/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(191529/1000000)⟩, ⟨areaIndex (1,7,8),true,(239309/1000000)⟩, ⟨areaIndex (4,6,7),true,(79807/250000)⟩,
   ⟨areaIndex (2,5,7),true,(365017/1000000)⟩, ⟨areaIndex (2,3,4),true,(40447/125000)⟩, ⟨areaIndex (1,4,9),true,(59347/125000)⟩,
   ⟨areaIndex (1,3,8),false,(216601/500000)⟩, ⟨areaIndex (1,3,4),true,(260611/500000)⟩, ⟨areaIndex (1,2,3),true,(21651/50000)⟩,
   ⟨areaIndex (0,5,7),true,(79123/200000)⟩, ⟨areaIndex (0,4,7),true,(350811/1000000)⟩, ⟨areaIndex (0,1,4),true,(58731/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 9,[35, 135, 148, 137, 107],⟨areaIndex (2,5,9),true,(77621/500000)⟩⟩, .regular ⟨.polynomial 10,[13, 137, 162, 146, 108],⟨areaIndex (0,3,7),true,(137763/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[163, 129, 51, 137, 36],⟨areaIndex (0,3,9),true,(509853/1000000)⟩⟩, .regular ⟨.polynomial 68,[10, 139, 148, 7, 110],⟨areaIndex (3,4,7),true,(113207/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[12, 131, 150, 139, 38],⟨areaIndex (1,3,9),true,(51167/125000)⟩⟩, .regular ⟨.polynomial 70,[40, 132, 151, 4, 39],⟨areaIndex (1,5,9),true,(434513/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[143, 122, 5, 84, 103],⟨areaIndex (2,5,8),true,(23893/200000)⟩⟩, .regular ⟨.polynomial 17,[152, 10, 20, 143, 22],⟨areaIndex (1,2,7),true,(255523/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[171, 86, 166, 49, 14],⟨areaIndex (0,5,8),true,(170703/1000000)⟩⟩, .regular ⟨.polynomial 71,[157, 129, 14, 141, 34],⟨areaIndex (2,4,9),true,(21003/200000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 168, 128, 171, 3, 8, 120],⟨areaIndex (2,7,8),true,(167093/1000000)⟩⟩, .regular ⟨.polynomial 24,[129, 8, 127, 9, 47, 169, 121],⟨areaIndex (7,8,9),true,(139621/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(139621/1000000)⟩, ⟨areaIndex (2,7,8),true,(167093/1000000)⟩, ⟨areaIndex (2,4,9),true,(21003/200000)⟩,
   ⟨areaIndex (0,5,8),true,(170703/1000000)⟩, ⟨areaIndex (1,2,7),true,(255523/1000000)⟩, ⟨areaIndex (2,5,8),true,(23893/200000)⟩,
   ⟨areaIndex (1,5,9),true,(434513/1000000)⟩, ⟨areaIndex (1,3,9),true,(51167/125000)⟩, ⟨areaIndex (3,4,7),true,(113207/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(509853/1000000)⟩, ⟨areaIndex (0,3,7),true,(137763/1000000)⟩, ⟨areaIndex (2,5,9),true,(77621/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 25,[158, 165, 94, 176, 157, 167, 38],⟨areaIndex (0,3,6),true,(118687/1000000)⟩⟩, .regular ⟨.polynomial 26,[57, 166, 154, 23, 156, 22, 126],⟨areaIndex (4,5,6),true,(581/3125)⟩⟩,
   .regular ⟨.polynomial 27,[155, 41, 152, 23, 55, 167, 127],⟨areaIndex (5,6,8),true,(5741/40000)⟩⟩, .regular ⟨.polynomial 28,[23, 6, 152, 178, 50, 173, 118],⟨areaIndex (0,2,8),true,(10199/31250)⟩⟩,
   .regular ⟨.polynomial 72,[143, 179, 10, 174, 11, 7, 119],⟨areaIndex (0,8,9),true,(306927/1000000)⟩⟩, .regular ⟨.polynomial 73,[137, 25, 149, 24, 7, 162, 119],⟨areaIndex (2,4,7),true,(69971/500000)⟩⟩,
   .regular ⟨.polynomial 74,[41, 75, 136, 25, 39, 163, 121],⟨areaIndex (4,7,8),true,(26611/250000)⟩⟩, .regular ⟨.polynomial 75,[28, 161, 137, 30, 46, 63, 36],⟨areaIndex (0,5,8),true,(91253/500000)⟩⟩,
   .regular ⟨.polynomial 31,[22, 185, 173, 64, 30, 161, 46],⟨areaIndex (0,4,6),true,(56581/500000)⟩⟩, .regular ⟨.polynomial 76,[34, 156, 57, 29, 15, 157, 55],⟨areaIndex (1,7,9),true,(135101/500000)⟩⟩,
   .regular ⟨.polynomial 77,[149, 155, 21, 44, 157, 43, 56],⟨areaIndex (4,8,9),true,(21121/200000)⟩⟩, .regular ⟨.polynomial 35,[35, 141, 181, 36, 186, 105, 132],⟨areaIndex (1,3,8),true,(294921/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(294921/1000000)⟩, ⟨areaIndex (4,8,9),true,(21121/200000)⟩, ⟨areaIndex (1,7,9),true,(135101/500000)⟩,
   ⟨areaIndex (0,4,6),true,(56581/500000)⟩, ⟨areaIndex (0,5,8),true,(91253/500000)⟩, ⟨areaIndex (4,7,8),true,(26611/250000)⟩,
   ⟨areaIndex (2,4,7),true,(69971/500000)⟩, ⟨areaIndex (0,8,9),true,(306927/1000000)⟩, ⟨areaIndex (0,2,8),true,(10199/31250)⟩,
   ⟨areaIndex (5,6,8),true,(5741/40000)⟩, ⟨areaIndex (4,5,6),true,(581/3125)⟩, ⟨areaIndex (0,3,6),true,(118687/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[35, 142, 166, 33, 187, 47, 50],⟨areaIndex (0,4,8),true,(66837/500000)⟩⟩, .regular ⟨.polynomial 78,[17, 141, 157, 66, 173, 143, 50],⟨areaIndex (2,5,8),true,(239/2000)⟩⟩,
   .regular ⟨.polynomial 40,[190, 5, 169],⟨areaIndex (0,1,4),true,(149581/500000)⟩⟩, .regular ⟨.polynomial 41,[191, 180, 27],⟨areaIndex (0,1,7),true,(377529/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 55, 9],⟨areaIndex (0,4,7),true,(384393/1000000)⟩⟩, .regular ⟨.polynomial 79,[4, 12, 6],⟨areaIndex (0,4,9),true,(273103/500000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 175, 166],⟨areaIndex (1,2,3),true,(441523/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 173, 53],⟨areaIndex (1,3,4),true,(530431/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[177, 10, 157],⟨areaIndex (1,3,9),true,(228101/500000)⟩⟩, .regular ⟨.polynomial 47,[176, 174, 19],⟨areaIndex (1,4,5),true,(4649/12500)⟩⟩,
   .regular ⟨.polynomial 50,[175, 172, 19],⟨areaIndex (1,5,8),true,(13181/40000)⟩⟩, .regular ⟨.polynomial 80,[48, 13, 131],⟨areaIndex (1,5,9),true,(499241/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(499241/1000000)⟩, ⟨areaIndex (1,5,8),true,(13181/40000)⟩, ⟨areaIndex (1,4,5),true,(4649/12500)⟩,
   ⟨areaIndex (1,3,9),true,(228101/500000)⟩, ⟨areaIndex (1,3,4),true,(530431/1000000)⟩, ⟨areaIndex (1,2,3),true,(441523/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(273103/500000)⟩, ⟨areaIndex (0,4,7),true,(384393/1000000)⟩, ⟨areaIndex (0,1,7),true,(377529/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(149581/500000)⟩, ⟨areaIndex (2,5,8),true,(239/2000)⟩, ⟨areaIndex (0,4,8),true,(66837/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 51,[172, 18, 32],⟨areaIndex (2,3,4),true,(346149/1000000)⟩⟩, .regular ⟨.polynomial 52,[11, 26, 155],⟨areaIndex (2,5,7),true,(379593/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[164, 163, 26],⟨areaIndex (3,8,9),true,(325621/1000000)⟩⟩, .regular ⟨.polynomial 54,[161, 20, 69],⟨areaIndex (4,6,7),true,(332091/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[158, 156, 28],⟨areaIndex (5,7,9),true,(325621/1000000)⟩⟩, .regular ⟨.polynomial 56,[10],⟨areaIndex (1,2,5),true,(441523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,0,4, true⟩,[155, 42, 195, 206, 15, 13],⟨areaIndex (0,4,6),true,(29287/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[154, 65, 18, 201, 196, 61, 3],⟨areaIndex (6,7,8),true,(2909/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[154, 122, 24, 202, 16, 189, 57],⟨areaIndex (1,7,8),true,(2593/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[154, 163, 72, 25, 210, 71],⟨areaIndex (1,5,8),false,(459243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,7, true⟩,[155, 164, 73, 26, 17, 69],⟨areaIndex (4,7,8),true,(53899/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[154, 183, 192, 39, 210, 31, 205],⟨areaIndex (0,7,8),true,(149197/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(149197/1000000)⟩, ⟨areaIndex (4,7,8),true,(53899/500000)⟩, ⟨areaIndex (1,5,8),false,(459243/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(2593/10000)⟩, ⟨areaIndex (6,7,8),true,(2909/20000)⟩, ⟨areaIndex (0,4,6),true,(29287/250000)⟩,
   ⟨areaIndex (1,2,5),true,(441523/1000000)⟩, ⟨areaIndex (5,7,9),true,(325621/1000000)⟩, ⟨areaIndex (4,6,7),true,(332091/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(325621/1000000)⟩, ⟨areaIndex (2,5,7),true,(379593/1000000)⟩, ⟨areaIndex (2,3,4),true,(346149/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[155, 184, 193, 40, 16, 11],⟨areaIndex (3,4,7),true,(58733/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[156, 185, 194, 41, 15, 183, 179],⟨areaIndex (4,5,7),true,(85907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[76, 168, 5, 15, 18, 180, 1],⟨areaIndex (3,4,8),true,(75907/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[77, 169, 6, 16, 197, 133],⟨areaIndex (3,5,8),true,(83221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,5, false⟩,[78, 170, 7, 17, 18, 2],⟨areaIndex (4,5,8),true,(110049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,1,3, false⟩,[7, 38, 191, 194, 199, 29],⟨areaIndex (1,3,6),true,(213787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,1,7, false⟩,[8, 39, 192, 195, 67, 9],⟨areaIndex (1,6,7),true,(100423/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,7, true⟩,[9, 40, 193, 196, 200, 137, 181],⟨areaIndex (3,6,7),true,(115457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[90, 138, 18, 192, 162, 160, 22],⟨areaIndex (1,4,7),false,(613339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[154, 16, 182, 139, 26, 15, 205],⟨areaIndex (1,2,7),true,(136809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[155, 174, 19, 6, 195, 57],⟨areaIndex (2,5,8),true,(119577/1000000)⟩⟩, .regular ⟨.polynomial 58,[197, 15],⟨areaIndex (1,5,7),true,(7453/10000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(7453/10000)⟩, ⟨areaIndex (2,5,8),true,(119577/1000000)⟩, ⟨areaIndex (1,2,7),true,(136809/500000)⟩,
   ⟨areaIndex (1,4,7),false,(613339/1000000)⟩, ⟨areaIndex (3,6,7),true,(115457/1000000)⟩, ⟨areaIndex (1,6,7),true,(100423/500000)⟩,
   ⟨areaIndex (1,3,6),true,(213787/1000000)⟩, ⟨areaIndex (4,5,8),true,(110049/1000000)⟩, ⟨areaIndex (3,5,8),true,(83221/500000)⟩,
   ⟨areaIndex (3,4,8),true,(75907/500000)⟩, ⟨areaIndex (4,5,7),true,(85907/500000)⟩, ⟨areaIndex (3,4,7),true,(58733/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 59,[224, 47, 6],⟨areaIndex (0,1,3),true,(212737/500000)⟩⟩, .regular ⟨.polynomial 60,[225, 18, 204],⟨areaIndex (0,1,4),true,(75787/250000)⟩⟩,
   .regular ⟨.polynomial 81,[226, 215, 7],⟨areaIndex (0,1,7),true,(193423/500000)⟩⟩, .regular ⟨.polynomial 61,[38, 15, 16],⟨areaIndex (0,4,7),true,(390669/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[44, 16, 182],⟨areaIndex (0,5,7),true,(424703/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 210, 201],⟨areaIndex (1,2,3),true,(229809/500000)⟩⟩,
   .regular ⟨.polynomial 3,[42, 208, 15],⟨areaIndex (1,3,4),true,(107947/200000)⟩⟩, .regular ⟨.polynomial 3,[171, 209, 16],⟨areaIndex (1,3,8),false,(211949/500000)⟩⟩,
   .regular ⟨.polynomial 82,[44, 33, 16],⟨areaIndex (1,3,5),true,(98861/125000)⟩⟩, .regular ⟨.polynomial 63,[205, 51, 20],⟨areaIndex (2,3,4),true,(43801/125000)⟩⟩,
   .regular ⟨.polynomial 64,[11, 59, 188],⟨areaIndex (2,5,7),true,(37967/100000)⟩⟩, .regular ⟨.polynomial 65,[193, 24, 27],⟨areaIndex (4,6,7),true,(43281/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(43281/125000)⟩, ⟨areaIndex (2,5,7),true,(37967/100000)⟩, ⟨areaIndex (2,3,4),true,(43801/125000)⟩,
   ⟨areaIndex (1,3,5),true,(98861/125000)⟩, ⟨areaIndex (1,3,8),false,(211949/500000)⟩, ⟨areaIndex (1,3,4),true,(107947/200000)⟩,
   ⟨areaIndex (1,2,3),true,(229809/500000)⟩, ⟨areaIndex (0,5,7),true,(424703/1000000)⟩, ⟨areaIndex (0,4,7),true,(390669/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(193423/500000)⟩, ⟨areaIndex (0,1,4),true,(75787/250000)⟩, ⟨areaIndex (0,1,3),true,(212737/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 83,[57, 190, 28],⟨areaIndex (5,6,7),true,(15279/40000)⟩⟩, .regular ⟨.polynomial 67,[214, 28, 13, 211, 27],⟨areaIndex (1,6,7),true,(101719/500000)⟩⟩,
   .regular ⟨.polynomial 9,[32, 209, 222, 211, 181],⟨areaIndex (2,5,9),true,(32223/200000)⟩⟩, .regular ⟨.polynomial 68,[8, 211, 220, 5, 182],⟨areaIndex (3,4,7),true,(29821/250000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 212, 221, 213, 183],⟨areaIndex (3,5,7),true,(51983/250000)⟩⟩, .regular ⟨.polynomial 13,[8, 195, 42, 0, 103],⟨areaIndex (3,5,8),true,(6857/40000)⟩⟩,
   .regular ⟨.polynomial 15,[215, 194, 3, 0, 175],⟨areaIndex (2,5,8),true,(121781/1000000)⟩⟩, .regular ⟨.polynomial 84,[16, 2, 14, 224, 105],⟨areaIndex (0,3,7),true,(28943/200000)⟩⟩,
   .regular ⟨.polynomial 19,[243, 2, 238, 45, 12],⟨areaIndex (0,5,8),true,(185123/1000000)⟩⟩, .regular ⟨.polynomial 20,[168, 201, 51, 213, 189],⟨areaIndex (2,4,9),true,(57801/500000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 240, 200, 243, 3, 2, 192],⟨areaIndex (2,7,8),true,(34207/200000)⟩⟩, .regular ⟨.polynomial 25,[14, 236, 6, 247, 228, 238, 109],⟨areaIndex (0,3,6),true,(61259/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(61259/500000)⟩, ⟨areaIndex (2,7,8),true,(34207/200000)⟩, ⟨areaIndex (2,4,9),true,(57801/500000)⟩,
   ⟨areaIndex (0,5,8),true,(185123/1000000)⟩, ⟨areaIndex (0,3,7),true,(28943/200000)⟩, ⟨areaIndex (2,5,8),true,(121781/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(6857/40000)⟩, ⟨areaIndex (3,5,7),true,(51983/250000)⟩, ⟨areaIndex (3,4,7),true,(29821/250000)⟩,
   ⟨areaIndex (2,5,9),true,(32223/200000)⟩, ⟨areaIndex (1,6,7),true,(101719/500000)⟩, ⟨areaIndex (5,6,7),true,(15279/40000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[50, 237, 225, 20, 227, 19, 197],⟨areaIndex (4,5,6),true,(5087/25000)⟩⟩, .regular ⟨.polynomial 28,[19, 4, 222, 248, 43, 243, 188],⟨areaIndex (0,2,8),true,(85441/250000)⟩⟩,
   .regular ⟨.polynomial 72,[213, 249, 50, 244, 53, 5, 189],⟨areaIndex (0,8,9),true,(32773/100000)⟩⟩, .regular ⟨.polynomial 73,[207, 21, 219, 20, 5, 232, 189],⟨areaIndex (2,4,7),true,(1473/10000)⟩⟩,
   .regular ⟨.polynomial 74,[38, 64, 206, 21, 35, 233, 191],⟨areaIndex (4,7,8),true,(28051/250000)⟩⟩, .regular ⟨.polynomial 85,[207, 56, 205, 234, 48, 65, 192],⟨areaIndex (7,8,9),true,(18571/125000)⟩⟩,
   .regular ⟨.polynomial 75,[25, 232, 208, 28, 42, 56, 33],⟨areaIndex (0,5,8),true,(100417/500000)⟩⟩, .regular ⟨.polynomial 86,[18, 233, 47, 57, 209, 234, 34],⟨areaIndex (5,6,8),true,(80109/500000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 257, 245, 58, 28, 233, 118],⟨areaIndex (0,4,6),true,(31107/250000)⟩⟩, .regular ⟨.polynomial 76,[33, 228, 52, 27, 57, 229, 127],⟨areaIndex (1,7,9),true,(36577/125000)⟩⟩,
   .regular ⟨.polynomial 77,[221, 227, 19, 43, 229, 41, 128],⟨areaIndex (4,8,9),true,(109411/1000000)⟩⟩, .regular ⟨.polynomial 35,[34, 213, 253, 35, 258, 18, 204],⟨areaIndex (1,3,8),true,(60081/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(60081/200000)⟩, ⟨areaIndex (4,8,9),true,(109411/1000000)⟩, ⟨areaIndex (1,7,9),true,(36577/125000)⟩,
   ⟨areaIndex (0,4,6),true,(31107/250000)⟩, ⟨areaIndex (5,6,8),true,(80109/500000)⟩, ⟨areaIndex (0,5,8),true,(100417/500000)⟩,
   ⟨areaIndex (7,8,9),true,(18571/125000)⟩, ⟨areaIndex (4,7,8),true,(28051/250000)⟩, ⟨areaIndex (2,4,7),true,(1473/10000)⟩,
   ⟨areaIndex (0,8,9),true,(32773/100000)⟩, ⟨areaIndex (0,2,8),true,(85441/250000)⟩, ⟨areaIndex (4,5,6),true,(5087/25000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 36,[34, 214, 238, 31, 259, 46, 122],⟨areaIndex (0,4,8),true,(34879/250000)⟩⟩, .regular ⟨.polynomial 78,[39, 213, 229, 62, 245, 215, 122],⟨areaIndex (2,5,8),true,(128757/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[262, 5, 241],⟨areaIndex (0,1,4),true,(77607/250000)⟩⟩, .regular ⟨.polynomial 41,[263, 252, 25],⟨areaIndex (0,1,7),true,(194719/500000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 52, 11],⟨areaIndex (0,4,7),true,(400917/1000000)⟩⟩, .regular ⟨.polynomial 79,[4, 14, 6],⟨areaIndex (0,4,9),true,(576657/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 244, 51],⟨areaIndex (1,3,4),true,(545219/1000000)⟩⟩, .regular ⟨.polynomial 87,[7, 68, 25],⟨areaIndex (1,3,5),true,(160271/200000)⟩⟩,
   .regular ⟨.polynomial 46,[249, 10, 229],⟨areaIndex (1,3,9),true,(59827/125000)⟩⟩, .regular ⟨.polynomial 47,[248, 246, 20],⟨areaIndex (1,4,5),true,(9737/25000)⟩⟩,
   .regular ⟨.polynomial 50,[247, 244, 14],⟨areaIndex (1,5,8),true,(173109/500000)⟩⟩, .regular ⟨.polynomial 88,[133, 0, 225],⟨areaIndex (1,7,8),false,(97387/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(97387/250000)⟩, ⟨areaIndex (1,5,8),true,(173109/500000)⟩, ⟨areaIndex (1,4,5),true,(9737/25000)⟩,
   ⟨areaIndex (1,3,9),true,(59827/125000)⟩, ⟨areaIndex (1,3,5),true,(160271/200000)⟩, ⟨areaIndex (1,3,4),true,(545219/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(576657/1000000)⟩, ⟨areaIndex (0,4,7),true,(400917/1000000)⟩, ⟨areaIndex (0,1,7),true,(194719/500000)⟩,
   ⟨areaIndex (0,1,4),true,(77607/250000)⟩, ⟨areaIndex (2,5,8),true,(128757/1000000)⟩, ⟨areaIndex (0,4,8),true,(34879/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 80,[48, 14, 204],⟨areaIndex (1,5,9),true,(267229/500000)⟩⟩, .regular ⟨.polynomial 51,[245, 21, 33],⟨areaIndex (2,3,4),true,(11237/31250)⟩⟩,
   .regular ⟨.polynomial 52,[12, 27, 228],⟨areaIndex (2,5,7),true,(49099/125000)⟩⟩, .regular ⟨.polynomial 54,[233, 22, 67],⟨areaIndex (4,6,7),true,(175327/500000)⟩⟩,
   .regular ⟨.polynomial 89,[20, 230, 68],⟨areaIndex (5,6,7),true,(99667/250000)⟩⟩, .regular ⟨.polynomial 55,[231, 229, 23],⟨areaIndex (5,7,9),true,(41821/125000)⟩⟩,
   .support 90 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [14, 222] ⟨areaIndex (0,1,9),true,(193209/1000000)⟩, .regular ⟨.polynomial 56,[49],⟨areaIndex (1,2,5),true,(229809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[227, 65, 19, 274, 269, 60, 4],⟨areaIndex (6,7,8),true,(14949/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[227, 39, 26, 275, 17, 262, 57],⟨areaIndex (1,7,8),true,(266807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[227, 236, 70, 27, 283, 144],⟨areaIndex (1,5,8),false,(4519/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,7, true⟩,[228, 237, 71, 28, 18, 69],⟨areaIndex (4,7,8),true,(113253/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(113253/1000000)⟩, ⟨areaIndex (1,5,8),false,(4519/10000)⟩, ⟨areaIndex (1,7,8),true,(266807/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(14949/100000)⟩, ⟨areaIndex (1,2,5),true,(229809/500000)⟩, ⟨areaIndex (0,1,9),true,(193209/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(41821/125000)⟩, ⟨areaIndex (5,6,7),true,(99667/250000)⟩, ⟨areaIndex (4,6,7),true,(175327/500000)⟩,
   ⟨areaIndex (2,5,7),true,(49099/125000)⟩, ⟨areaIndex (2,3,4),true,(11237/31250)⟩, ⟨areaIndex (1,5,9),true,(267229/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[227, 256, 265, 62, 283, 34, 278],⟨areaIndex (0,7,8),true,(7563/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[228, 257, 266, 63, 18, 11],⟨areaIndex (3,4,7),true,(3789/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[229, 258, 267, 64, 18, 259],⟨areaIndex (3,5,7),true,(41867/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[230, 259, 268, 65, 17, 257, 253],⟨areaIndex (4,5,7),true,(174167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[231, 260, 269, 66, 15, 49, 221],⟨areaIndex (5,7,9),false,(498071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[151, 12, 51, 266, 19, 1],⟨areaIndex (4,5,6),true,(103449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[152, 244, 8, 19, 23, 256, 4],⟨areaIndex (3,4,8),true,(77773/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[153, 245, 9, 20, 23, 4],⟨areaIndex (3,5,8),true,(88687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,1,3, false⟩,[9, 36, 266, 269, 24, 32],⟨areaIndex (1,3,6),true,(226739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,1,7, false⟩,[10, 37, 267, 270, 69, 11],⟨areaIndex (1,6,7),true,(208289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,3,7, true⟩,[11, 38, 268, 271, 275, 7, 256],⟨areaIndex (3,6,7),true,(116941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[165, 8, 20, 267, 237, 235, 25],⟨areaIndex (1,4,7),false,(609979/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(609979/1000000)⟩, ⟨areaIndex (3,6,7),true,(116941/1000000)⟩, ⟨areaIndex (1,6,7),true,(208289/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(226739/1000000)⟩, ⟨areaIndex (3,5,8),true,(88687/500000)⟩, ⟨areaIndex (3,4,8),true,(77773/500000)⟩,
   ⟨areaIndex (4,5,6),true,(103449/500000)⟩, ⟨areaIndex (5,7,9),false,(498071/1000000)⟩, ⟨areaIndex (4,5,7),true,(174167/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(41867/200000)⟩, ⟨areaIndex (3,4,7),true,(3789/31250)⟩, ⟨areaIndex (0,7,8),true,(7563/50000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[229, 18, 257, 9, 66, 16, 280],⟨areaIndex (1,2,7),true,(287057/1000000)⟩⟩, .regular ⟨.polynomial 58,[271, 16],⟨areaIndex (1,5,7),true,(37467/50000)⟩⟩,
   .regular ⟨.polynomial 59,[298, 50, 5],⟨areaIndex (0,1,3),true,(442257/1000000)⟩⟩, .regular ⟨.polynomial 81,[299, 288, 5],⟨areaIndex (0,1,7),true,(394289/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[294, 45, 8],⟨areaIndex (0,3,5),true,(58901/125000)⟩⟩, .regular ⟨.polynomial 61,[40, 16, 17],⟨areaIndex (0,4,7),true,(404029/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[47, 17, 256],⟨areaIndex (0,5,7),true,(222547/500000)⟩⟩, .regular ⟨.polynomial 1,[6, 284, 275],⟨areaIndex (1,2,3),true,(473057/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[44, 282, 13],⟨areaIndex (1,3,4),true,(548951/1000000)⟩⟩, .regular ⟨.polynomial 82,[45, 34, 13],⟨areaIndex (1,3,5),true,(823997/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[285, 283, 16],⟨areaIndex (1,4,5),true,(196449/500000)⟩⟩, .regular ⟨.polynomial 63,[279, 55, 21],⟨areaIndex (2,3,4),true,(90387/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(90387/250000)⟩, ⟨areaIndex (1,4,5),true,(196449/500000)⟩, ⟨areaIndex (1,3,5),true,(823997/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(548951/1000000)⟩, ⟨areaIndex (1,2,3),true,(473057/1000000)⟩, ⟨areaIndex (0,5,7),true,(222547/500000)⟩,
   ⟨areaIndex (0,4,7),true,(404029/1000000)⟩, ⟨areaIndex (0,3,5),true,(58901/125000)⟩, ⟨areaIndex (0,1,7),true,(394289/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(442257/1000000)⟩, ⟨areaIndex (1,5,7),true,(37467/50000)⟩, ⟨areaIndex (1,2,7),true,(287057/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 65,[266, 24, 27],⟨areaIndex (4,6,7),true,(355743/1000000)⟩⟩, .regular ⟨.polynomial 83,[53, 263, 28],⟨areaIndex (5,6,7),true,(100677/250000)⟩⟩,
   .regular ⟨.polynomial 67,[287, 28, 12, 284, 27],⟨areaIndex (1,6,7),true,(1307/6250)⟩⟩, .regular ⟨.polynomial 9,[31, 282, 295, 284, 254],⟨areaIndex (2,5,9),true,(8177/50000)⟩⟩,
   .regular ⟨.polynomial 93,[13, 275, 11, 43, 251],⟨areaIndex (0,3,9),true,(537739/1000000)⟩⟩, .regular ⟨.polynomial 68,[8, 285, 294, 5, 256],⟨areaIndex (3,4,7),true,(30503/250000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 286, 295, 287, 257],⟨areaIndex (3,5,7),true,(212369/1000000)⟩⟩, .regular ⟨.polynomial 94,[316, 5, 12, 292, 177],⟨areaIndex (0,5,6),true,(2973/31250)⟩⟩,
   .regular ⟨.polynomial 13,[10, 270, 45, 1, 178],⟨areaIndex (3,5,8),true,(90591/500000)⟩⟩, .regular ⟨.polynomial 95,[10, 271, 46, 29, 179],⟨areaIndex (4,5,8),true,(116847/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[18, 3, 15, 299, 180],⟨areaIndex (0,3,7),true,(150981/1000000)⟩⟩, .regular ⟨.polynomial 96,[318, 273, 34, 48, 47],⟨areaIndex (0,5,8),true,(201043/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(201043/1000000)⟩, ⟨areaIndex (0,3,7),true,(150981/1000000)⟩, ⟨areaIndex (4,5,8),true,(116847/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(90591/500000)⟩, ⟨areaIndex (0,5,6),true,(2973/31250)⟩, ⟨areaIndex (3,5,7),true,(212369/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(30503/250000)⟩, ⟨areaIndex (0,3,9),true,(537739/1000000)⟩, ⟨areaIndex (2,5,9),true,(8177/50000)⟩,
   ⟨areaIndex (1,6,7),true,(1307/6250)⟩, ⟨areaIndex (5,6,7),true,(100677/250000)⟩, ⟨areaIndex (4,6,7),true,(355743/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 97,[41, 291, 7, 304, 258],⟨areaIndex (0,2,9),true,(12071/125000)⟩⟩, .regular ⟨.polynomial 20,[0, 277, 55, 289, 265],⟨areaIndex (2,4,9),true,(60731/500000)⟩⟩,
   .regular ⟨.polynomial 23,[47, 316, 276, 319, 60, 3, 268],⟨areaIndex (2,7,8),true,(175769/1000000)⟩⟩, .regular ⟨.polynomial 25,[17, 312, 8, 323, 304, 7, 185],⟨areaIndex (0,3,6),true,(126971/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 313, 301, 22, 303, 21, 273],⟨areaIndex (4,5,6),true,(212859/1000000)⟩⟩, .regular ⟨.polynomial 28,[21, 5, 298, 324, 45, 319, 264],⟨areaIndex (0,2,8),true,(176791/500000)⟩⟩,
   .regular ⟨.polynomial 72,[289, 325, 53, 320, 57, 6, 265],⟨areaIndex (0,8,9),true,(342923/1000000)⟩⟩, .regular ⟨.polynomial 73,[283, 23, 295, 22, 5, 308, 265],⟨areaIndex (2,4,7),true,(151067/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[40, 68, 282, 23, 10, 309, 267],⟨areaIndex (4,7,8),true,(115373/1000000)⟩⟩, .regular ⟨.polynomial 85,[283, 60, 281, 310, 51, 69, 268],⟨areaIndex (7,8,9),true,(155191/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[27, 308, 284, 67, 45, 23, 34],⟨areaIndex (0,5,8),true,(212619/1000000)⟩⟩, .regular ⟨.polynomial 86,[21, 309, 50, 24, 285, 310, 35],⟨areaIndex (5,6,8),true,(85933/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(85933/500000)⟩, ⟨areaIndex (0,5,8),true,(212619/1000000)⟩, ⟨areaIndex (7,8,9),true,(155191/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(115373/1000000)⟩, ⟨areaIndex (2,4,7),true,(151067/1000000)⟩, ⟨areaIndex (0,8,9),true,(342923/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(176791/500000)⟩, ⟨areaIndex (4,5,6),true,(212859/1000000)⟩, ⟨areaIndex (0,3,6),true,(126971/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(175769/1000000)⟩, ⟨areaIndex (2,4,9),true,(60731/500000)⟩, ⟨areaIndex (0,2,9),true,(12071/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[23, 333, 321, 25, 30, 309, 194],⟨areaIndex (0,4,6),true,(64673/500000)⟩⟩, .regular ⟨.polynomial 76,[35, 304, 55, 29, 60, 305, 203],⟨areaIndex (1,7,9),true,(306133/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[297, 303, 22, 43, 305, 16, 204],⟨areaIndex (4,8,9),true,(111187/1000000)⟩⟩, .regular ⟨.polynomial 35,[36, 289, 329, 37, 334, 20, 280],⟨areaIndex (1,3,8),true,(306119/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[73, 290, 314, 33, 335, 48, 198],⟨areaIndex (0,4,8),true,(143413/1000000)⟩⟩, .regular ⟨.polynomial 78,[40, 289, 305, 66, 321, 291, 198],⟨areaIndex (2,5,8),true,(134331/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[338, 5, 317],⟨areaIndex (0,1,4),true,(157673/500000)⟩⟩, .regular ⟨.polynomial 41,[339, 328, 28],⟨areaIndex (0,1,7),true,(4939/12500)⟩⟩,
   .regular ⟨.polynomial 43,[3, 55, 11],⟨areaIndex (0,4,7),true,(205023/500000)⟩⟩, .regular ⟨.polynomial 79,[4, 14, 6],⟨areaIndex (0,4,9),true,(597523/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 320, 51],⟨areaIndex (1,3,4),true,(110933/200000)⟩⟩, .regular ⟨.polynomial 87,[7, 72, 26],⟨areaIndex (1,3,5),true,(833519/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(833519/1000000)⟩, ⟨areaIndex (1,3,4),true,(110933/200000)⟩, ⟨areaIndex (0,4,9),true,(597523/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(205023/500000)⟩, ⟨areaIndex (0,1,7),true,(4939/12500)⟩, ⟨areaIndex (0,1,4),true,(157673/500000)⟩,
   ⟨areaIndex (2,5,8),true,(134331/1000000)⟩, ⟨areaIndex (0,4,8),true,(143413/1000000)⟩, ⟨areaIndex (1,3,8),true,(306119/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(111187/1000000)⟩, ⟨areaIndex (1,7,9),true,(306133/1000000)⟩, ⟨areaIndex (0,4,6),true,(64673/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 47,[323, 321, 19],⟨areaIndex (1,4,5),true,(398859/1000000)⟩⟩, .regular ⟨.polynomial 50,[322, 319, 13],⟨areaIndex (1,5,8),true,(178933/500000)⟩⟩,
   .regular ⟨.polynomial 88,[208, 0, 300],⟨areaIndex (1,7,8),false,(3779/10000)⟩⟩, .regular ⟨.polynomial 80,[49, 13, 58],⟨areaIndex (1,5,9),true,(278701/500000)⟩⟩,
   .regular ⟨.polynomial 51,[320, 20, 34],⟨areaIndex (2,3,4),true,(366079/1000000)⟩⟩, .regular ⟨.polynomial 52,[11, 26, 303],⟨areaIndex (2,5,7),true,(4031/10000)⟩⟩,
   .regular ⟨.polynomial 54,[308, 21, 69],⟨areaIndex (4,6,7),true,(357863/1000000)⟩⟩, .regular ⟨.polynomial 89,[19, 305, 70],⟨areaIndex (5,6,7),true,(103589/250000)⟩⟩,
   .regular ⟨.polynomial 55,[306, 304, 22],⟨areaIndex (5,7,9),true,(341191/1000000)⟩⟩, .support 90 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [13, 297] ⟨areaIndex (0,1,9),true,(49007/250000)⟩,
   .regular ⟨.polynomial 56,[50],⟨areaIndex (1,2,5),true,(473057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[302, 64, 18, 349, 344, 60, 4],⟨areaIndex (6,7,8),true,(75757/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(75757/500000)⟩, ⟨areaIndex (1,2,5),true,(473057/1000000)⟩, ⟨areaIndex (0,1,9),true,(49007/250000)⟩,
   ⟨areaIndex (5,7,9),true,(341191/1000000)⟩, ⟨areaIndex (5,6,7),true,(103589/250000)⟩, ⟨areaIndex (4,6,7),true,(357863/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(4031/10000)⟩, ⟨areaIndex (2,3,4),true,(366079/1000000)⟩, ⟨areaIndex (1,5,9),true,(278701/500000)⟩,
   ⟨areaIndex (1,7,8),false,(3779/10000)⟩, ⟨areaIndex (1,5,8),true,(178933/500000)⟩, ⟨areaIndex (1,4,5),true,(398859/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[302, 39, 25, 350, 16, 337, 58],⟨areaIndex (1,7,8),true,(273507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[302, 311, 72, 26, 358, 219],⟨areaIndex (1,5,8),false,(448823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,7, true⟩,[303, 312, 73, 27, 17, 70],⟨areaIndex (4,7,8),true,(116059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[302, 331, 340, 62, 358, 33, 353],⟨areaIndex (0,7,8),true,(38211/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[303, 332, 341, 63, 17, 11],⟨areaIndex (3,4,7),true,(24677/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[304, 333, 342, 64, 17, 334],⟨areaIndex (3,5,7),true,(42729/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[305, 334, 343, 65, 17, 332, 328],⟨areaIndex (4,5,7),true,(2741/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[306, 335, 344, 66, 15, 51, 296],⟨areaIndex (5,7,9),false,(494671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,7, true⟩,[226, 12, 53, 341, 226],⟨areaIndex (1,6,7),false,(32141/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[227, 13, 54, 342, 20, 2],⟨areaIndex (4,5,6),true,(219101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[228, 320, 9, 20, 23, 332, 5],⟨areaIndex (3,4,8),true,(78963/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[229, 321, 10, 21, 23, 5],⟨areaIndex (3,5,8),true,(92893/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(92893/500000)⟩, ⟨areaIndex (3,4,8),true,(78963/500000)⟩, ⟨areaIndex (4,5,6),true,(219101/1000000)⟩,
   ⟨areaIndex (1,6,7),false,(32141/100000)⟩, ⟨areaIndex (5,7,9),false,(494671/1000000)⟩, ⟨areaIndex (4,5,7),true,(2741/15625)⟩,
   ⟨areaIndex (3,5,7),true,(42729/200000)⟩, ⟨areaIndex (3,4,7),true,(24677/200000)⟩, ⟨areaIndex (0,7,8),true,(38211/250000)⟩,
   ⟨areaIndex (4,7,8),true,(116059/1000000)⟩, ⟨areaIndex (1,5,8),false,(448823/1000000)⟩, ⟨areaIndex (1,7,8),true,(273507/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 6,1,3, false⟩,[10, 36, 342, 345, 24, 32],⟨areaIndex (1,3,6),true,(118071/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,7, true⟩,[11, 37, 343, 346, 350, 7, 331],⟨areaIndex (3,6,7),true,(58999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[240, 8, 20, 342, 312, 310, 25],⟨areaIndex (1,4,7),false,(3039/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[241, 9, 21, 343, 342, 334],⟨areaIndex (3,7,9),true,(46533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[305, 19, 0, 10, 68, 17, 356],⟨areaIndex (1,2,7),true,(297317/1000000)⟩⟩, .regular ⟨.polynomial 58,[347, 17],⟨areaIndex (1,5,7),true,(187841/250000)⟩⟩,
   .regular ⟨.polynomial 59,[374, 50, 5],⟨areaIndex (0,1,3),true,(456113/1000000)⟩⟩, .regular ⟨.polynomial 91,[369, 44, 7],⟨areaIndex (0,3,5),true,(98281/200000)⟩⟩,
   .regular ⟨.polynomial 0,[45, 16, 330],⟨areaIndex (0,5,7),true,(458463/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 358, 349],⟨areaIndex (1,2,3),true,(483317/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[42, 356, 11],⟨areaIndex (1,3,4),true,(111409/200000)⟩⟩, .regular ⟨.polynomial 82,[43, 33, 11],⟨areaIndex (1,3,5),true,(849771/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(849771/1000000)⟩, ⟨areaIndex (1,3,4),true,(111409/200000)⟩, ⟨areaIndex (1,2,3),true,(483317/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(458463/1000000)⟩, ⟨areaIndex (0,3,5),true,(98281/200000)⟩, ⟨areaIndex (0,1,3),true,(456113/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(187841/250000)⟩, ⟨areaIndex (1,2,7),true,(297317/1000000)⟩, ⟨areaIndex (3,7,9),true,(46533/500000)⟩,
   ⟨areaIndex (1,4,7),false,(3039/5000)⟩, ⟨areaIndex (3,6,7),true,(58999/500000)⟩, ⟨areaIndex (1,3,6),true,(118071/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 98,[361, 46, 8],⟨areaIndex (1,3,9),true,(492199/1000000)⟩⟩, .regular ⟨.polynomial 92,[360, 358, 15],⟨areaIndex (1,4,5),true,(405101/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[354, 54, 21],⟨areaIndex (2,3,4),true,(91863/250000)⟩⟩, .regular ⟨.polynomial 65,[341, 24, 27],⟨areaIndex (4,6,7),true,(360573/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[52, 338, 28],⟨areaIndex (5,6,7),true,(20819/50000)⟩⟩, .regular ⟨.polynomial 67,[362, 28, 11, 359, 27],⟨areaIndex (1,6,7),true,(106181/500000)⟩⟩,
   .regular ⟨.polynomial 93,[11, 349, 10, 5, 325],⟨areaIndex (0,3,9),true,(281977/500000)⟩⟩, .regular ⟨.polynomial 68,[8, 359, 368, 4, 330],⟨areaIndex (3,4,7),true,(123887/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 360, 369, 361, 331],⟨areaIndex (3,5,7),true,(215823/1000000)⟩⟩, .regular ⟨.polynomial 99,[361, 352, 360, 0, 259],⟨areaIndex (3,7,9),true,(93289/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[391, 5, 13, 367, 252],⟨areaIndex (0,5,6),true,(9817/100000)⟩⟩, .regular ⟨.polynomial 13,[11, 345, 45, 2, 253],⟨areaIndex (3,5,8),true,(3771/20000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(3771/20000)⟩, ⟨areaIndex (0,5,6),true,(9817/100000)⟩, ⟨areaIndex (3,7,9),true,(93289/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(215823/1000000)⟩, ⟨areaIndex (3,4,7),true,(123887/1000000)⟩, ⟨areaIndex (0,3,9),true,(281977/500000)⟩,
   ⟨areaIndex (1,6,7),true,(106181/500000)⟩, ⟨areaIndex (5,6,7),true,(20819/50000)⟩, ⟨areaIndex (4,6,7),true,(360573/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(91863/250000)⟩, ⟨areaIndex (1,4,5),true,(405101/1000000)⟩, ⟨areaIndex (1,3,9),true,(492199/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 95,[10, 346, 46, 29, 254],⟨areaIndex (4,5,8),true,(121207/1000000)⟩⟩, .regular ⟨.polynomial 100,[372, 8, 370, 9, 28],⟨areaIndex (4,5,6),true,(224811/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[393, 348, 34, 48, 47],⟨areaIndex (0,5,8),true,(106701/500000)⟩⟩, .regular ⟨.polynomial 97,[41, 366, 8, 379, 333],⟨areaIndex (0,2,9),true,(100403/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 352, 54, 364, 340],⟨areaIndex (2,4,9),true,(125919/1000000)⟩⟩, .regular ⟨.polynomial 101,[381, 44, 49, 365, 258],⟨areaIndex (2,5,9),true,(83101/500000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 387, 9, 398, 379, 7, 260],⟨areaIndex (0,3,6),true,(130591/1000000)⟩⟩, .regular ⟨.polynomial 28,[21, 4, 372, 398, 44, 393, 338],⟨areaIndex (0,2,8),true,(4537/12500)⟩⟩,
   .regular ⟨.polynomial 72,[363, 399, 52, 394, 19, 5, 339],⟨areaIndex (0,8,9),true,(17699/50000)⟩⟩, .regular ⟨.polynomial 73,[357, 23, 369, 22, 4, 382, 339],⟨areaIndex (2,4,7),true,(154081/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[52, 66, 356, 24, 64, 383, 341],⟨areaIndex (2,7,8),true,(182633/1000000)⟩⟩, .regular ⟨.polynomial 74,[40, 67, 357, 24, 10, 384, 342],⟨areaIndex (4,7,8),true,(117937/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(117937/1000000)⟩, ⟨areaIndex (2,7,8),true,(182633/1000000)⟩, ⟨areaIndex (2,4,7),true,(154081/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(17699/50000)⟩, ⟨areaIndex (0,2,8),true,(4537/12500)⟩, ⟨areaIndex (0,3,6),true,(130591/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(83101/500000)⟩, ⟨areaIndex (2,4,9),true,(125919/1000000)⟩, ⟨areaIndex (0,2,9),true,(100403/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(106701/500000)⟩, ⟨areaIndex (4,5,6),true,(224811/1000000)⟩, ⟨areaIndex (4,5,8),true,(121207/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 85,[358, 23, 356, 385, 51, 68, 343],⟨areaIndex (7,8,9),true,(32089/200000)⟩⟩, .regular ⟨.polynomial 75,[28, 383, 359, 66, 45, 23, 34],⟨areaIndex (0,5,8),true,(13767/62500)⟩⟩,
   .regular ⟨.polynomial 86,[21, 384, 50, 24, 360, 385, 35],⟨areaIndex (5,6,8),true,(7157/40000)⟩⟩, .regular ⟨.polynomial 103,[365, 408, 395, 25, 70, 384, 49],⟨areaIndex (0,4,6),true,(132927/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[371, 377, 10, 41, 379, 15, 278],⟨areaIndex (4,8,9),true,(56263/500000)⟩⟩, .regular ⟨.polynomial 35,[34, 363, 403, 35, 408, 20, 354],⟨areaIndex (1,3,8),true,(19407/62500)⟩⟩,
   .regular ⟨.polynomial 36,[71, 364, 388, 33, 409, 47, 272],⟨areaIndex (0,4,8),true,(4559/31250)⟩⟩, .regular ⟨.polynomial 78,[38, 363, 379, 65, 395, 365, 272],⟨areaIndex (2,5,8),true,(138383/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[34, 59, 32, 380, 57, 22, 282],⟨areaIndex (1,7,9),true,(317599/1000000)⟩⟩, .regular ⟨.polynomial 40,[413, 5, 392],⟨areaIndex (0,1,4),true,(318927/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[414, 403, 28],⟨areaIndex (0,1,7),true,(199181/500000)⟩⟩, .regular ⟨.polynomial 105,[0, 359, 2],⟨areaIndex (0,1,9),true,(100247/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(100247/500000)⟩, ⟨areaIndex (0,1,7),true,(199181/500000)⟩, ⟨areaIndex (0,1,4),true,(318927/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(317599/1000000)⟩, ⟨areaIndex (2,5,8),true,(138383/1000000)⟩, ⟨areaIndex (0,4,8),true,(4559/31250)⟩,
   ⟨areaIndex (1,3,8),true,(19407/62500)⟩, ⟨areaIndex (4,8,9),true,(56263/500000)⟩, ⟨areaIndex (0,4,6),true,(132927/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(7157/40000)⟩, ⟨areaIndex (0,5,8),true,(13767/62500)⟩, ⟨areaIndex (7,8,9),true,(32089/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 43,[5, 56, 12],⟨areaIndex (0,4,7),true,(416669/1000000)⟩⟩, .regular ⟨.polynomial 79,[6, 16, 8],⟨areaIndex (0,4,9),true,(306197/500000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 396, 51],⟨areaIndex (1,3,4),true,(280719/500000)⟩⟩, .regular ⟨.polynomial 87,[9, 73, 27],⟨areaIndex (1,3,5),true,(26779/31250)⟩⟩,
   .regular ⟨.polynomial 47,[399, 397, 26],⟨areaIndex (1,4,5),true,(410811/1000000)⟩⟩, .regular ⟨.polynomial 50,[398, 395, 14],⟨areaIndex (1,5,8),true,(14597/40000)⟩⟩,
   .regular ⟨.polynomial 88,[284, 0, 376],⟨areaIndex (1,7,8),false,(370841/1000000)⟩⟩, .regular ⟨.polynomial 80,[49, 10, 59],⟨areaIndex (1,5,9),true,(143573/250000)⟩⟩,
   .regular ⟨.polynomial 51,[396, 22, 36],⟨areaIndex (2,3,4),true,(46371/125000)⟩⟩, .regular ⟨.polynomial 52,[13, 22, 379],⟨areaIndex (2,5,7),true,(6469/15625)⟩⟩,
   .regular ⟨.polynomial 54,[384, 22, 70],⟨areaIndex (4,6,7),true,(362451/1000000)⟩⟩, .regular ⟨.polynomial 89,[20, 381, 71],⟨areaIndex (5,6,7),true,(423439/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(423439/1000000)⟩, ⟨areaIndex (4,6,7),true,(362451/1000000)⟩, ⟨areaIndex (2,5,7),true,(6469/15625)⟩,
   ⟨areaIndex (2,3,4),true,(46371/125000)⟩, ⟨areaIndex (1,5,9),true,(143573/250000)⟩, ⟨areaIndex (1,7,8),false,(370841/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(14597/40000)⟩, ⟨areaIndex (1,4,5),true,(410811/1000000)⟩, ⟨areaIndex (1,3,5),true,(26779/31250)⟩,
   ⟨areaIndex (1,3,4),true,(280719/500000)⟩, ⟨areaIndex (0,4,9),true,(306197/500000)⟩, ⟨areaIndex (0,4,7),true,(416669/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 55,[382, 380, 23],⟨areaIndex (5,7,9),true,(69289/200000)⟩⟩, .regular ⟨.polynomial 56,[51],⟨areaIndex (1,2,5),true,(483317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[377, 63, 19, 424, 419, 60, 3],⟨areaIndex (6,7,8),true,(152849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[377, 39, 25, 425, 16, 412, 57],⟨areaIndex (1,7,8),true,(17389/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[377, 386, 72, 26, 433, 294],⟨areaIndex (1,5,8),false,(22323/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,7, true⟩,[378, 387, 73, 27, 16, 70],⟨areaIndex (4,7,8),true,(11801/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[377, 406, 415, 61, 433, 34, 428],⟨areaIndex (0,7,8),true,(154101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[378, 407, 416, 62, 16, 10],⟨areaIndex (3,4,7),true,(124947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[379, 408, 417, 63, 16, 409],⟨areaIndex (3,5,7),true,(108391/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[380, 409, 418, 64, 16, 407, 403],⟨areaIndex (4,5,7),true,(88513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[381, 410, 419, 65, 14, 40, 371],⟨areaIndex (5,7,9),false,(492051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,7, true⟩,[301, 11, 53, 416, 301],⟨areaIndex (1,6,7),false,(312327/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,6,7),false,(312327/1000000)⟩, ⟨areaIndex (5,7,9),false,(492051/1000000)⟩, ⟨areaIndex (4,5,7),true,(88513/500000)⟩,
   ⟨areaIndex (3,5,7),true,(108391/500000)⟩, ⟨areaIndex (3,4,7),true,(124947/1000000)⟩, ⟨areaIndex (0,7,8),true,(154101/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(11801/100000)⟩, ⟨areaIndex (1,5,8),false,(22323/50000)⟩, ⟨areaIndex (1,7,8),true,(17389/62500)⟩,
   ⟨areaIndex (6,7,8),true,(152849/1000000)⟩, ⟨areaIndex (1,2,5),true,(483317/1000000)⟩, ⟨areaIndex (5,7,9),true,(69289/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[302, 12, 54, 417, 19, 2],⟨areaIndex (4,5,6),true,(229759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[303, 395, 9, 19, 22, 407, 5],⟨areaIndex (3,4,8),true,(9977/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[304, 396, 10, 20, 22, 5],⟨areaIndex (3,5,8),true,(95807/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,1,3, false⟩,[10, 36, 417, 420, 23, 33],⟨areaIndex (1,3,6),true,(243183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,3,7, true⟩,[11, 37, 418, 421, 425, 7, 406],⟨areaIndex (3,6,7),true,(1856/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[315, 8, 19, 417, 387, 385, 24],⟨areaIndex (1,4,7),false,(151321/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[316, 9, 20, 418, 417, 409],⟨areaIndex (3,7,9),true,(93387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[380, 18, 0, 10, 69, 17, 431],⟨areaIndex (1,2,7),true,(305527/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[422, 17],⟨areaIndex (1,5,7),true,(752699/1000000)⟩⟩, .regular ⟨.polynomial 59,[449, 50, 5],⟨areaIndex (0,1,3),true,(233387/500000)⟩⟩,
   .regular ⟨.polynomial 91,[444, 44, 7],⟨areaIndex (0,3,5),true,(252443/500000)⟩⟩, .regular ⟨.polynomial 0,[45, 16, 405],⟨areaIndex (0,5,7),true,(467373/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(467373/1000000)⟩, ⟨areaIndex (0,3,5),true,(252443/500000)⟩, ⟨areaIndex (0,1,3),true,(233387/500000)⟩,
   ⟨areaIndex (1,5,7),true,(752699/1000000)⟩, ⟨areaIndex (1,2,7),true,(305527/1000000)⟩, ⟨areaIndex (3,7,9),true,(93387/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(151321/250000)⟩, ⟨areaIndex (3,6,7),true,(1856/15625)⟩, ⟨areaIndex (1,3,6),true,(243183/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(95807/500000)⟩, ⟨areaIndex (3,4,8),true,(9977/62500)⟩, ⟨areaIndex (4,5,6),true,(229759/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 0,[397, 17, 406],⟨areaIndex (0,5,8),false,(19279/62500)⟩⟩, .regular ⟨.polynomial 1,[5, 434, 425],⟨areaIndex (1,2,3),true,(491527/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[44, 432, 12],⟨areaIndex (1,3,4),true,(70393/125000)⟩⟩, .regular ⟨.polynomial 82,[45, 33, 12],⟨areaIndex (1,3,5),true,(867051/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[437, 43, 9],⟨areaIndex (1,3,9),true,(251993/500000)⟩⟩, .regular ⟨.polynomial 92,[436, 434, 16],⟨areaIndex (1,4,5),true,(415759/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[430, 56, 22],⟨areaIndex (2,3,4),true,(93007/250000)⟩⟩, .regular ⟨.polynomial 65,[417, 25, 28],⟨areaIndex (4,6,7),true,(363859/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[53, 414, 29],⟨areaIndex (5,6,7),true,(212387/500000)⟩⟩, .regular ⟨.polynomial 93,[11, 424, 10, 4, 400],⟨areaIndex (0,3,9),true,(292069/500000)⟩⟩,
   .regular ⟨.polynomial 68,[7, 434, 443, 3, 405],⟨areaIndex (3,4,7),true,(62659/500000)⟩⟩, .regular ⟨.polynomial 12,[7, 435, 444, 436, 406],⟨areaIndex (3,5,7),true,(109069/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(109069/500000)⟩, ⟨areaIndex (3,4,7),true,(62659/500000)⟩, ⟨areaIndex (0,3,9),true,(292069/500000)⟩,
   ⟨areaIndex (5,6,7),true,(212387/500000)⟩, ⟨areaIndex (4,6,7),true,(363859/1000000)⟩, ⟨areaIndex (2,3,4),true,(93007/250000)⟩,
   ⟨areaIndex (1,4,5),true,(415759/1000000)⟩, ⟨areaIndex (1,3,9),true,(251993/500000)⟩, ⟨areaIndex (1,3,5),true,(867051/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(70393/125000)⟩, ⟨areaIndex (1,2,3),true,(491527/1000000)⟩, ⟨areaIndex (0,5,8),false,(19279/62500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 99,[436, 427, 435, 0, 334],⟨areaIndex (3,7,9),true,(46763/500000)⟩⟩, .regular ⟨.polynomial 94,[466, 4, 13, 442, 327],⟨areaIndex (0,5,6),true,(6257/62500)⟩⟩,
   .regular ⟨.polynomial 13,[10, 420, 44, 2, 328],⟨areaIndex (3,5,8),true,(193347/1000000)⟩⟩, .regular ⟨.polynomial 95,[9, 421, 45, 29, 329],⟨areaIndex (4,5,8),true,(124603/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[447, 7, 445, 8, 28],⟨areaIndex (4,5,6),true,(234827/1000000)⟩⟩, .regular ⟨.polynomial 96,[468, 423, 34, 47, 46],⟨areaIndex (0,5,8),true,(22161/100000)⟩⟩,
   .regular ⟨.polynomial 97,[54, 441, 8, 454, 408],⟨areaIndex (0,2,9),true,(5183/50000)⟩⟩, .regular ⟨.polynomial 20,[0, 427, 53, 439, 415],⟨areaIndex (2,4,9),true,(129189/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[456, 43, 48, 440, 333],⟨areaIndex (2,5,9),true,(85149/500000)⟩⟩, .regular ⟨.polynomial 25,[17, 462, 9, 473, 454, 7, 335],⟨areaIndex (0,3,6),true,(8313/62500)⟩⟩,
   .regular ⟨.polynomial 28,[20, 4, 447, 473, 44, 468, 413],⟨areaIndex (0,2,8),true,(46221/125000)⟩⟩, .regular ⟨.polynomial 72,[438, 474, 51, 469, 18, 5, 414],⟨areaIndex (0,8,9),true,(90571/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(90571/250000)⟩, ⟨areaIndex (0,2,8),true,(46221/125000)⟩, ⟨areaIndex (0,3,6),true,(8313/62500)⟩,
   ⟨areaIndex (2,5,9),true,(85149/500000)⟩, ⟨areaIndex (2,4,9),true,(129189/1000000)⟩, ⟨areaIndex (0,2,9),true,(5183/50000)⟩,
   ⟨areaIndex (0,5,8),true,(22161/100000)⟩, ⟨areaIndex (4,5,6),true,(234827/1000000)⟩, ⟨areaIndex (4,5,8),true,(124603/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(193347/1000000)⟩, ⟨areaIndex (0,5,6),true,(6257/62500)⟩, ⟨areaIndex (3,7,9),true,(46763/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 73,[432, 22, 444, 21, 4, 457, 414],⟨areaIndex (2,4,7),true,(156403/1000000)⟩⟩, .regular ⟨.polynomial 102,[51, 67, 431, 23, 65, 458, 416],⟨areaIndex (2,7,8),true,(47249/250000)⟩⟩,
   .regular ⟨.polynomial 74,[40, 68, 432, 23, 10, 459, 417],⟨areaIndex (4,7,8),true,(120109/1000000)⟩⟩, .regular ⟨.polynomial 85,[433, 22, 431, 460, 50, 69, 418],⟨areaIndex (7,8,9),true,(82357/500000)⟩⟩,
   .regular ⟨.polynomial 75,[28, 458, 434, 66, 45, 22, 34],⟨areaIndex (0,5,8),true,(226661/1000000)⟩⟩, .regular ⟨.polynomial 86,[20, 459, 50, 23, 435, 460, 35],⟨areaIndex (5,6,8),true,(184543/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[440, 483, 470, 24, 71, 459, 49],⟨areaIndex (0,4,6),true,(68183/500000)⟩⟩, .regular ⟨.polynomial 106,[31, 457, 437, 483, 48, 460, 30],⟨areaIndex (1,6,7),true,(215409/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[447, 453, 11, 42, 455, 16, 354],⟨areaIndex (4,8,9),true,(28477/250000)⟩⟩, .regular ⟨.polynomial 35,[35, 439, 479, 36, 484, 21, 430],⟨areaIndex (1,3,8),true,(313683/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[72, 440, 464, 34, 485, 48, 348],⟨areaIndex (0,4,8),true,(147829/1000000)⟩⟩, .regular ⟨.polynomial 78,[39, 439, 455, 65, 471, 441, 348],⟨areaIndex (2,5,8),true,(141207/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(141207/1000000)⟩, ⟨areaIndex (0,4,8),true,(147829/1000000)⟩, ⟨areaIndex (1,3,8),true,(313683/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(28477/250000)⟩, ⟨areaIndex (1,6,7),true,(215409/1000000)⟩, ⟨areaIndex (0,4,6),true,(68183/500000)⟩,
   ⟨areaIndex (5,6,8),true,(184543/1000000)⟩, ⟨areaIndex (0,5,8),true,(226661/1000000)⟩, ⟨areaIndex (7,8,9),true,(82357/500000)⟩,
   ⟨areaIndex (4,7,8),true,(120109/1000000)⟩, ⟨areaIndex (2,7,8),true,(47249/250000)⟩, ⟨areaIndex (2,4,7),true,(156403/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 104,[34, 59, 32, 456, 58, 23, 358],⟨areaIndex (1,7,9),true,(40811/125000)⟩⟩, .regular ⟨.polynomial 40,[489, 6, 468],⟨areaIndex (0,1,4),true,(161183/500000)⟩⟩,
   .regular ⟨.polynomial 41,[490, 479, 6],⟨areaIndex (0,1,7),true,(401409/1000000)⟩⟩, .regular ⟨.polynomial 105,[0, 435, 2],⟨areaIndex (0,1,9),true,(21243/100000)⟩⟩,
   .regular ⟨.polynomial 79,[5, 16, 7],⟨areaIndex (0,4,9),true,(624021/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 471, 51],⟨areaIndex (1,3,4),true,(113263/200000)⟩⟩,
   .regular ⟨.polynomial 87,[8, 72, 27],⟨areaIndex (1,3,5),true,(174391/200000)⟩⟩, .regular ⟨.polynomial 47,[474, 472, 26],⟨areaIndex (1,4,5),true,(420827/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[473, 470, 14],⟨areaIndex (1,5,8),true,(370543/1000000)⟩⟩, .regular ⟨.polynomial 88,[359, 0, 451],⟨areaIndex (1,7,8),false,(365223/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[49, 9, 59],⟨areaIndex (1,5,9),true,(9174/15625)⟩⟩, .regular ⟨.polynomial 51,[471, 22, 36],⟨areaIndex (2,3,4),true,(374721/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(374721/1000000)⟩, ⟨areaIndex (1,5,9),true,(9174/15625)⟩, ⟨areaIndex (1,7,8),false,(365223/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(370543/1000000)⟩, ⟨areaIndex (1,4,5),true,(420827/1000000)⟩, ⟨areaIndex (1,3,5),true,(174391/200000)⟩,
   ⟨areaIndex (1,3,4),true,(113263/200000)⟩, ⟨areaIndex (0,4,9),true,(624021/1000000)⟩, ⟨areaIndex (0,1,9),true,(21243/100000)⟩,
   ⟨areaIndex (0,1,7),true,(401409/1000000)⟩, ⟨areaIndex (0,1,4),true,(161183/500000)⟩, ⟨areaIndex (1,7,9),true,(40811/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 52,[12, 22, 454],⟨areaIndex (2,5,7),true,(423203/1000000)⟩⟩, .regular ⟨.polynomial 54,[459, 22, 70],⟨areaIndex (4,6,7),true,(182979/500000)⟩⟩,
   .regular ⟨.polynomial 89,[20, 456, 71],⟨areaIndex (5,6,7),true,(53799/125000)⟩⟩, .regular ⟨.polynomial 55,[457, 455, 23],⟨areaIndex (5,7,9),true,(175357/500000)⟩⟩,
   .regular ⟨.polynomial 56,[50],⟨areaIndex (1,2,5),true,(491527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[452, 63, 18, 499, 494, 60, 3],⟨areaIndex (6,7,8),true,(9617/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[452, 39, 25, 500, 15, 487, 57],⟨areaIndex (1,7,8),true,(14081/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[452, 461, 72, 26, 508, 369],⟨areaIndex (1,5,8),false,(88917/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[451, 480, 489, 60, 507, 33, 502],⟨areaIndex (0,7,8),true,(155013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[452, 481, 490, 61, 15, 9],⟨areaIndex (3,4,7),true,(15763/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[453, 482, 491, 62, 15, 483],⟨areaIndex (3,5,7),true,(43759/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[454, 483, 492, 63, 15, 481, 477],⟨areaIndex (4,5,7),true,(2787/15625)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(2787/15625)⟩, ⟨areaIndex (3,5,7),true,(43759/200000)⟩, ⟨areaIndex (3,4,7),true,(15763/125000)⟩,
   ⟨areaIndex (0,7,8),true,(155013/1000000)⟩, ⟨areaIndex (1,5,8),false,(88917/200000)⟩, ⟨areaIndex (1,7,8),true,(14081/50000)⟩,
   ⟨areaIndex (6,7,8),true,(9617/62500)⟩, ⟨areaIndex (1,2,5),true,(491527/1000000)⟩, ⟨areaIndex (5,7,9),true,(175357/500000)⟩,
   ⟨areaIndex (5,6,7),true,(53799/125000)⟩, ⟨areaIndex (4,6,7),true,(182979/500000)⟩, ⟨areaIndex (2,5,7),true,(423203/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,1,7, true⟩,[374, 9, 28, 489, 374],⟨areaIndex (1,6,7),false,(152687/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[375, 10, 29, 490, 17, 1],⟨areaIndex (4,5,6),true,(119279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[376, 468, 7, 17, 20, 480, 4],⟨areaIndex (3,4,8),true,(160913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[377, 469, 8, 18, 20, 4],⟨areaIndex (3,5,8),true,(19567/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,1,3, false⟩,[8, 34, 490, 493, 21, 30],⟨areaIndex (1,3,6),true,(15501/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,7, true⟩,[9, 35, 491, 494, 498, 6, 479],⟨areaIndex (3,6,7),true,(59657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[388, 7, 17, 490, 460, 458, 22],⟨areaIndex (1,4,7),false,(150793/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[389, 8, 18, 491, 490, 482],⟨areaIndex (3,7,9),true,(46797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, true⟩,[390, 9, 19, 492, 47, 453],⟨areaIndex (5,7,9),false,(489009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[454, 17, 1, 10, 67, 16, 505],⟨areaIndex (1,2,7),true,(62441/200000)⟩⟩,
   .regular ⟨.polynomial 58,[496, 16],⟨areaIndex (1,5,7),true,(376861/500000)⟩⟩, .regular ⟨.polynomial 59,[523, 49, 6],⟨areaIndex (0,1,3),true,(59253/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(59253/125000)⟩, ⟨areaIndex (1,5,7),true,(376861/500000)⟩, ⟨areaIndex (1,2,7),true,(62441/200000)⟩,
   ⟨areaIndex (5,7,9),false,(489009/1000000)⟩, ⟨areaIndex (3,7,9),true,(46797/500000)⟩, ⟨areaIndex (1,4,7),false,(150793/250000)⟩,
   ⟨areaIndex (3,6,7),true,(59657/500000)⟩, ⟨areaIndex (1,3,6),true,(15501/62500)⟩, ⟨areaIndex (3,5,8),true,(19567/100000)⟩,
   ⟨areaIndex (3,4,8),true,(160913/1000000)⟩, ⟨areaIndex (4,5,6),true,(119279/500000)⟩, ⟨areaIndex (1,6,7),false,(152687/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 91,[518, 43, 8],⟨areaIndex (0,3,5),true,(515331/1000000)⟩⟩, .regular ⟨.polynomial 0,[44, 16, 479],⟨areaIndex (0,5,7),true,(237337/500000)⟩⟩,
   .regular ⟨.polynomial 0,[471, 17, 480],⟨areaIndex (0,5,8),false,(9611/31250)⟩⟩, .regular ⟨.polynomial 1,[5, 508, 499],⟨areaIndex (1,2,3),true,(99641/200000)⟩⟩,
   .regular ⟨.polynomial 3,[42, 506, 13],⟨areaIndex (1,3,4),true,(141899/250000)⟩⟩, .regular ⟨.polynomial 82,[43, 32, 13],⟨areaIndex (1,3,5),true,(109987/125000)⟩⟩,
   .regular ⟨.polynomial 98,[511, 41, 10],⟨areaIndex (1,3,9),true,(256541/500000)⟩⟩, .regular ⟨.polynomial 92,[510, 508, 17],⟨areaIndex (1,4,5),true,(212279/500000)⟩⟩,
   .regular ⟨.polynomial 63,[504, 55, 22],⟨areaIndex (2,3,4),true,(375507/1000000)⟩⟩, .regular ⟨.polynomial 65,[491, 54, 27],⟨areaIndex (4,6,7),true,(366981/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[52, 488, 28],⟨areaIndex (5,6,7),true,(86283/200000)⟩⟩, .regular ⟨.polynomial 93,[11, 498, 10, 4, 474],⟨areaIndex (0,3,9),true,(59927/100000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(59927/100000)⟩, ⟨areaIndex (5,6,7),true,(86283/200000)⟩, ⟨areaIndex (4,6,7),true,(366981/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(375507/1000000)⟩, ⟨areaIndex (1,4,5),true,(212279/500000)⟩, ⟨areaIndex (1,3,9),true,(256541/500000)⟩,
   ⟨areaIndex (1,3,5),true,(109987/125000)⟩, ⟨areaIndex (1,3,4),true,(141899/250000)⟩, ⟨areaIndex (1,2,3),true,(99641/200000)⟩,
   ⟨areaIndex (0,5,8),false,(9611/31250)⟩, ⟨areaIndex (0,5,7),true,(237337/500000)⟩, ⟨areaIndex (0,3,5),true,(515331/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 68,[7, 508, 517, 3, 479],⟨areaIndex (3,4,7),true,(126381/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 509, 518, 510, 480],⟨areaIndex (3,5,7),true,(10993/50000)⟩⟩,
   .regular ⟨.polynomial 99,[510, 501, 509, 0, 408],⟨areaIndex (3,7,9),true,(93703/1000000)⟩⟩, .regular ⟨.polynomial 94,[540, 4, 13, 516, 401],⟨areaIndex (0,5,6),true,(25419/250000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 494, 43, 2, 402],⟨areaIndex (3,5,8),true,(197037/1000000)⟩⟩, .regular ⟨.polynomial 95,[9, 495, 44, 29, 403],⟨areaIndex (4,5,8),true,(12739/100000)⟩⟩,
   .regular ⟨.polynomial 107,[542, 8, 531, 521, 29],⟨areaIndex (0,4,6),true,(35021/250000)⟩⟩, .regular ⟨.polynomial 100,[522, 8, 520, 9, 30],⟨areaIndex (4,5,6),true,(243147/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[543, 498, 35, 47, 46],⟨areaIndex (0,5,8),true,(45663/200000)⟩⟩, .regular ⟨.polynomial 97,[53, 516, 9, 529, 483],⟨areaIndex (0,2,9),true,(26809/250000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 502, 53, 514, 490],⟨areaIndex (2,4,9),true,(32983/250000)⟩⟩, .regular ⟨.polynomial 101,[531, 43, 48, 515, 408],⟨areaIndex (2,5,9),true,(173463/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(173463/1000000)⟩, ⟨areaIndex (2,4,9),true,(32983/250000)⟩, ⟨areaIndex (0,2,9),true,(26809/250000)⟩,
   ⟨areaIndex (0,5,8),true,(45663/200000)⟩, ⟨areaIndex (4,5,6),true,(243147/1000000)⟩, ⟨areaIndex (0,4,6),true,(35021/250000)⟩,
   ⟨areaIndex (4,5,8),true,(12739/100000)⟩, ⟨areaIndex (3,5,8),true,(197037/1000000)⟩, ⟨areaIndex (0,5,6),true,(25419/250000)⟩,
   ⟨areaIndex (3,7,9),true,(93703/1000000)⟩, ⟨areaIndex (3,5,7),true,(10993/50000)⟩, ⟨areaIndex (3,4,7),true,(126381/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 25,[18, 537, 10, 548, 529, 8, 410],⟨areaIndex (0,3,6),true,(67409/500000)⟩⟩, .regular ⟨.polynomial 28,[21, 4, 522, 548, 44, 543, 488],⟨areaIndex (0,2,8),true,(375407/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[513, 549, 51, 544, 19, 5, 489],⟨areaIndex (0,8,9),true,(369001/1000000)⟩⟩, .regular ⟨.polynomial 73,[507, 23, 519, 22, 4, 532, 489],⟨areaIndex (2,4,7),true,(39559/250000)⟩⟩,
   .regular ⟨.polynomial 102,[51, 66, 506, 24, 64, 533, 491],⟨areaIndex (2,7,8),true,(1553/8000)⟩⟩, .regular ⟨.polynomial 74,[41, 67, 507, 24, 11, 534, 492],⟨areaIndex (4,7,8),true,(121781/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[508, 23, 506, 535, 50, 68, 493],⟨areaIndex (7,8,9),true,(16803/100000)⟩⟩, .regular ⟨.polynomial 75,[29, 533, 509, 65, 46, 23, 36],⟨areaIndex (0,5,8),true,(232001/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[21, 534, 50, 24, 510, 535, 37],⟨areaIndex (5,6,8),true,(189163/1000000)⟩⟩, .regular ⟨.polynomial 106,[31, 531, 511, 557, 48, 534, 30],⟨areaIndex (1,6,7),true,(218531/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[521, 527, 10, 43, 529, 16, 428],⟨areaIndex (4,8,9),true,(28749/250000)⟩⟩, .regular ⟨.polynomial 35,[35, 513, 553, 36, 558, 21, 504],⟨areaIndex (1,3,8),true,(315933/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(315933/1000000)⟩, ⟨areaIndex (4,8,9),true,(28749/250000)⟩, ⟨areaIndex (1,6,7),true,(218531/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(189163/1000000)⟩, ⟨areaIndex (0,5,8),true,(232001/1000000)⟩, ⟨areaIndex (7,8,9),true,(16803/100000)⟩,
   ⟨areaIndex (4,7,8),true,(121781/1000000)⟩, ⟨areaIndex (2,7,8),true,(1553/8000)⟩, ⟨areaIndex (2,4,7),true,(39559/250000)⟩,
   ⟨areaIndex (0,8,9),true,(369001/1000000)⟩, ⟨areaIndex (0,2,8),true,(375407/1000000)⟩, ⟨areaIndex (0,3,6),true,(67409/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 36,[70, 514, 538, 34, 559, 48, 422],⟨areaIndex (0,4,8),true,(74743/500000)⟩⟩, .regular ⟨.polynomial 78,[39, 513, 529, 64, 545, 515, 422],⟨areaIndex (2,5,8),true,(143481/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[34, 58, 32, 530, 57, 23, 432],⟨areaIndex (1,7,9),true,(83411/250000)⟩⟩, .regular ⟨.polynomial 40,[563, 20, 542],⟨areaIndex (0,1,4),true,(81521/250000)⟩⟩,
   .regular ⟨.polynomial 41,[564, 553, 6],⟨areaIndex (0,1,7),true,(404531/1000000)⟩⟩, .regular ⟨.polynomial 105,[0, 509, 2],⟨areaIndex (0,1,9),true,(55677/250000)⟩⟩,
   .regular ⟨.polynomial 79,[5, 15, 7],⟨areaIndex (0,4,9),true,(633483/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 545, 52],⟨areaIndex (1,3,4),true,(284923/500000)⟩⟩,
   .regular ⟨.polynomial 87,[8, 71, 27],⟨areaIndex (1,3,5),true,(883513/1000000)⟩⟩, .regular ⟨.polynomial 47,[548, 546, 25],⟨areaIndex (1,4,5),true,(429147/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[547, 544, 13],⟨areaIndex (1,5,8),true,(375163/1000000)⟩⟩, .regular ⟨.polynomial 88,[433, 0, 525],⟨areaIndex (1,7,8),false,(360603/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(360603/1000000)⟩, ⟨areaIndex (1,5,8),true,(375163/1000000)⟩, ⟨areaIndex (1,4,5),true,(429147/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(883513/1000000)⟩, ⟨areaIndex (1,3,4),true,(284923/500000)⟩, ⟨areaIndex (0,4,9),true,(633483/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(55677/250000)⟩, ⟨areaIndex (0,1,7),true,(404531/1000000)⟩, ⟨areaIndex (0,1,4),true,(81521/250000)⟩,
   ⟨areaIndex (1,7,9),true,(83411/250000)⟩, ⟨areaIndex (2,5,8),true,(143481/1000000)⟩, ⟨areaIndex (0,4,8),true,(74743/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 80,[49, 9, 51],⟨areaIndex (1,5,9),true,(598357/1000000)⟩⟩, .regular ⟨.polynomial 51,[545, 21, 36],⟨areaIndex (2,3,4),true,(377617/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[546, 21, 536],⟨areaIndex (2,3,8),true,(3041/8000)⟩⟩, .regular ⟨.polynomial 52,[13, 22, 529],⟨areaIndex (2,5,7),true,(215303/500000)⟩⟩,
   .regular ⟨.polynomial 54,[534, 22, 70],⟨areaIndex (4,6,7),true,(368653/1000000)⟩⟩, .regular ⟨.polynomial 89,[20, 531, 71],⟨areaIndex (5,6,7),true,(87207/200000)⟩⟩,
   .regular ⟨.polynomial 55,[532, 530, 23],⟨areaIndex (5,7,9),true,(35403/100000)⟩⟩, .regular ⟨.polynomial 56,[51],⟨areaIndex (1,2,5),true,(99641/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[527, 65, 19, 574, 569, 62, 3],⟨areaIndex (6,7,8),true,(154649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[527, 40, 25, 575, 16, 562, 58],⟨areaIndex (1,7,8),true,(142251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[527, 536, 73, 26, 583, 444],⟨areaIndex (1,5,8),false,(55403/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[526, 555, 564, 61, 582, 33, 577],⟨areaIndex (0,7,8),true,(155769/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(155769/1000000)⟩, ⟨areaIndex (1,5,8),false,(55403/125000)⟩, ⟨areaIndex (1,7,8),true,(142251/500000)⟩,
   ⟨areaIndex (6,7,8),true,(154649/1000000)⟩, ⟨areaIndex (1,2,5),true,(99641/200000)⟩, ⟨areaIndex (5,7,9),true,(35403/100000)⟩,
   ⟨areaIndex (5,6,7),true,(87207/200000)⟩, ⟨areaIndex (4,6,7),true,(368653/1000000)⟩, ⟨areaIndex (2,5,7),true,(215303/500000)⟩,
   ⟨areaIndex (2,3,8),true,(3041/8000)⟩, ⟨areaIndex (2,3,4),true,(377617/1000000)⟩, ⟨areaIndex (1,5,9),true,(598357/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[527, 556, 565, 62, 16, 10],⟨areaIndex (3,4,7),true,(25393/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[528, 557, 566, 63, 16, 558],⟨areaIndex (3,5,7),true,(27543/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,8, false⟩,[529, 558, 567, 64, 26, 11],⟨areaIndex (3,7,8),true,(3731/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[530, 559, 568, 65, 17, 557, 553],⟨areaIndex (4,5,7),true,(179483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,5, true⟩,[527, 47, 17, 28, 527],⟨areaIndex (3,5,8),false,(11963/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,7, true⟩,[451, 11, 31, 566, 451],⟨areaIndex (1,6,7),false,(299731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[452, 12, 32, 567, 20, 2],⟨areaIndex (4,5,6),true,(9837/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[453, 545, 9, 20, 23, 557, 6],⟨areaIndex (3,4,8),true,(40471/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[454, 546, 10, 21, 23, 6],⟨areaIndex (3,5,8),true,(24861/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,1,3, false⟩,[10, 36, 567, 570, 24, 33],⟨areaIndex (1,3,6),true,(10067/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,3,7, true⟩,[11, 37, 568, 571, 575, 8, 7],⟨areaIndex (3,6,7),true,(119777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[465, 9, 19, 567, 537, 535, 25],⟨areaIndex (1,4,7),false,(150361/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(150361/250000)⟩, ⟨areaIndex (3,6,7),true,(119777/1000000)⟩, ⟨areaIndex (1,3,6),true,(10067/40000)⟩,
   ⟨areaIndex (3,5,8),true,(24861/125000)⟩, ⟨areaIndex (3,4,8),true,(40471/250000)⟩, ⟨areaIndex (4,5,6),true,(9837/40000)⟩,
   ⟨areaIndex (1,6,7),false,(299731/1000000)⟩, ⟨areaIndex (3,5,8),false,(11963/40000)⟩, ⟨areaIndex (4,5,7),true,(179483/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(3731/40000)⟩, ⟨areaIndex (3,5,7),true,(27543/125000)⟩, ⟨areaIndex (3,4,7),true,(25393/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[466, 10, 20, 568, 567, 559],⟨areaIndex (3,7,9),true,(93753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, true⟩,[467, 11, 21, 569, 49, 530],⟨areaIndex (5,7,9),false,(486569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[531, 19, 1, 12, 70, 18, 582],⟨areaIndex (1,2,7),true,(158811/500000)⟩⟩, .regular ⟨.polynomial 58,[573, 18],⟨areaIndex (1,5,7),true,(754499/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[600, 51, 6],⟨areaIndex (0,1,3),true,(479493/1000000)⟩⟩, .regular ⟨.polynomial 91,[595, 45, 8],⟨areaIndex (0,3,5),true,(523889/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[46, 18, 556],⟨areaIndex (0,5,7),true,(48077/100000)⟩⟩, .regular ⟨.polynomial 0,[548, 19, 557],⟨areaIndex (0,5,8),false,(76699/250000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 585, 576],⟨areaIndex (1,2,3),true,(251811/500000)⟩⟩, .regular ⟨.polynomial 3,[45, 583, 13],⟨areaIndex (1,3,4),true,(570817/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[46, 35, 13],⟨areaIndex (1,3,5),true,(13906/15625)⟩⟩, .regular ⟨.polynomial 98,[588, 44, 10],⟨areaIndex (1,3,9),true,(520397/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(520397/1000000)⟩, ⟨areaIndex (1,3,5),true,(13906/15625)⟩, ⟨areaIndex (1,3,4),true,(570817/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(251811/500000)⟩, ⟨areaIndex (0,5,8),false,(76699/250000)⟩, ⟨areaIndex (0,5,7),true,(48077/100000)⟩,
   ⟨areaIndex (0,3,5),true,(523889/1000000)⟩, ⟨areaIndex (0,1,3),true,(479493/1000000)⟩, ⟨areaIndex (1,5,7),true,(754499/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(158811/500000)⟩, ⟨areaIndex (5,7,9),false,(486569/1000000)⟩, ⟨areaIndex (3,7,9),true,(93753/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 92,[587, 585, 17],⟨areaIndex (1,4,5),true,(17277/40000)⟩⟩, .regular ⟨.polynomial 63,[581, 57, 24],⟨areaIndex (2,3,4),true,(378201/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[582, 57, 23],⟨areaIndex (2,3,8),true,(951/2500)⟩⟩, .regular ⟨.polynomial 65,[569, 57, 30],⟨areaIndex (4,6,7),true,(36943/100000)⟩⟩,
   .regular ⟨.polynomial 83,[55, 566, 31],⟨areaIndex (5,6,7),true,(109203/250000)⟩⟩, .regular ⟨.polynomial 93,[12, 576, 11, 5, 552],⟨areaIndex (0,3,9),true,(38213/62500)⟩⟩,
   .regular ⟨.polynomial 68,[8, 586, 595, 4, 557],⟨areaIndex (3,4,7),true,(127173/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 587, 596, 588, 558],⟨areaIndex (3,5,7),true,(221211/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[597, 5, 56, 588, 559],⟨areaIndex (3,7,8),true,(1458/15625)⟩⟩, .regular ⟨.polynomial 99,[589, 580, 588, 1, 487],⟨areaIndex (3,7,9),true,(93841/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[619, 5, 15, 595, 480],⟨areaIndex (0,5,6),true,(51483/500000)⟩⟩, .regular ⟨.polynomial 13,[12, 573, 48, 3, 481],⟨areaIndex (3,5,8),true,(100003/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(100003/500000)⟩, ⟨areaIndex (0,5,6),true,(51483/500000)⟩, ⟨areaIndex (3,7,9),true,(93841/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(1458/15625)⟩, ⟨areaIndex (3,5,7),true,(221211/1000000)⟩, ⟨areaIndex (3,4,7),true,(127173/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(38213/62500)⟩, ⟨areaIndex (5,6,7),true,(109203/250000)⟩, ⟨areaIndex (4,6,7),true,(36943/100000)⟩,
   ⟨areaIndex (2,3,8),true,(951/2500)⟩, ⟨areaIndex (2,3,4),true,(378201/1000000)⟩, ⟨areaIndex (1,4,5),true,(17277/40000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 95,[11, 574, 49, 32, 482],⟨areaIndex (4,5,8),true,(32429/250000)⟩⟩, .regular ⟨.polynomial 107,[621, 9, 610, 600, 31],⟨areaIndex (0,4,6),true,(143481/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[601, 9, 599, 10, 32],⟨areaIndex (4,5,6),true,(250159/1000000)⟩⟩, .regular ⟨.polynomial 84,[58, 7, 20, 604, 485],⟨areaIndex (0,3,7),true,(6477/40000)⟩⟩,
   .regular ⟨.polynomial 111,[59, 45, 21, 61, 486],⟨areaIndex (0,7,9),true,(183177/500000)⟩⟩, .regular ⟨.polynomial 96,[624, 579, 41, 54, 53],⟨areaIndex (0,5,8),true,(58503/250000)⟩⟩,
   .regular ⟨.polynomial 97,[60, 597, 12, 610, 564],⟨areaIndex (0,2,9),true,(110197/1000000)⟩⟩, .regular ⟨.polynomial 20,[0, 583, 60, 595, 571],⟨areaIndex (2,4,9),true,(67087/500000)⟩⟩,
   .regular ⟨.polynomial 101,[612, 49, 55, 596, 489],⟨areaIndex (2,5,9),true,(22019/125000)⟩⟩, .regular ⟨.polynomial 25,[22, 618, 13, 629, 610, 10, 491],⟨areaIndex (0,3,6),true,(136247/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[25, 4, 603, 629, 50, 624, 569],⟨areaIndex (0,2,8),true,(380181/1000000)⟩⟩, .regular ⟨.polynomial 72,[594, 630, 58, 625, 23, 5, 570],⟨areaIndex (0,8,9),true,(74947/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(74947/200000)⟩, ⟨areaIndex (0,2,8),true,(380181/1000000)⟩, ⟨areaIndex (0,3,6),true,(136247/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(22019/125000)⟩, ⟨areaIndex (2,4,9),true,(67087/500000)⟩, ⟨areaIndex (0,2,9),true,(110197/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(58503/250000)⟩, ⟨areaIndex (0,7,9),true,(183177/500000)⟩, ⟨areaIndex (0,3,7),true,(6477/40000)⟩,
   ⟨areaIndex (4,5,6),true,(250159/1000000)⟩, ⟨areaIndex (0,4,6),true,(143481/1000000)⟩, ⟨areaIndex (4,5,8),true,(32429/250000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 73,[588, 27, 600, 26, 4, 613, 570],⟨areaIndex (2,4,7),true,(79837/500000)⟩⟩, .regular ⟨.polynomial 102,[57, 73, 587, 28, 71, 614, 572],⟨areaIndex (2,7,8),true,(198171/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[46, 74, 588, 28, 13, 615, 573],⟨areaIndex (4,7,8),true,(123063/1000000)⟩⟩, .regular ⟨.polynomial 85,[589, 27, 587, 616, 56, 75, 574],⟨areaIndex (7,8,9),true,(42643/250000)⟩⟩,
   .regular ⟨.polynomial 75,[33, 614, 590, 72, 52, 27, 40],⟨areaIndex (0,5,8),true,(236627/1000000)⟩⟩, .regular ⟨.polynomial 86,[24, 615, 56, 28, 591, 616, 41],⟨areaIndex (5,6,8),true,(24123/125000)⟩⟩,
   .regular ⟨.polynomial 106,[35, 612, 592, 638, 54, 615, 34],⟨areaIndex (1,6,7),true,(221147/1000000)⟩⟩, .regular ⟨.polynomial 77,[602, 608, 10, 47, 610, 18, 509],⟨areaIndex (4,8,9),true,(1159/10000)⟩⟩,
   .regular ⟨.polynomial 35,[39, 594, 634, 40, 639, 24, 585],⟨areaIndex (1,3,8),true,(317657/1000000)⟩⟩, .regular ⟨.polynomial 36,[77, 595, 619, 38, 640, 53, 503],⟨areaIndex (0,4,8),true,(150963/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[37, 596, 614, 71, 623, 80, 53],⟨areaIndex (1,2,7),true,(158941/500000)⟩⟩, .regular ⟨.polynomial 78,[0, 595, 611, 72, 627, 597, 504],⟨areaIndex (2,5,8),true,(72693/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(72693/500000)⟩, ⟨areaIndex (1,2,7),true,(158941/500000)⟩, ⟨areaIndex (0,4,8),true,(150963/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(317657/1000000)⟩, ⟨areaIndex (4,8,9),true,(1159/10000)⟩, ⟨areaIndex (1,6,7),true,(221147/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(24123/125000)⟩, ⟨areaIndex (0,5,8),true,(236627/1000000)⟩, ⟨areaIndex (7,8,9),true,(42643/250000)⟩,
   ⟨areaIndex (4,7,8),true,(123063/1000000)⟩, ⟨areaIndex (2,7,8),true,(198171/1000000)⟩, ⟨areaIndex (2,4,7),true,(79837/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 104,[39, 65, 37, 612, 64, 26, 514],⟨areaIndex (1,7,9),true,(16969/50000)⟩⟩, .regular ⟨.polynomial 40,[645, 23, 624],⟨areaIndex (0,1,4),true,(329481/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[646, 635, 7],⟨areaIndex (0,1,7),true,(407147/1000000)⟩⟩, .regular ⟨.polynomial 105,[0, 591, 2],⟨areaIndex (0,1,9),true,(11553/50000)⟩⟩,
   .regular ⟨.polynomial 79,[6, 16, 8],⟨areaIndex (0,4,9),true,(320799/500000)⟩⟩, .regular ⟨.polynomial 44,[6, 630, 621],⟨areaIndex (1,2,3),true,(251941/500000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 628, 58],⟨areaIndex (1,3,4),true,(572541/1000000)⟩⟩, .regular ⟨.polynomial 87,[10, 80, 31],⟨areaIndex (1,3,5),true,(446413/500000)⟩⟩,
   .regular ⟨.polynomial 47,[631, 629, 29],⟨areaIndex (1,4,5),true,(436159/1000000)⟩⟩, .regular ⟨.polynomial 50,[630, 627, 15],⟨areaIndex (1,5,8),true,(47373/125000)⟩⟩,
   .regular ⟨.polynomial 88,[0, 72, 608],⟨areaIndex (1,5,7),true,(378243/500000)⟩⟩, .regular ⟨.polynomial 88,[517, 1, 609],⟨areaIndex (1,7,8),false,(178391/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(178391/500000)⟩, ⟨areaIndex (1,5,7),true,(378243/500000)⟩, ⟨areaIndex (1,5,8),true,(47373/125000)⟩,
   ⟨areaIndex (1,4,5),true,(436159/1000000)⟩, ⟨areaIndex (1,3,5),true,(446413/500000)⟩, ⟨areaIndex (1,3,4),true,(572541/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(251941/500000)⟩, ⟨areaIndex (0,4,9),true,(320799/500000)⟩, ⟨areaIndex (0,1,9),true,(11553/50000)⟩,
   ⟨areaIndex (0,1,7),true,(407147/1000000)⟩, ⟨areaIndex (0,1,4),true,(329481/1000000)⟩, ⟨areaIndex (1,7,9),true,(16969/50000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 80,[1, 11, 58],⟨areaIndex (1,5,9),true,(609297/1000000)⟩⟩, .regular ⟨.polynomial 51,[629, 24, 42],⟨areaIndex (2,3,4),true,(379847/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[630, 24, 41],⟨areaIndex (2,3,8),true,(384483/1000000)⟩⟩, .regular ⟨.polynomial 52,[15, 25, 613],⟨areaIndex (2,5,7),true,(436557/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[618, 25, 79],⟨areaIndex (4,6,7),true,(46339/125000)⟩⟩, .regular ⟨.polynomial 89,[23, 615, 80],⟨areaIndex (5,6,7),true,(440633/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[616, 614, 26],⟨areaIndex (5,7,9),true,(89143/250000)⟩⟩, .regular ⟨.polynomial 56,[13],⟨areaIndex (1,2,5),true,(251941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[611, 72, 22, 658, 653, 69, 3],⟨areaIndex (6,7,8),true,(6211/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[611, 45, 28, 659, 18, 646, 10],⟨areaIndex (1,7,8),true,(7179/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[611, 620, 82, 29, 667, 528],⟨areaIndex (1,5,8),false,(27631/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[610, 639, 648, 24, 666, 36, 661],⟨areaIndex (0,7,8),true,(19551/125000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(19551/125000)⟩, ⟨areaIndex (1,5,8),false,(27631/62500)⟩, ⟨areaIndex (1,7,8),true,(7179/25000)⟩,
   ⟨areaIndex (6,7,8),true,(6211/40000)⟩, ⟨areaIndex (1,2,5),true,(251941/500000)⟩, ⟨areaIndex (5,7,9),true,(89143/250000)⟩,
   ⟨areaIndex (5,6,7),true,(440633/1000000)⟩, ⟨areaIndex (4,6,7),true,(46339/125000)⟩, ⟨areaIndex (2,5,7),true,(436557/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(384483/1000000)⟩, ⟨areaIndex (2,3,4),true,(379847/1000000)⟩, ⟨areaIndex (1,5,9),true,(609297/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[611, 640, 649, 25, 17, 10],⟨areaIndex (3,4,7),true,(1021/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[612, 641, 650, 26, 17, 642],⟨areaIndex (3,5,7),true,(27699/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,8, false⟩,[613, 642, 651, 27, 29, 11],⟨areaIndex (3,7,8),true,(9409/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[614, 643, 652, 28, 18, 641, 637],⟨areaIndex (4,5,7),true,(180423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,5, true⟩,[611, 52, 18, 31, 611],⟨areaIndex (3,5,8),false,(29353/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,7, true⟩,[535, 11, 34, 650, 535],⟨areaIndex (1,6,7),false,(295133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[536, 12, 35, 651, 21, 2],⟨areaIndex (4,5,6),true,(12607/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,1,3, true⟩,[537, 629, 9, 21, 614, 656],⟨areaIndex (1,3,8),false,(383739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[538, 630, 10, 22, 25, 642, 7],⟨areaIndex (3,4,8),true,(32529/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[539, 631, 11, 23, 25, 7],⟨areaIndex (3,5,8),true,(201519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,1,3, false⟩,[11, 40, 652, 655, 26, 37],⟨areaIndex (1,3,6),true,(254639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,7, true⟩,[12, 41, 653, 656, 660, 9, 8],⟨areaIndex (3,6,7),true,(3007/25000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(3007/25000)⟩, ⟨areaIndex (1,3,6),true,(254639/1000000)⟩, ⟨areaIndex (3,5,8),true,(201519/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(32529/200000)⟩, ⟨areaIndex (1,3,8),false,(383739/1000000)⟩, ⟨areaIndex (4,5,6),true,(12607/50000)⟩,
   ⟨areaIndex (1,6,7),false,(295133/1000000)⟩, ⟨areaIndex (3,5,8),false,(29353/100000)⟩, ⟨areaIndex (4,5,7),true,(180423/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(9409/100000)⟩, ⟨areaIndex (3,5,7),true,(27699/125000)⟩, ⟨areaIndex (3,4,7),true,(1021/8000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[550, 10, 20, 652, 622, 620, 27],⟨areaIndex (1,4,7),false,(300011/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[551, 11, 21, 653, 652, 644],⟨areaIndex (3,7,9),true,(2347/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, true⟩,[552, 12, 22, 654, 53, 615],⟨areaIndex (5,7,9),false,(242281/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[616, 20, 1, 13, 33, 19, 667],⟨areaIndex (1,2,7),true,(161063/500000)⟩⟩,
   .regular ⟨.polynomial 59,[684, 54, 5],⟨areaIndex (0,1,3),true,(241943/500000)⟩⟩, .regular ⟨.polynomial 113,[61, 60, 3],⟨areaIndex (0,3,9),true,(622159/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[49, 18, 640],⟨areaIndex (0,5,7),true,(97207/200000)⟩⟩, .regular ⟨.polynomial 0,[632, 19, 641],⟨areaIndex (0,5,8),false,(306157/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 669, 660],⟨areaIndex (1,2,3),true,(254063/500000)⟩⟩, .regular ⟨.polynomial 3,[48, 667, 12],⟨areaIndex (1,3,4),true,(286651/500000)⟩⟩,
   .regular ⟨.polynomial 82,[49, 36, 12],⟨areaIndex (1,3,5),true,(11227/12500)⟩⟩, .regular ⟨.polynomial 98,[672, 46, 9],⟨areaIndex (1,3,9),true,(26313/50000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(26313/50000)⟩, ⟨areaIndex (1,3,5),true,(11227/12500)⟩, ⟨areaIndex (1,3,4),true,(286651/500000)⟩,
   ⟨areaIndex (1,2,3),true,(254063/500000)⟩, ⟨areaIndex (0,5,8),false,(306157/1000000)⟩, ⟨areaIndex (0,5,7),true,(97207/200000)⟩,
   ⟨areaIndex (0,3,9),true,(622159/1000000)⟩, ⟨areaIndex (0,1,3),true,(241943/500000)⟩, ⟨areaIndex (1,2,7),true,(161063/500000)⟩,
   ⟨areaIndex (5,7,9),false,(242281/500000)⟩, ⟨areaIndex (3,7,9),true,(2347/25000)⟩, ⟨areaIndex (1,4,7),false,(300011/500000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 92,[671, 669, 17],⟨areaIndex (1,4,5),true,(21907/50000)⟩⟩, .regular ⟨.polynomial 114,[39, 27, 647],⟨areaIndex (1,5,7),true,(94893/125000)⟩⟩,
   .regular ⟨.polynomial 63,[666, 61, 25],⟨areaIndex (2,3,4),true,(380299/1000000)⟩⟩, .regular ⟨.polynomial 109,[667, 61, 24],⟨areaIndex (2,3,8),true,(385261/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[654, 61, 31],⟨areaIndex (4,6,7),true,(185669/500000)⟩⟩, .regular ⟨.polynomial 83,[59, 651, 32],⟨areaIndex (5,6,7),true,(441259/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[8, 670, 679, 3, 641],⟨areaIndex (3,4,7),true,(31947/250000)⟩⟩, .regular ⟨.polynomial 12,[8, 671, 680, 672, 642],⟨areaIndex (3,5,7),true,(222307/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[681, 4, 59, 672, 643],⟨areaIndex (3,7,8),true,(18839/200000)⟩⟩, .regular ⟨.polynomial 99,[673, 664, 672, 1, 571],⟨areaIndex (3,7,9),true,(46977/500000)⟩⟩,
   .regular ⟨.polynomial 94,[703, 4, 15, 679, 564],⟨areaIndex (0,5,6),true,(13007/125000)⟩⟩, .regular ⟨.polynomial 13,[12, 657, 49, 3, 565],⟨areaIndex (3,5,8),true,(40489/200000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(40489/200000)⟩, ⟨areaIndex (0,5,6),true,(13007/125000)⟩, ⟨areaIndex (3,7,9),true,(46977/500000)⟩,
   ⟨areaIndex (3,7,8),true,(18839/200000)⟩, ⟨areaIndex (3,5,7),true,(222307/1000000)⟩, ⟨areaIndex (3,4,7),true,(31947/250000)⟩,
   ⟨areaIndex (5,6,7),true,(441259/1000000)⟩, ⟨areaIndex (4,6,7),true,(185669/500000)⟩, ⟨areaIndex (2,3,8),true,(385261/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(380299/1000000)⟩, ⟨areaIndex (1,5,7),true,(94893/125000)⟩, ⟨areaIndex (1,4,5),true,(21907/50000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 95,[11, 658, 50, 32, 566],⟨areaIndex (4,5,8),true,(131671/1000000)⟩⟩, .regular ⟨.polynomial 107,[705, 8, 694, 684, 31],⟨areaIndex (0,4,6),true,(73159/500000)⟩⟩,
   .regular ⟨.polynomial 100,[685, 8, 683, 9, 32],⟨areaIndex (4,5,6),true,(256059/1000000)⟩⟩, .regular ⟨.polynomial 84,[60, 7, 20, 688, 569],⟨areaIndex (0,3,7),true,(20469/125000)⟩⟩,
   .regular ⟨.polynomial 111,[61, 45, 21, 63, 570],⟨areaIndex (0,7,9),true,(93551/250000)⟩⟩, .regular ⟨.polynomial 19,[708, 5, 703, 55, 33],⟨areaIndex (0,5,8),true,(59759/250000)⟩⟩,
   .regular ⟨.polynomial 97,[62, 681, 24, 694, 648],⟨areaIndex (0,2,9),true,(112721/1000000)⟩⟩, .regular ⟨.polynomial 20,[0, 667, 62, 679, 655],⟨areaIndex (2,4,9),true,(136093/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[696, 49, 55, 680, 573],⟨areaIndex (2,5,9),true,(89323/500000)⟩⟩, .regular ⟨.polynomial 25,[22, 702, 13, 713, 694, 10, 575],⟨areaIndex (0,3,6),true,(137409/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[25, 4, 687, 713, 50, 708, 653],⟨areaIndex (0,2,8),true,(384357/1000000)⟩⟩, .regular ⟨.polynomial 72,[678, 714, 58, 709, 23, 5, 654],⟨areaIndex (0,8,9),true,(379819/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(379819/1000000)⟩, ⟨areaIndex (0,2,8),true,(384357/1000000)⟩, ⟨areaIndex (0,3,6),true,(137409/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(89323/500000)⟩, ⟨areaIndex (2,4,9),true,(136093/1000000)⟩, ⟨areaIndex (0,2,9),true,(112721/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(59759/250000)⟩, ⟨areaIndex (0,7,9),true,(93551/250000)⟩, ⟨areaIndex (0,3,7),true,(20469/125000)⟩,
   ⟨areaIndex (4,5,6),true,(256059/1000000)⟩, ⟨areaIndex (0,4,6),true,(73159/500000)⟩, ⟨areaIndex (4,5,8),true,(131671/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 73,[672, 27, 684, 26, 4, 697, 654],⟨areaIndex (2,4,7),true,(3217/20000)⟩⟩, .regular ⟨.polynomial 102,[57, 76, 671, 28, 73, 698, 656],⟨areaIndex (2,7,8),true,(25179/125000)⟩⟩,
   .regular ⟨.polynomial 74,[46, 77, 672, 28, 13, 699, 657],⟨areaIndex (4,7,8),true,(62047/500000)⟩⟩, .regular ⟨.polynomial 85,[673, 27, 671, 700, 56, 78, 658],⟨areaIndex (7,8,9),true,(86277/500000)⟩⟩,
   .regular ⟨.polynomial 75,[33, 698, 674, 74, 52, 27, 39],⟨areaIndex (0,5,8),true,(24061/100000)⟩⟩, .regular ⟨.polynomial 86,[23, 699, 56, 28, 675, 700, 40],⟨areaIndex (5,6,8),true,(196189/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[35, 696, 676, 722, 54, 699, 34],⟨areaIndex (1,6,7),true,(111701/500000)⟩⟩, .regular ⟨.polynomial 77,[686, 692, 10, 46, 694, 18, 593],⟨areaIndex (4,8,9),true,(14587/125000)⟩⟩,
   .regular ⟨.polynomial 35,[39, 678, 718, 30, 723, 24, 669],⟨areaIndex (1,3,8),true,(7993/25000)⟩⟩, .regular ⟨.polynomial 36,[79, 679, 703, 38, 724, 53, 587],⟨areaIndex (0,4,8),true,(152251/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[37, 680, 698, 72, 707, 82, 53],⟨areaIndex (1,2,7),true,(40891/125000)⟩⟩, .regular ⟨.polynomial 78,[0, 679, 695, 73, 711, 681, 588],⟨areaIndex (2,5,8),true,(73901/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(73901/500000)⟩, ⟨areaIndex (1,2,7),true,(40891/125000)⟩, ⟨areaIndex (0,4,8),true,(152251/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(7993/25000)⟩, ⟨areaIndex (4,8,9),true,(14587/125000)⟩, ⟨areaIndex (1,6,7),true,(111701/500000)⟩,
   ⟨areaIndex (5,6,8),true,(196189/1000000)⟩, ⟨areaIndex (0,5,8),true,(24061/100000)⟩, ⟨areaIndex (7,8,9),true,(86277/500000)⟩,
   ⟨areaIndex (4,7,8),true,(62047/500000)⟩, ⟨areaIndex (2,7,8),true,(25179/125000)⟩, ⟨areaIndex (2,4,7),true,(3217/20000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 115,[729, 63, 705, 60, 728, 682, 72],⟨areaIndex (0,5,6),true,(52743/500000)⟩⟩, .regular ⟨.polynomial 104,[40, 66, 38, 697, 65, 27, 599],⟨areaIndex (1,7,9),true,(6881/20000)⟩⟩,
   .regular ⟨.polynomial 40,[730, 24, 709],⟨areaIndex (0,1,4),true,(166159/500000)⟩⟩, .regular ⟨.polynomial 41,[731, 720, 8],⟨areaIndex (0,1,7),true,(204701/500000)⟩⟩,
   .regular ⟨.polynomial 105,[0, 676, 2],⟨areaIndex (0,1,9),true,(47597/200000)⟩⟩, .regular ⟨.polynomial 79,[7, 17, 9],⟨areaIndex (0,4,9),true,(324383/500000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 715, 706],⟨areaIndex (1,2,3),true,(64141/125000)⟩⟩, .regular ⟨.polynomial 45,[10, 713, 58],⟨areaIndex (1,3,4),true,(115073/200000)⟩⟩,
   .regular ⟨.polynomial 87,[11, 82, 32],⟨areaIndex (1,3,5),true,(901149/1000000)⟩⟩, .regular ⟨.polynomial 47,[716, 714, 30],⟨areaIndex (1,4,5),true,(442059/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[715, 712, 16],⟨areaIndex (1,5,8),true,(382189/1000000)⟩⟩, .regular ⟨.polynomial 88,[0, 73, 693],⟨areaIndex (1,5,7),true,(762349/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(762349/1000000)⟩, ⟨areaIndex (1,5,8),true,(382189/1000000)⟩, ⟨areaIndex (1,4,5),true,(442059/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(901149/1000000)⟩, ⟨areaIndex (1,3,4),true,(115073/200000)⟩, ⟨areaIndex (1,2,3),true,(64141/125000)⟩,
   ⟨areaIndex (0,4,9),true,(324383/500000)⟩, ⟨areaIndex (0,1,9),true,(47597/200000)⟩, ⟨areaIndex (0,1,7),true,(204701/500000)⟩,
   ⟨areaIndex (0,1,4),true,(166159/500000)⟩, ⟨areaIndex (1,7,9),true,(6881/20000)⟩, ⟨areaIndex (0,5,6),true,(52743/500000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 88,[602, 1, 694],⟨areaIndex (1,7,8),false,(353577/1000000)⟩⟩, .regular ⟨.polynomial 80,[1, 11, 58],⟨areaIndex (1,5,9),true,(621837/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[714, 25, 43],⟨areaIndex (2,3,4),true,(190819/500000)⟩⟩, .regular ⟨.polynomial 116,[613, 715, 43],⟨areaIndex (2,5,7),false,(591693/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[716, 26, 43],⟨areaIndex (2,3,8),true,(388627/1000000)⟩⟩, .regular ⟨.polynomial 52,[17, 27, 699],⟨areaIndex (2,5,7),true,(221117/500000)⟩⟩,
   .regular ⟨.polynomial 54,[704, 27, 81],⟨areaIndex (4,6,7),true,(372369/1000000)⟩⟩, .regular ⟨.polynomial 89,[25, 701, 82],⟨areaIndex (5,6,7),true,(27779/62500)⟩⟩,
   .regular ⟨.polynomial 55,[702, 700, 28],⟨areaIndex (5,7,9),true,(179277/500000)⟩⟩, .regular ⟨.polynomial 56,[14],⟨areaIndex (1,2,5),true,(64141/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[697, 73, 24, 744, 739, 70, 3],⟨areaIndex (6,7,8),true,(38957/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[697, 47, 30, 745, 19, 732, 11],⟨areaIndex (1,7,8),true,(289917/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(289917/1000000)⟩, ⟨areaIndex (6,7,8),true,(38957/250000)⟩, ⟨areaIndex (1,2,5),true,(64141/125000)⟩,
   ⟨areaIndex (5,7,9),true,(179277/500000)⟩, ⟨areaIndex (5,6,7),true,(27779/62500)⟩, ⟨areaIndex (4,6,7),true,(372369/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(221117/500000)⟩, ⟨areaIndex (2,3,8),true,(388627/1000000)⟩, ⟨areaIndex (2,5,7),false,(591693/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(190819/500000)⟩, ⟨areaIndex (1,5,9),true,(621837/1000000)⟩, ⟨areaIndex (1,7,8),false,(353577/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[697, 706, 84, 31, 702, 701],⟨areaIndex (0,1,8),false,(182123/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[698, 707, 85, 32, 754, 615],⟨areaIndex (1,5,8),false,(441143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[697, 726, 735, 27, 753, 39, 748],⟨areaIndex (0,7,8),true,(19621/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[698, 727, 736, 28, 19, 12],⟨areaIndex (3,4,7),true,(128243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[699, 728, 737, 29, 19, 729],⟨areaIndex (3,5,7),true,(55677/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,8, false⟩,[700, 729, 738, 30, 32, 12],⟨areaIndex (3,7,8),true,(47461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[701, 730, 739, 31, 20, 728, 724],⟨areaIndex (4,5,7),true,(181213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[702, 731, 740, 32, 17, 46, 692],⟨areaIndex (5,7,9),false,(121003/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,5, true⟩,[699, 56, 21, 35, 699],⟨areaIndex (3,5,8),false,(144131/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,7, true⟩,[623, 13, 38, 738, 623],⟨areaIndex (1,6,7),false,(145651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[624, 14, 39, 739, 24, 3],⟨areaIndex (4,5,6),true,(257409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,1,3, true⟩,[625, 717, 11, 24, 702, 744],⟨areaIndex (1,3,8),false,(7591/20000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(7591/20000)⟩, ⟨areaIndex (4,5,6),true,(257409/1000000)⟩, ⟨areaIndex (1,6,7),false,(145651/500000)⟩,
   ⟨areaIndex (3,5,8),false,(144131/500000)⟩, ⟨areaIndex (5,7,9),false,(121003/250000)⟩, ⟨areaIndex (4,5,7),true,(181213/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(47461/500000)⟩, ⟨areaIndex (3,5,7),true,(55677/250000)⟩, ⟨areaIndex (3,4,7),true,(128243/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(19621/125000)⟩, ⟨areaIndex (1,5,8),false,(441143/1000000)⟩, ⟨areaIndex (0,1,8),false,(182123/500000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,5, false⟩,[626, 718, 12, 25, 14, 20],⟨areaIndex (2,5,8),false,(260731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[627, 719, 13, 26, 29, 731, 9],⟨areaIndex (3,4,8),true,(163381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[628, 720, 14, 27, 29, 9],⟨areaIndex (3,5,8),true,(8153/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,5,9, true⟩,[629, 721, 15, 28, 25, 7],⟨areaIndex (5,8,9),false,(47651/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,1,3, false⟩,[14, 46, 742, 745, 31, 43],⟨areaIndex (1,3,6),true,(128689/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[639, 12, 23, 741, 711, 709, 31],⟨areaIndex (1,4,7),false,(299373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[640, 13, 24, 742, 741, 733],⟨areaIndex (3,7,9),true,(18799/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, true⟩,[641, 14, 25, 743, 58, 704],⟨areaIndex (5,7,9),false,(482739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[705, 23, 1, 15, 37, 22, 756],⟨areaIndex (1,2,7),true,(328373/1000000)⟩⟩, .regular ⟨.polynomial 117,[15, 727],⟨areaIndex (3,5,9),true,(173693/250000)⟩⟩,
   .regular ⟨.polynomial 59,[774, 60, 5],⟨areaIndex (0,1,3),true,(487787/1000000)⟩⟩, .regular ⟨.polynomial 113,[67, 66, 4],⟨areaIndex (0,3,9),true,(631951/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(631951/1000000)⟩, ⟨areaIndex (0,1,3),true,(487787/1000000)⟩, ⟨areaIndex (3,5,9),true,(173693/250000)⟩,
   ⟨areaIndex (1,2,7),true,(328373/1000000)⟩, ⟨areaIndex (5,7,9),false,(482739/1000000)⟩, ⟨areaIndex (3,7,9),true,(18799/200000)⟩,
   ⟨areaIndex (1,4,7),false,(299373/500000)⟩, ⟨areaIndex (1,3,6),true,(128689/500000)⟩, ⟨areaIndex (5,8,9),false,(47651/250000)⟩,
   ⟨areaIndex (3,5,8),true,(8153/40000)⟩, ⟨areaIndex (3,4,8),true,(163381/1000000)⟩, ⟨areaIndex (2,5,8),false,(260731/1000000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 0,[55, 21, 730],⟨areaIndex (0,5,7),true,(245289/500000)⟩⟩, .regular ⟨.polynomial 0,[722, 22, 731],⟨areaIndex (0,5,8),false,(305597/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 759, 750],⟨areaIndex (1,2,3),true,(514373/1000000)⟩⟩, .regular ⟨.polynomial 3,[54, 757, 13],⟨areaIndex (1,3,4),true,(576101/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[55, 41, 13],⟨areaIndex (1,3,5),true,(452867/500000)⟩⟩, .regular ⟨.polynomial 98,[762, 51, 10],⟨areaIndex (1,3,9),true,(106209/200000)⟩⟩,
   .regular ⟨.polynomial 92,[761, 759, 19],⟨areaIndex (1,4,5),true,(443409/1000000)⟩⟩, .regular ⟨.polynomial 114,[44, 31, 737],⟨areaIndex (1,5,7),true,(382553/500000)⟩⟩,
   .regular ⟨.polynomial 63,[756, 67, 28],⟨areaIndex (2,3,4),true,(382093/1000000)⟩⟩, .regular ⟨.polynomial 109,[757, 67, 27],⟨areaIndex (2,3,8),true,(194677/500000)⟩⟩,
   .regular ⟨.polynomial 65,[744, 67, 35],⟨areaIndex (4,6,7),true,(186461/500000)⟩⟩, .regular ⟨.polynomial 83,[65, 741, 36],⟨areaIndex (5,6,7),true,(445017/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(445017/1000000)⟩, ⟨areaIndex (4,6,7),true,(186461/500000)⟩, ⟨areaIndex (2,3,8),true,(194677/500000)⟩,
   ⟨areaIndex (2,3,4),true,(382093/1000000)⟩, ⟨areaIndex (1,5,7),true,(382553/500000)⟩, ⟨areaIndex (1,4,5),true,(443409/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(106209/200000)⟩, ⟨areaIndex (1,3,5),true,(452867/500000)⟩, ⟨areaIndex (1,3,4),true,(576101/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(514373/1000000)⟩, ⟨areaIndex (0,5,8),false,(305597/1000000)⟩, ⟨areaIndex (0,5,7),true,(245289/500000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 68,[8, 760, 769, 3, 731],⟨areaIndex (3,4,7),true,(128403/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 761, 770, 762, 732],⟨areaIndex (3,5,7),true,(111661/500000)⟩⟩,
   .regular ⟨.polynomial 110,[771, 4, 65, 762, 733],⟨areaIndex (3,7,8),true,(4751/50000)⟩⟩, .regular ⟨.polynomial 99,[763, 17, 762, 1, 661],⟨areaIndex (3,7,9),true,(94137/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 746, 53, 2, 654],⟨areaIndex (3,5,8),true,(102311/500000)⟩⟩, .regular ⟨.polynomial 95,[10, 747, 54, 34, 655],⟨areaIndex (4,5,8),true,(33331/250000)⟩⟩,
   .regular ⟨.polynomial 100,[773, 6, 771, 7, 32],⟨areaIndex (4,5,6),true,(65283/250000)⟩⟩, .regular ⟨.polynomial 111,[63, 46, 18, 65, 657],⟨areaIndex (0,7,9),true,(190389/500000)⟩⟩,
   .regular ⟨.polynomial 19,[795, 3, 790, 57, 32],⟨areaIndex (0,5,8),true,(12203/50000)⟩⟩, .regular ⟨.polynomial 97,[64, 768, 21, 781, 735],⟨areaIndex (0,2,9),true,(11493/100000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 754, 64, 766, 742],⟨areaIndex (2,4,9),true,(27557/200000)⟩⟩, .regular ⟨.polynomial 25,[18, 788, 9, 799, 780, 70, 661],⟨areaIndex (0,3,6),true,(69267/500000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(69267/500000)⟩, ⟨areaIndex (2,4,9),true,(27557/200000)⟩, ⟨areaIndex (0,2,9),true,(11493/100000)⟩,
   ⟨areaIndex (0,5,8),true,(12203/50000)⟩, ⟨areaIndex (0,7,9),true,(190389/500000)⟩, ⟨areaIndex (4,5,6),true,(65283/250000)⟩,
   ⟨areaIndex (4,5,8),true,(33331/250000)⟩, ⟨areaIndex (3,5,8),true,(102311/500000)⟩, ⟨areaIndex (3,7,9),true,(94137/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(4751/50000)⟩, ⟨areaIndex (3,5,7),true,(111661/500000)⟩, ⟨areaIndex (3,4,7),true,(128403/1000000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 28,[21, 3, 773, 799, 50, 794, 739],⟨areaIndex (0,2,8),true,(389343/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 800, 17, 795, 782, 4, 740],⟨areaIndex (0,7,8),true,(157709/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[28, 801, 60, 796, 20, 5, 741],⟨areaIndex (0,8,9),true,(48133/125000)⟩⟩, .regular ⟨.polynomial 73,[759, 24, 771, 23, 4, 784, 741],⟨areaIndex (2,4,7),true,(162269/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[45, 79, 758, 24, 10, 785, 743],⟨areaIndex (4,7,8),true,(15643/125000)⟩⟩, .regular ⟨.polynomial 85,[759, 23, 757, 786, 56, 80, 744],⟨areaIndex (7,8,9),true,(174387/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[29, 784, 760, 75, 4, 23, 36],⟨areaIndex (0,5,8),true,(244609/1000000)⟩⟩, .regular ⟨.polynomial 86,[19, 785, 56, 24, 761, 786, 37],⟨areaIndex (5,6,8),true,(198967/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[31, 782, 762, 808, 6, 785, 30],⟨areaIndex (1,6,7),true,(22559/100000)⟩⟩, .regular ⟨.polynomial 35,[34, 763, 803, 25, 808, 19, 754],⟨areaIndex (1,3,8),true,(321881/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[79, 764, 788, 33, 809, 51, 672],⟨areaIndex (0,4,8),true,(30669/200000)⟩⟩, .regular ⟨.polynomial 38,[11, 765, 799, 21, 805, 23, 756],⟨areaIndex (3,6,8),true,(33767/250000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(33767/250000)⟩, ⟨areaIndex (0,4,8),true,(30669/200000)⟩, ⟨areaIndex (1,3,8),true,(321881/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(22559/100000)⟩, ⟨areaIndex (5,6,8),true,(198967/1000000)⟩, ⟨areaIndex (0,5,8),true,(244609/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(174387/1000000)⟩, ⟨areaIndex (4,7,8),true,(15643/125000)⟩, ⟨areaIndex (2,4,7),true,(162269/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(48133/125000)⟩, ⟨areaIndex (0,7,8),true,(157709/1000000)⟩, ⟨areaIndex (0,2,8),true,(389343/1000000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 112,[33, 766, 784, 73, 793, 84, 51],⟨areaIndex (1,2,7),true,(42117/125000)⟩⟩, .regular ⟨.polynomial 115,[814, 62, 790, 11, 813, 767, 72],⟨areaIndex (0,5,6),true,(106929/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[35, 65, 33, 782, 64, 22, 684],⟨areaIndex (1,7,9),true,(87367/250000)⟩⟩, .regular ⟨.polynomial 118,[62, 809, 51],⟨areaIndex (0,1,3),false,(162699/250000)⟩⟩,
   .regular ⟨.polynomial 41,[816, 805, 7],⟨areaIndex (0,1,7),true,(41159/100000)⟩⟩, .regular ⟨.polynomial 119,[16, 10, 52],⟨areaIndex (0,2,5),true,(373221/1000000)⟩⟩,
   .regular ⟨.polynomial 120,[812, 7, 52],⟨areaIndex (0,3,4),true,(204863/500000)⟩⟩, .regular ⟨.polynomial 120,[766, 813, 8],⟨areaIndex (3,4,8),false,(233291/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[814, 13, 27],⟨areaIndex (0,3,5),true,(542231/1000000)⟩⟩, .regular ⟨.polynomial 43,[10, 19, 16],⟨areaIndex (0,4,7),true,(218099/500000)⟩⟩,
   .regular ⟨.polynomial 121,[15, 20, 776],⟨areaIndex (0,5,7),true,(247659/500000)⟩⟩, .regular ⟨.polynomial 122,[16, 20, 55],⟨areaIndex (0,5,9),true,(439069/1000000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(439069/1000000)⟩, ⟨areaIndex (0,5,7),true,(247659/500000)⟩, ⟨areaIndex (0,4,7),true,(218099/500000)⟩,
   ⟨areaIndex (0,3,5),true,(542231/1000000)⟩, ⟨areaIndex (3,4,8),false,(233291/1000000)⟩, ⟨areaIndex (0,3,4),true,(204863/500000)⟩,
   ⟨areaIndex (0,2,5),true,(373221/1000000)⟩, ⟨areaIndex (0,1,7),true,(41159/100000)⟩, ⟨areaIndex (0,1,3),false,(162699/250000)⟩,
   ⟨areaIndex (1,7,9),true,(87367/250000)⟩, ⟨areaIndex (0,5,6),true,(106929/1000000)⟩, ⟨areaIndex (1,2,7),true,(42117/125000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.polynomial 44,[11, 805, 796],⟨areaIndex (1,2,3),true,(65367/125000)⟩⟩, .regular ⟨.polynomial 45,[15, 803, 59],⟨areaIndex (1,3,4),true,(289131/500000)⟩⟩,
   .regular ⟨.polynomial 87,[16, 87, 33],⟨areaIndex (1,3,5),true,(227173/250000)⟩⟩, .regular ⟨.polynomial 46,[808, 12, 35],⟨areaIndex (1,3,9),true,(107321/200000)⟩⟩,
   .regular ⟨.polynomial 47,[807, 805, 33],⟨areaIndex (1,4,5),true,(111783/250000)⟩⟩, .regular ⟨.polynomial 48,[807, 77, 24],⟨areaIndex (1,4,7),true,(508061/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[807, 804, 22],⟨areaIndex (1,5,8),true,(384967/1000000)⟩⟩, .regular ⟨.polynomial 88,[0, 79, 785],⟨areaIndex (1,5,7),true,(191971/250000)⟩⟩,
   .regular ⟨.polynomial 80,[0, 17, 60],⟨areaIndex (1,5,9),true,(634613/1000000)⟩⟩, .regular ⟨.polynomial 51,[805, 29, 44],⟨areaIndex (2,3,4),true,(47959/125000)⟩⟩,
   .regular ⟨.polynomial 123,[68, 22, 792],⟨areaIndex (3,4,6),true,(391449/1000000)⟩⟩, .regular ⟨.polynomial 53,[44, 43, 29],⟨areaIndex (3,8,9),true,(45443/125000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(45443/125000)⟩, ⟨areaIndex (3,4,6),true,(391449/1000000)⟩, ⟨areaIndex (2,3,4),true,(47959/125000)⟩,
   ⟨areaIndex (1,5,9),true,(634613/1000000)⟩, ⟨areaIndex (1,5,7),true,(191971/250000)⟩, ⟨areaIndex (1,5,8),true,(384967/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(508061/1000000)⟩, ⟨areaIndex (1,4,5),true,(111783/250000)⟩, ⟨areaIndex (1,3,9),true,(107321/200000)⟩,
   ⟨areaIndex (1,3,5),true,(227173/250000)⟩, ⟨areaIndex (1,3,4),true,(289131/500000)⟩, ⟨areaIndex (1,2,3),true,(65367/125000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 54,[794, 31, 85],⟨areaIndex (4,6,7),true,(93493/250000)⟩⟩, .regular ⟨.polynomial 89,[29, 791, 86],⟨areaIndex (5,6,7),true,(89559/200000)⟩⟩,
   .regular ⟨.polynomial 55,[792, 790, 32],⟨areaIndex (5,7,9),true,(360387/1000000)⟩⟩, .regular ⟨.polynomial 56,[14],⟨areaIndex (1,2,5),true,(65367/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[786, 47, 33, 834, 23, 821, 8],⟨areaIndex (1,7,8),true,(292491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[786, 795, 39, 34, 842, 703],⟨areaIndex (1,5,8),false,(219601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,1, true⟩,[785, 814, 823, 29, 793, 26],⟨areaIndex (0,1,7),false,(269241/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[786, 815, 824, 30, 17, 9],⟨areaIndex (3,4,7),true,(16113/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,2, false⟩,[783, 51, 13, 34, 19, 4],⟨areaIndex (1,2,8),true,(74661/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,9, false⟩,[784, 52, 14, 35, 17, 12],⟨areaIndex (1,8,9),true,(414923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,1, true⟩,[708, 8, 37, 823, 796, 3],⟨areaIndex (0,1,6),false,(41001/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,2, true⟩,[709, 9, 38, 824, 788, 777],⟨areaIndex (1,2,6),false,(326601/1000000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (1,2,6),false,(326601/1000000)⟩, ⟨areaIndex (0,1,6),false,(41001/250000)⟩, ⟨areaIndex (1,8,9),true,(414923/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(74661/200000)⟩, ⟨areaIndex (3,4,7),true,(16113/125000)⟩, ⟨areaIndex (0,1,7),false,(269241/500000)⟩,
   ⟨areaIndex (1,5,8),false,(219601/500000)⟩, ⟨areaIndex (1,7,8),true,(292491/1000000)⟩, ⟨areaIndex (1,2,5),true,(65367/125000)⟩,
   ⟨areaIndex (5,7,9),true,(360387/1000000)⟩, ⟨areaIndex (5,6,7),true,(89559/200000)⟩, ⟨areaIndex (4,6,7),true,(93493/250000)⟩] ++ state63

theorem steps64_checked : replay facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[710, 802, 7, 17, 22, 814, 4],⟨areaIndex (3,4,8),true,(164131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,1,2, false⟩,[7, 41, 823, 826, 9, 4],⟨areaIndex (1,2,6),true,(11861/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,1,3, false⟩,[8, 42, 824, 827, 23, 40],⟨areaIndex (1,3,6),true,(26057/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,1,9, false⟩,[9, 43, 825, 828, 18, 5],⟨areaIndex (1,6,9),true,(55559/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,3,9, true⟩,[10, 44, 826, 829, 24, 78, 16],⟨areaIndex (3,6,9),true,(6401/12500)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(6401/12500)⟩, ⟨areaIndex (1,6,9),true,(55559/250000)⟩, ⟨areaIndex (1,3,6),true,(26057/100000)⟩,
   ⟨areaIndex (1,2,6),true,(11861/62500)⟩, ⟨areaIndex (3,4,8),true,(164131/1000000)⟩] ++ state64

theorem steps65_checked : replay facts clauses state64 steps65 = some state65 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,6),false,(41001/250000)⟩, ⟨areaIndex (0,1,7),true,(41159/100000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(373221/1000000)⟩, ⟨areaIndex (0,3,4),true,(204863/500000)⟩,
   ⟨areaIndex (0,3,5),true,(542231/1000000)⟩, ⟨areaIndex (0,3,5),false,(160351/250000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(218099/500000)⟩, ⟨areaIndex (0,4,8),true,(30669/200000)⟩, ⟨areaIndex (0,5,6),true,(106929/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(247659/500000)⟩, ⟨areaIndex (0,5,9),true,(439069/1000000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(157709/1000000)⟩, ⟨areaIndex (0,7,9),true,(190389/500000)⟩, ⟨areaIndex (0,8,9),true,(48133/125000)⟩,
   ⟨areaIndex (1,2,3),true,(65367/125000)⟩, ⟨areaIndex (1,2,6),true,(11861/62500)⟩, ⟨areaIndex (1,2,6),false,(326601/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(74661/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(289131/500000)⟩,
   ⟨areaIndex (1,3,5),true,(227173/250000)⟩, ⟨areaIndex (1,3,6),true,(26057/100000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(321881/1000000)⟩, ⟨areaIndex (1,3,9),true,(107321/200000)⟩, ⟨areaIndex (1,4,5),true,(111783/250000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(508061/1000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(191971/250000)⟩, ⟨areaIndex (1,5,8),true,(384967/1000000)⟩, ⟨areaIndex (1,6,7),true,(22559/100000)⟩,
   ⟨areaIndex (1,6,9),true,(55559/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,6),true,(391449/1000000)⟩, ⟨areaIndex (3,4,8),true,(164131/1000000)⟩, ⟨areaIndex (3,4,8),false,(233291/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(173693/250000)⟩, ⟨areaIndex (3,6,9),true,(6401/12500)⟩, ⟨areaIndex (3,8,9),true,(45443/125000)⟩,
   ⟨areaIndex (4,6,7),true,(93493/250000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(89559/200000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(360387/1000000)⟩, ⟨areaIndex (7,8,9),true,(174387/1000000)⟩]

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
  have hb65 := replay_sound hs hx hr hb64 steps64_checked
  have hb66 := replay_sound hs hx hr hb65 steps65_checked
  have hsub : exported.all (state65.contains) = true := by decide +kernel
  intro e he
  exact hb66 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhhStage0
