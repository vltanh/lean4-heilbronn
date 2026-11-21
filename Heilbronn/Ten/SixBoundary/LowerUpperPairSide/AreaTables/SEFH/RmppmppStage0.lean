module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(201211/500000)), ((308579/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((308579/500000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((486319/1000000),(788577/1000000)), ((70509/250000),(117717/200000)), ((21133/200000),(54999/100000)), ((438461/1000000),(223627/250000)), ((770287/1000000),(1)), ((119863/1000000),(265693/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(23571760559/62500000000)⟩, ⟨areaIndex (4,5,9),false,(411279987123/500000000000)⟩, ⟨areaIndex (3,5,9),false,(808500309/1000000000)⟩,
   ⟨areaIndex (2,4,9),false,(191421/500000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(150674551677/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(471302153/500000000)⟩, ⟨areaIndex (1,4,9),false,(832999510431/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,9),true,(271184137951/1000000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(8133944681/62500000000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(308579/500000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(167000489569/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (23571760559/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (411279987123/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (808500309/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (191421/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (150674551677/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (471302153/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (832999510431/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (271184137951/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (8133944681/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (59732467597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (308579/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (167000489569/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 2 4 5 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 0 2 4 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 0 1 3 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 3 5 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 7 2 3 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 9 2 3 4 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 2 3 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 0 2 4 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 8 9 2 3 5 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,3,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (3,7,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (4,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (4,7,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,4,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,2,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (3,5,7) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (4,5,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 5 9 0 3 4 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 5 9 1 3 4 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 7 9 1 2 3 5

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,3,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,4,5,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,4,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,3,5,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (3,5,7,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (4,8,9) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,3,7⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def terms50 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation51 : Relation := .fan (0,3,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 5 1 3 4 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (3,5,8,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def terms56 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (2,4,5) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 8 9 1 2 3 5

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,3,7,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,3,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (2,4,5,7)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,4,7,8)

def clause63 : Clause := [(relation63.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 24, 19],⟨areaIndex (3,5,7),false,(622501/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 28, 19],⟨areaIndex (3,8,9),false,(622501/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[38, 23, 37, 25, 6],⟨areaIndex (4,7,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 3,[59, 40, 53, 50, 11],⟨areaIndex (0,2,5),true,(114399/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[31, 23, 30, 24, 3],⟨areaIndex (5,8,9),true,(4703/40000)⟩⟩, .regular ⟨.polynomial 5,[28, 22, 2, 25, 5],⟨areaIndex (4,7,8),true,(23527/250000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 32, 47, 44, 15],⟨areaIndex (2,5,9),true,(127513/1000000)⟩⟩, .regular ⟨.polynomial 7,[45, 28, 0, 36, 9],⟨areaIndex (2,4,9),true,(2953/31250)⟩⟩,
   .regular ⟨.polynomial 8,[37, 27, 34, 5, 9],⟨areaIndex (3,7,9),true,(24279/250000)⟩⟩, .regular ⟨.polynomial 9,[35, 26, 0, 4, 7],⟨areaIndex (5,7,9),true,(15253/125000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 62, 0, 63, 7, 6, 11],⟨areaIndex (0,2,7),true,(34343/250000)⟩⟩, .regular ⟨.polynomial 11,[64, 53, 47, 69, 0, 55, 23],⟨areaIndex (0,4,7),true,(17239/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(17239/125000)⟩, ⟨areaIndex (0,2,7),true,(34343/250000)⟩, ⟨areaIndex (5,7,9),true,(15253/125000)⟩,
   ⟨areaIndex (3,7,9),true,(24279/250000)⟩, ⟨areaIndex (2,4,9),true,(2953/31250)⟩, ⟨areaIndex (2,5,9),true,(127513/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(23527/250000)⟩, ⟨areaIndex (5,8,9),true,(4703/40000)⟩, ⟨areaIndex (0,2,5),true,(114399/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(25661/250000)⟩, ⟨areaIndex (3,8,9),false,(622501/1000000)⟩, ⟨areaIndex (3,5,7),false,(622501/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[70, 48, 54, 65, 67, 52, 23],⟨areaIndex (0,3,7),true,(13587/125000)⟩⟩, .regular ⟨.polynomial 13,[41, 5, 3, 53, 39, 49, 17],⟨areaIndex (3,7,9),true,(119509/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[40, 50, 7, 45, 52, 37, 20],⟨areaIndex (4,7,9),true,(108579/1000000)⟩⟩, .regular ⟨.polynomial 15,[55, 5, 46, 8, 51, 41, 16],⟨areaIndex (2,3,7),true,(110449/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 33, 9, 41, 54, 36, 18],⟨areaIndex (2,7,8),true,(52597/500000)⟩⟩, .regular ⟨.polynomial 17,[70, 7, 67, 51, 13, 2, 21],⟨areaIndex (0,7,9),true,(64473/500000)⟩⟩,
   .regular ⟨.polynomial 18,[57, 35, 46, 51, 2, 13, 16],⟨areaIndex (2,5,7),true,(10389/62500)⟩⟩, .regular ⟨.polynomial 19,[6, 1, 5],⟨areaIndex (0,3,9),true,(357151/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[66, 62, 4],⟨areaIndex (1,2,3),true,(296449/1000000)⟩⟩, .regular ⟨.polynomial 21,[23, 7, 11],⟨areaIndex (3,5,7),false,(70871/125000)⟩⟩,
   .regular ⟨.polynomial 22,[47, 8, 39],⟨areaIndex (3,8,9),true,(305509/1000000)⟩⟩, .regular ⟨.polynomial 23,[45, 17, 43],⟨areaIndex (4,5,7),true,(70027/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(70027/250000)⟩, ⟨areaIndex (3,8,9),true,(305509/1000000)⟩, ⟨areaIndex (3,5,7),false,(70871/125000)⟩,
   ⟨areaIndex (1,2,3),true,(296449/1000000)⟩, ⟨areaIndex (0,3,9),true,(357151/1000000)⟩, ⟨areaIndex (2,5,7),true,(10389/62500)⟩,
   ⟨areaIndex (0,7,9),true,(64473/500000)⟩, ⟨areaIndex (2,7,8),true,(52597/500000)⟩, ⟨areaIndex (2,3,7),true,(110449/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(108579/1000000)⟩, ⟨areaIndex (3,7,9),true,(119509/1000000)⟩, ⟨areaIndex (0,3,7),true,(13587/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[18, 9, 41],⟨areaIndex (4,8,9),true,(295687/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (1,2,5),true,(296449/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[76],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 27,[59],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 27,[67],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[45, 65, 17, 18, 9, 67, 58],⟨areaIndex (3,7,9),true,(60433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[45, 0, 12, 17, 79, 60, 5],⟨areaIndex (4,7,8),true,(120989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[45, 53, 79, 80, 18, 62, 59],⟨areaIndex (3,7,8),true,(4687/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[4, 60, 13, 16, 91, 90, 88],⟨areaIndex (0,1,7),true,(107341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[37, 9, 14, 69, 71, 62, 59],⟨areaIndex (3,7,9),true,(156401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[12, 54, 2, 61, 92, 90, 1],⟨areaIndex (0,1,8),true,(27047/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[13, 55, 3, 62, 74, 16],⟨areaIndex (2,5,8),true,(70551/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(70551/500000)⟩, ⟨areaIndex (0,1,8),true,(27047/250000)⟩, ⟨areaIndex (3,7,9),true,(156401/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(107341/1000000)⟩, ⟨areaIndex (3,7,8),true,(4687/40000)⟩, ⟨areaIndex (4,7,8),true,(120989/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(60433/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(296449/1000000)⟩, ⟨areaIndex (4,8,9),true,(295687/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[14, 56, 4, 63, 62, 26],⟨areaIndex (5,8,9),true,(33463/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[39, 27, 3, 65, 16, 11, 82],⟨areaIndex (1,2,7),true,(81531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[40, 28, 4, 66, 9, 39],⟨areaIndex (4,5,7),false,(585477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[41, 2, 16, 66, 41],⟨areaIndex (3,8,9),false,(581649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[42, 3, 17, 67, 72, 61],⟨areaIndex (4,5,8),true,(3809/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[43, 4, 18, 68, 70, 42],⟨areaIndex (4,8,9),false,(576367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[2, 59, 8, 10, 100, 7, 96],⟨areaIndex (0,1,7),true,(21919/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[3, 60, 9, 11, 82, 7, 36],⟨areaIndex (2,5,7),true,(110871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[4, 61, 10, 12, 70, 7],⟨areaIndex (5,7,9),true,(29391/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[6, 65, 14, 4, 82, 1],⟨areaIndex (2,5,8),true,(146303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[7, 66, 15, 5, 67, 1],⟨areaIndex (5,8,9),true,(134139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[5, 64, 32, 16, 84, 1, 40],⟨areaIndex (2,5,7),true,(111229/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(111229/500000)⟩, ⟨areaIndex (5,8,9),true,(134139/1000000)⟩, ⟨areaIndex (2,5,8),true,(146303/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(29391/200000)⟩, ⟨areaIndex (2,5,7),true,(110871/500000)⟩, ⟨areaIndex (0,1,7),true,(21919/200000)⟩,
   ⟨areaIndex (4,8,9),false,(576367/1000000)⟩, ⟨areaIndex (4,5,8),true,(3809/40000)⟩, ⟨areaIndex (3,8,9),false,(581649/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(585477/1000000)⟩, ⟨areaIndex (1,2,7),true,(81531/500000)⟩, ⟨areaIndex (5,8,9),true,(33463/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[31, 68],⟨areaIndex (2,3,5),true,(176261/250000)⟩⟩, .regular ⟨.polynomial 29,[98, 97, 8],⟨areaIndex (0,4,5),true,(11249/40000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 92, 34],⟨areaIndex (1,2,3),true,(366511/1000000)⟩⟩, .regular ⟨.polynomial 31,[78, 19, 71],⟨areaIndex (3,5,7),true,(12127/40000)⟩⟩,
   .regular ⟨.polynomial 0,[54, 18, 7],⟨areaIndex (3,5,7),false,(101029/200000)⟩⟩, .regular ⟨.polynomial 0,[55, 1, 19],⟨areaIndex (5,7,9),false,(13957/40000)⟩⟩,
   .regular ⟨.polynomial 1,[56, 81, 7],⟨areaIndex (3,8,9),false,(290681/500000)⟩⟩, .regular ⟨.polynomial 32,[14, 24, 75],⟨areaIndex (4,5,7),true,(154607/500000)⟩⟩,
   .regular ⟨.polynomial 33,[30, 94, 101, 7, 68],⟨areaIndex (2,5,9),true,(26841/200000)⟩⟩, .regular ⟨.polynomial 34,[30, 78, 7, 0, 61],⟨areaIndex (0,5,9),true,(262447/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[32, 84, 101, 1, 30],⟨areaIndex (1,5,9),true,(316507/1000000)⟩⟩, .regular ⟨.polynomial 36,[91, 12, 86, 80, 61],⟨areaIndex (4,5,8),true,(47629/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(47629/500000)⟩, ⟨areaIndex (1,5,9),true,(316507/1000000)⟩, ⟨areaIndex (0,5,9),true,(262447/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(26841/200000)⟩, ⟨areaIndex (4,5,7),true,(154607/500000)⟩, ⟨areaIndex (3,8,9),false,(290681/500000)⟩,
   ⟨areaIndex (5,7,9),false,(13957/40000)⟩, ⟨areaIndex (3,5,7),false,(101029/200000)⟩, ⟨areaIndex (3,5,7),true,(12127/40000)⟩,
   ⟨areaIndex (1,2,3),true,(366511/1000000)⟩, ⟨areaIndex (0,4,5),true,(11249/40000)⟩, ⟨areaIndex (2,3,5),true,(176261/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 4,[87, 15, 86, 80, 7],⟨areaIndex (5,8,9),true,(19353/125000)⟩⟩, .regular ⟨.polynomial 37,[9, 78, 27, 81, 7],⟨areaIndex (3,7,8),true,(30623/250000)⟩⟩,
   .regular ⟨.polynomial 9,[88, 79, 28, 1, 7],⟨areaIndex (5,7,9),true,(15267/100000)⟩⟩, .regular ⟨.polynomial 12,[121, 99, 105, 116, 20, 103, 74],⟨areaIndex (0,3,7),true,(111229/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[90, 100, 7, 95, 102, 8, 36],⟨areaIndex (4,7,9),true,(58313/500000)⟩⟩, .regular ⟨.polynomial 38,[116, 4, 95, 7, 114, 91, 66],⟨areaIndex (0,3,8),true,(130623/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[110, 3, 97, 7, 108, 87, 68],⟨areaIndex (1,4,7),true,(36753/250000)⟩⟩, .regular ⟨.polynomial 15,[107, 4, 98, 10, 103, 93, 68],⟨areaIndex (2,3,7),true,(115617/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[19, 85, 11, 6, 106, 88, 70],⟨areaIndex (2,7,8),true,(112129/1000000)⟩⟩, .regular ⟨.polynomial 17,[122, 6, 19, 103, 42, 4, 73],⟨areaIndex (0,7,9),true,(34691/200000)⟩⟩,
   .regular ⟨.polynomial 40,[19, 7, 113, 104, 44, 36, 42],⟨areaIndex (1,7,9),true,(87477/500000)⟩⟩, .regular ⟨.polynomial 41,[5, 119, 98],⟨areaIndex (0,3,5),true,(316623/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(316623/1000000)⟩, ⟨areaIndex (1,7,9),true,(87477/500000)⟩, ⟨areaIndex (0,7,9),true,(34691/200000)⟩,
   ⟨areaIndex (2,7,8),true,(112129/1000000)⟩, ⟨areaIndex (2,3,7),true,(115617/1000000)⟩, ⟨areaIndex (1,4,7),true,(36753/250000)⟩,
   ⟨areaIndex (0,3,8),true,(130623/1000000)⟩, ⟨areaIndex (4,7,9),true,(58313/500000)⟩, ⟨areaIndex (0,3,7),true,(111229/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(15267/100000)⟩, ⟨areaIndex (3,7,8),true,(30623/250000)⟩, ⟨areaIndex (5,8,9),true,(19353/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[121, 120, 12],⟨areaIndex (0,4,5),true,(140629/500000)⟩⟩, .regular ⟨.polynomial 20,[35, 115, 5],⟨areaIndex (1,2,3),true,(371679/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 3, 9],⟨areaIndex (1,4,9),true,(6853/15625)⟩⟩, .regular ⟨.polynomial 44,[47, 80, 101],⟨areaIndex (2,5,9),false,(10287/20000)⟩⟩,
   .regular ⟨.polynomial 45,[103, 14, 96],⟨areaIndex (3,5,7),true,(77123/250000)⟩⟩, .regular ⟨.polynomial 21,[79, 43, 14],⟨areaIndex (3,5,7),false,(49943/100000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 80, 44],⟨areaIndex (5,7,9),false,(42951/125000)⟩⟩, .regular ⟨.polynomial 22,[17, 45, 96],⟨areaIndex (3,8,9),true,(371893/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[49, 15, 97],⟨areaIndex (4,8,9),true,(66123/200000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (1,2,5),true,(371679/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (0,2,5),true,(140629/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[98, 49, 13, 19, 132, 113, 2],⟨areaIndex (4,7,8),true,(7911/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(7911/62500)⟩, ⟨areaIndex (0,2,5),true,(140629/500000)⟩, ⟨areaIndex (1,2,5),true,(371679/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(66123/200000)⟩, ⟨areaIndex (3,8,9),true,(371893/1000000)⟩, ⟨areaIndex (5,7,9),false,(42951/125000)⟩,
   ⟨areaIndex (3,5,7),false,(49943/100000)⟩, ⟨areaIndex (3,5,7),true,(77123/250000)⟩, ⟨areaIndex (2,5,9),false,(10287/20000)⟩,
   ⟨areaIndex (1,4,9),true,(6853/15625)⟩, ⟨areaIndex (1,2,3),true,(371679/1000000)⟩, ⟨areaIndex (0,4,5),true,(140629/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 104, 22, 111, 35, 36],⟨areaIndex (2,5,8),true,(21589/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[7, 105, 23, 112, 111, 22],⟨areaIndex (5,8,9),true,(7883/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[88, 23, 52, 9, 12, 4, 131],⟨areaIndex (1,2,7),true,(49883/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[89, 1, 7, 114, 89],⟨areaIndex (3,8,9),false,(557841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[90, 2, 8, 115, 120, 109],⟨areaIndex (4,5,8),true,(24491/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 106, 55, 27, 40, 4, 32],⟨areaIndex (2,5,7),true,(30021/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[2, 107, 56, 28, 116, 4],⟨areaIndex (5,7,9),true,(79951/500000)⟩⟩, .regular ⟨.polynomial 28,[22, 111],⟨areaIndex (2,3,5),true,(711979/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[141, 140, 3],⟨areaIndex (0,4,5),true,(70991/250000)⟩⟩, .regular ⟨.polynomial 30,[6, 135, 25],⟨areaIndex (1,2,3),true,(408149/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[96, 60, 3],⟨areaIndex (3,5,7),false,(246099/500000)⟩⟩, .regular ⟨.polynomial 32,[6, 11, 115],⟨areaIndex (4,5,7),true,(15877/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(15877/50000)⟩, ⟨areaIndex (3,5,7),false,(246099/500000)⟩, ⟨areaIndex (1,2,3),true,(408149/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(70991/250000)⟩, ⟨areaIndex (2,3,5),true,(711979/1000000)⟩, ⟨areaIndex (5,7,9),true,(79951/500000)⟩,
   ⟨areaIndex (2,5,7),true,(30021/125000)⟩, ⟨areaIndex (4,5,8),true,(24491/250000)⟩, ⟨areaIndex (3,8,9),false,(557841/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(49883/250000)⟩, ⟨areaIndex (5,8,9),true,(7883/50000)⟩, ⟨areaIndex (2,5,8),true,(21589/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 46,[12, 31, 113],⟨areaIndex (4,8,9),true,(168101/500000)⟩⟩, .regular ⟨.polynomial 33,[15, 135, 142, 5, 109],⟨areaIndex (2,5,9),true,(2269/15625)⟩⟩,
   .regular ⟨.polynomial 47,[155, 1, 147, 23, 111],⟨areaIndex (1,4,8),true,(13767/125000)⟩⟩, .regular ⟨.polynomial 48,[16, 22, 27, 9, 71],⟨areaIndex (0,5,7),true,(89751/500000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 121, 7, 2, 104],⟨areaIndex (0,5,9),true,(67047/250000)⟩⟩, .regular ⟨.polynomial 49,[29, 121, 1, 128, 6],⟨areaIndex (0,5,8),true,(46871/500000)⟩⟩,
   .regular ⟨.polynomial 35,[20, 128, 145, 4, 74],⟨areaIndex (1,5,9),true,(381427/1000000)⟩⟩, .regular ⟨.polynomial 4,[130, 12, 129, 123, 8],⟨areaIndex (5,8,9),true,(161343/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[27, 121, 70, 124, 25],⟨areaIndex (3,7,8),true,(62913/500000)⟩⟩, .regular ⟨.polynomial 7,[143, 126, 7, 134, 107],⟨areaIndex (2,4,9),true,(96533/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[132, 123, 72, 2, 18],⟨areaIndex (5,7,9),true,(32187/200000)⟩⟩, .regular ⟨.polynomial 14,[133, 143, 9, 138, 145, 11, 79],⟨areaIndex (4,7,9),true,(7413/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(7413/62500)⟩, ⟨areaIndex (5,7,9),true,(32187/200000)⟩, ⟨areaIndex (2,4,9),true,(96533/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(62913/500000)⟩, ⟨areaIndex (5,8,9),true,(161343/1000000)⟩, ⟨areaIndex (1,5,9),true,(381427/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(46871/500000)⟩, ⟨areaIndex (0,5,9),true,(67047/250000)⟩, ⟨areaIndex (0,5,7),true,(89751/500000)⟩,
   ⟨areaIndex (1,4,8),true,(13767/125000)⟩, ⟨areaIndex (2,5,9),true,(2269/15625)⟩, ⟨areaIndex (4,8,9),true,(168101/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[159, 4, 138, 7, 157, 134, 109],⟨areaIndex (0,3,8),true,(132219/1000000)⟩⟩, .regular ⟨.polynomial 39,[153, 2, 140, 6, 151, 130, 111],⟨areaIndex (1,4,7),true,(78073/500000)⟩⟩,
   .regular ⟨.polynomial 15,[150, 3, 141, 12, 146, 136, 111],⟨areaIndex (2,3,7),true,(29513/250000)⟩⟩, .regular ⟨.polynomial 16,[19, 128, 13, 6, 149, 131, 113],⟨areaIndex (2,7,8),true,(57597/500000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 5, 155, 146, 30, 78, 84],⟨areaIndex (1,7,9),true,(39731/200000)⟩⟩, .regular ⟨.polynomial 41,[4, 11, 140],⟨areaIndex (0,3,5),true,(318961/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[163, 12, 25],⟨areaIndex (0,4,5),true,(142353/500000)⟩⟩, .regular ⟨.polynomial 20,[28, 157, 4],⟨areaIndex (1,2,3),true,(51323/125000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 3, 8],⟨areaIndex (1,4,9),true,(473409/1000000)⟩⟩, .regular ⟨.polynomial 45,[144, 12, 137],⟨areaIndex (3,5,7),true,(155913/500000)⟩⟩,
   .regular ⟨.polynomial 21,[120, 84, 11],⟨areaIndex (3,5,7),false,(98233/200000)⟩⟩, .regular ⟨.polynomial 21,[1, 121, 85],⟨areaIndex (5,7,9),false,(170137/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(170137/500000)⟩, ⟨areaIndex (3,5,7),false,(98233/200000)⟩, ⟨areaIndex (3,5,7),true,(155913/500000)⟩,
   ⟨areaIndex (1,4,9),true,(473409/1000000)⟩, ⟨areaIndex (1,2,3),true,(51323/125000)⟩, ⟨areaIndex (0,4,5),true,(142353/500000)⟩,
   ⟨areaIndex (0,3,5),true,(318961/1000000)⟩, ⟨areaIndex (1,7,9),true,(39731/200000)⟩, ⟨areaIndex (2,7,8),true,(57597/500000)⟩,
   ⟨areaIndex (2,3,7),true,(29513/250000)⟩, ⟨areaIndex (1,4,7),true,(78073/500000)⟩, ⟨areaIndex (0,3,8),true,(132219/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 22,[15, 86, 137],⟨areaIndex (3,8,9),true,(375227/1000000)⟩⟩, .regular ⟨.polynomial 24,[37, 13, 138],⟨areaIndex (4,8,9),true,(42273/125000)⟩⟩,
   .regular ⟨.polynomial 25,[6],⟨areaIndex (1,2,5),true,(51323/125000)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (0,2,5),true,(142353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[136, 13, 166, 37, 180, 0, 10],⟨areaIndex (0,5,7),true,(36731/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[134, 91, 12, 167, 26, 155, 3],⟨areaIndex (4,7,8),true,(129199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[7, 146, 21, 153, 12, 1],⟨areaIndex (0,5,8),true,(1487/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[8, 147, 22, 154, 35, 37],⟨areaIndex (2,5,8),true,(45071/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[9, 148, 23, 155, 154, 21],⟨areaIndex (5,8,9),true,(80939/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[131, 22, 95, 11, 13, 6, 174],⟨areaIndex (1,2,7),true,(217651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[132, 1, 9, 157, 170, 134, 24],⟨areaIndex (2,4,8),false,(35553/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[133, 2, 10, 158, 133],⟨areaIndex (3,8,9),false,(553623/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(553623/1000000)⟩, ⟨areaIndex (2,4,8),false,(35553/62500)⟩, ⟨areaIndex (1,2,7),true,(217651/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(80939/500000)⟩, ⟨areaIndex (2,5,8),true,(45071/250000)⟩, ⟨areaIndex (0,5,8),true,(1487/15625)⟩,
   ⟨areaIndex (4,7,8),true,(129199/1000000)⟩, ⟨areaIndex (0,5,7),true,(36731/200000)⟩, ⟨areaIndex (0,2,5),true,(142353/500000)⟩,
   ⟨areaIndex (1,2,5),true,(51323/125000)⟩, ⟨areaIndex (4,8,9),true,(42273/125000)⟩, ⟨areaIndex (3,8,9),true,(375227/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[134, 3, 11, 159, 164, 153],⟨areaIndex (4,5,8),true,(98449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 150, 99, 28, 41, 5, 35],⟨areaIndex (2,5,7),true,(25033/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[2, 151, 100, 29, 160, 5],⟨areaIndex (5,7,9),true,(20289/125000)⟩⟩, .regular ⟨.polynomial 28,[23, 155],⟨areaIndex (2,3,5),true,(178761/250000)⟩⟩,
   .regular ⟨.polynomial 50,[24, 156],⟨areaIndex (2,4,5),true,(178761/250000)⟩⟩, .regular ⟨.polynomial 51,[28, 10, 164],⟨areaIndex (0,3,5),true,(320387/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[187, 11, 5],⟨areaIndex (0,4,5),true,(286617/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 181, 28],⟨areaIndex (1,2,3),true,(428703/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[142, 106, 5],⟨areaIndex (3,5,7),false,(122447/250000)⟩⟩, .regular ⟨.polynomial 32,[8, 15, 161],⟨areaIndex (4,5,7),true,(40081/125000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 34, 159],⟨areaIndex (4,8,9),true,(340807/1000000)⟩⟩, .regular ⟨.polynomial 33,[20, 181, 188, 7, 155],⟨areaIndex (2,5,9),true,(3771/25000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(3771/25000)⟩, ⟨areaIndex (4,8,9),true,(340807/1000000)⟩, ⟨areaIndex (4,5,7),true,(40081/125000)⟩,
   ⟨areaIndex (3,5,7),false,(122447/250000)⟩, ⟨areaIndex (1,2,3),true,(428703/1000000)⟩, ⟨areaIndex (0,4,5),true,(286617/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(320387/1000000)⟩, ⟨areaIndex (2,4,5),true,(178761/250000)⟩, ⟨areaIndex (2,3,5),true,(178761/250000)⟩,
   ⟨areaIndex (5,7,9),true,(20289/125000)⟩, ⟨areaIndex (2,5,7),true,(25033/100000)⟩, ⟨areaIndex (4,5,8),true,(98449/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 47,[201, 1, 193, 27, 157],⟨areaIndex (1,4,8),true,(1792/15625)⟩⟩, .regular ⟨.polynomial 52,[198, 175, 194, 185, 14],⟨areaIndex (0,3,4),true,(60129/500000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 28, 8, 12, 118],⟨areaIndex (0,5,7),true,(186307/1000000)⟩⟩, .regular ⟨.polynomial 34,[23, 168, 8, 3, 151],⟨areaIndex (0,5,9),true,(17073/62500)⟩⟩,
   .regular ⟨.polynomial 49,[10, 168, 1, 175, 7],⟨areaIndex (0,5,8),true,(9621/100000)⟩⟩, .regular ⟨.polynomial 4,[176, 14, 175, 169, 8],⟨areaIndex (5,8,9),true,(81297/500000)⟩⟩,
   .regular ⟨.polynomial 37,[32, 167, 116, 170, 30],⟨areaIndex (3,7,8),true,(12797/100000)⟩⟩, .regular ⟨.polynomial 9,[177, 168, 117, 1, 19],⟨areaIndex (5,7,9),true,(81257/500000)⟩⟩,
   .regular ⟨.polynomial 53,[196, 18, 183, 29, 194, 15, 124],⟨areaIndex (1,4,7),true,(401/2500)⟩⟩, .regular ⟨.polynomial 14,[179, 189, 9, 184, 191, 11, 125],⟨areaIndex (4,7,9),true,(7469/62500)⟩⟩,
   .regular ⟨.polynomial 38,[8, 4, 184, 6, 203, 180, 155],⟨areaIndex (0,3,8),true,(416/3125)⟩⟩, .regular ⟨.polynomial 15,[195, 3, 186, 11, 191, 181, 156],⟨areaIndex (2,3,7),true,(23783/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(23783/200000)⟩, ⟨areaIndex (0,3,8),true,(416/3125)⟩, ⟨areaIndex (4,7,9),true,(7469/62500)⟩,
   ⟨areaIndex (1,4,7),true,(401/2500)⟩, ⟨areaIndex (5,7,9),true,(81257/500000)⟩, ⟨areaIndex (3,7,8),true,(12797/100000)⟩,
   ⟨areaIndex (5,8,9),true,(81297/500000)⟩, ⟨areaIndex (0,5,8),true,(9621/100000)⟩, ⟨areaIndex (0,5,9),true,(17073/62500)⟩,
   ⟨areaIndex (0,5,7),true,(186307/1000000)⟩, ⟨areaIndex (0,3,4),true,(60129/500000)⟩, ⟨areaIndex (1,4,8),true,(1792/15625)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 16,[20, 173, 12, 5, 194, 176, 158],⟨areaIndex (2,7,8),true,(58411/500000)⟩⟩, .regular ⟨.polynomial 40,[17, 5, 200, 191, 34, 123, 129],⟨areaIndex (1,7,9),true,(209757/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 9, 185],⟨areaIndex (0,3,5),true,(32233/100000)⟩⟩, .regular ⟨.polynomial 42,[208, 10, 26],⟨areaIndex (0,4,5),true,(287659/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[30, 202, 4],⟨areaIndex (1,2,3),true,(214783/500000)⟩⟩, .regular ⟨.polynomial 43,[8, 3, 7],⟨areaIndex (1,4,9),true,(489661/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[189, 11, 182],⟨areaIndex (3,5,7),true,(31397/100000)⟩⟩, .regular ⟨.polynomial 21,[165, 129, 11],⟨areaIndex (3,5,7),false,(244793/500000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 166, 130],⟨areaIndex (5,7,9),false,(33813/100000)⟩⟩, .regular ⟨.polynomial 22,[14, 131, 182],⟨areaIndex (3,8,9),true,(377371/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[40, 12, 183],⟨areaIndex (4,8,9),true,(341703/1000000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (1,2,5),true,(214783/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(214783/500000)⟩, ⟨areaIndex (4,8,9),true,(341703/1000000)⟩, ⟨areaIndex (3,8,9),true,(377371/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(33813/100000)⟩, ⟨areaIndex (3,5,7),false,(244793/500000)⟩, ⟨areaIndex (3,5,7),true,(31397/100000)⟩,
   ⟨areaIndex (1,4,9),true,(489661/1000000)⟩, ⟨areaIndex (1,2,3),true,(214783/500000)⟩, ⟨areaIndex (0,4,5),true,(287659/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(32233/100000)⟩, ⟨areaIndex (1,7,9),true,(209757/1000000)⟩, ⟨areaIndex (2,7,8),true,(58411/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 26,[8],⟨areaIndex (0,2,5),true,(287659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[181, 13, 211, 39, 225, 0, 10],⟨areaIndex (0,5,7),true,(191007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[179, 136, 12, 212, 25, 200, 3],⟨areaIndex (4,7,8),true,(5227/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[7, 191, 20, 198, 12, 1],⟨areaIndex (0,5,8),true,(97511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[8, 192, 21, 199, 36, 38],⟨areaIndex (2,5,8),true,(91689/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[9, 193, 22, 200, 199, 21],⟨areaIndex (5,8,9),true,(1627/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[176, 22, 140, 11, 13, 6, 219],⟨areaIndex (1,2,7),true,(225759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[177, 1, 9, 202, 177],⟨areaIndex (3,8,9),false,(552801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[178, 2, 10, 203, 208, 197],⟨areaIndex (4,5,8),true,(6159/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 194, 143, 26, 41, 4, 33],⟨areaIndex (2,5,7),true,(63741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[2, 195, 144, 27, 204, 4],⟨areaIndex (5,7,9),true,(81393/500000)⟩⟩, .regular ⟨.polynomial 28,[22, 199],⟨areaIndex (2,3,5),true,(11198/15625)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(11198/15625)⟩, ⟨areaIndex (5,7,9),true,(81393/500000)⟩, ⟨areaIndex (2,5,7),true,(63741/250000)⟩,
   ⟨areaIndex (4,5,8),true,(6159/62500)⟩, ⟨areaIndex (3,8,9),false,(552801/1000000)⟩, ⟨areaIndex (1,2,7),true,(225759/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(1627/10000)⟩, ⟨areaIndex (2,5,8),true,(91689/500000)⟩, ⟨areaIndex (0,5,8),true,(97511/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(5227/40000)⟩, ⟨areaIndex (0,5,7),true,(191007/1000000)⟩, ⟨areaIndex (0,2,5),true,(287659/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 50,[23, 200],⟨areaIndex (2,4,5),true,(11198/15625)⟩⟩, .regular ⟨.polynomial 51,[26, 9, 208],⟨areaIndex (0,3,5),true,(323631/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 224, 26],⟨areaIndex (1,2,3),true,(218837/500000)⟩⟩, .regular ⟨.polynomial 0,[185, 149, 4],⟨areaIndex (3,5,7),false,(244657/500000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 13, 204],⟨areaIndex (4,5,7),true,(322219/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 31, 202],⟨areaIndex (4,8,9),true,(343179/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 224, 231, 6, 198],⟨areaIndex (2,5,9),true,(76801/500000)⟩⟩, .regular ⟨.polynomial 47,[244, 1, 236, 25, 200],⟨areaIndex (1,4,8),true,(14607/125000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 208, 18, 215, 4],⟨areaIndex (0,5,8),true,(97813/1000000)⟩⟩, .regular ⟨.polynomial 4,[216, 10, 215, 209, 5],⟨areaIndex (5,8,9),true,(81421/500000)⟩⟩,
   .regular ⟨.polynomial 37,[27, 207, 156, 210, 25],⟨areaIndex (3,7,8),true,(129371/1000000)⟩⟩, .regular ⟨.polynomial 9,[217, 208, 157, 1, 15],⟨areaIndex (5,7,9),true,(81413/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(81413/500000)⟩, ⟨areaIndex (3,7,8),true,(129371/1000000)⟩, ⟨areaIndex (5,8,9),true,(81421/500000)⟩,
   ⟨areaIndex (0,5,8),true,(97813/1000000)⟩, ⟨areaIndex (1,4,8),true,(14607/125000)⟩, ⟨areaIndex (2,5,9),true,(76801/500000)⟩,
   ⟨areaIndex (4,8,9),true,(343179/1000000)⟩, ⟨areaIndex (4,5,7),true,(322219/1000000)⟩, ⟨areaIndex (3,5,7),false,(244657/500000)⟩,
   ⟨areaIndex (1,2,3),true,(218837/500000)⟩, ⟨areaIndex (0,3,5),true,(323631/1000000)⟩, ⟨areaIndex (2,4,5),true,(11198/15625)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 53,[236, 14, 223, 24, 234, 11, 164],⟨areaIndex (1,4,7),true,(81673/500000)⟩⟩, .regular ⟨.polynomial 14,[219, 229, 6, 224, 231, 8, 165],⟨areaIndex (4,7,9),true,(29987/250000)⟩⟩,
   .regular ⟨.polynomial 15,[234, 2, 225, 7, 230, 220, 195],⟨areaIndex (2,3,7),true,(119273/1000000)⟩⟩, .regular ⟨.polynomial 16,[15, 212, 8, 4, 233, 215, 197],⟨areaIndex (2,7,8),true,(117713/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 4, 239, 230, 28, 162, 168],⟨areaIndex (1,7,9),true,(53697/250000)⟩⟩, .regular ⟨.polynomial 20,[22, 239, 2],⟨areaIndex (1,2,3),true,(27377/62500)⟩⟩,
   .regular ⟨.polynomial 43,[5, 1, 4],⟨areaIndex (1,4,9),true,(249041/500000)⟩⟩, .regular ⟨.polynomial 45,[226, 8, 219],⟨areaIndex (3,5,7),true,(315371/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[202, 166, 8],⟨areaIndex (3,5,7),false,(244637/500000)⟩⟩, .regular ⟨.polynomial 21,[1, 203, 167],⟨areaIndex (5,7,9),false,(336729/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 168, 219],⟨areaIndex (3,8,9),true,(94693/250000)⟩⟩, .regular ⟨.polynomial 24,[32, 9, 220],⟨areaIndex (4,8,9),true,(343623/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(343623/1000000)⟩, ⟨areaIndex (3,8,9),true,(94693/250000)⟩, ⟨areaIndex (5,7,9),false,(336729/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(244637/500000)⟩, ⟨areaIndex (3,5,7),true,(315371/1000000)⟩, ⟨areaIndex (1,4,9),true,(249041/500000)⟩,
   ⟨areaIndex (1,2,3),true,(27377/62500)⟩, ⟨areaIndex (1,7,9),true,(53697/250000)⟩, ⟨areaIndex (2,7,8),true,(117713/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(119273/1000000)⟩, ⟨areaIndex (4,7,9),true,(29987/250000)⟩, ⟨areaIndex (1,4,7),true,(81673/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 25,[6],⟨areaIndex (1,2,5),true,(27377/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[219, 28, 16, 254, 263, 249, 248],⟨areaIndex (1,3,8),true,(217141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[215, 172, 9, 248, 18, 236, 2],⟨areaIndex (4,7,8),true,(13141/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 227, 16, 234, 27, 29],⟨areaIndex (2,5,8),true,(92343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[7, 228, 17, 235, 234, 16],⟨areaIndex (5,8,9),true,(162863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[211, 17, 175, 9, 11, 4, 254],⟨areaIndex (1,2,7),true,(229231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[212, 1, 7, 237, 212],⟨areaIndex (3,8,9),false,(276319/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[213, 2, 8, 238, 243, 232],⟨areaIndex (4,5,8),true,(98563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 229, 178, 21, 32, 4, 25],⟨areaIndex (2,5,7),true,(128577/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[2, 230, 179, 22, 239, 4],⟨areaIndex (5,7,9),true,(509/3125)⟩⟩,
   .regular ⟨.polynomial 28,[18, 234],⟨areaIndex (2,3,5),true,(717563/1000000)⟩⟩, .regular ⟨.polynomial 50,[19, 235],⟨areaIndex (2,4,5),true,(717563/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(717563/1000000)⟩, ⟨areaIndex (2,3,5),true,(717563/1000000)⟩, ⟨areaIndex (5,7,9),true,(509/3125)⟩,
   ⟨areaIndex (2,5,7),true,(128577/500000)⟩, ⟨areaIndex (4,5,8),true,(98563/1000000)⟩, ⟨areaIndex (3,8,9),false,(276319/500000)⟩,
   ⟨areaIndex (1,2,7),true,(229231/1000000)⟩, ⟨areaIndex (5,8,9),true,(162863/1000000)⟩, ⟨areaIndex (2,5,8),true,(92343/500000)⟩,
   ⟨areaIndex (4,7,8),true,(13141/100000)⟩, ⟨areaIndex (1,3,8),true,(217141/1000000)⟩, ⟨areaIndex (1,2,5),true,(27377/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 30,[6, 258, 21],⟨areaIndex (1,2,3),true,(13797/31250)⟩⟩, .regular ⟨.polynomial 0,[219, 183, 3],⟨areaIndex (3,5,7),false,(24461/50000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 11, 238],⟨areaIndex (4,5,7),true,(322973/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 25, 236],⟨areaIndex (4,8,9),true,(172179/500000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 258, 265, 5, 232],⟨areaIndex (2,5,9),true,(19357/125000)⟩⟩, .regular ⟨.polynomial 47,[278, 1, 270, 22, 234],⟨areaIndex (1,4,8),true,(117969/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[249, 8, 248, 242, 4],⟨areaIndex (5,8,9),true,(162891/1000000)⟩⟩, .regular ⟨.polynomial 37,[23, 240, 189, 243, 21],⟨areaIndex (3,7,8),true,(130297/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[250, 241, 190, 1, 13],⟨areaIndex (5,7,9),true,(20361/125000)⟩⟩, .regular ⟨.polynomial 53,[269, 12, 256, 20, 267, 9, 197],⟨areaIndex (1,4,7),true,(164699/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[252, 262, 5, 257, 264, 7, 198],⟨areaIndex (4,7,9),true,(60077/500000)⟩⟩, .regular ⟨.polynomial 15,[267, 2, 258, 6, 263, 253, 228],⟨areaIndex (2,3,7),true,(119423/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(119423/1000000)⟩, ⟨areaIndex (4,7,9),true,(60077/500000)⟩, ⟨areaIndex (1,4,7),true,(164699/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(20361/125000)⟩, ⟨areaIndex (3,7,8),true,(130297/1000000)⟩, ⟨areaIndex (5,8,9),true,(162891/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(117969/1000000)⟩, ⟨areaIndex (2,5,9),true,(19357/125000)⟩, ⟨areaIndex (4,8,9),true,(172179/500000)⟩,
   ⟨areaIndex (4,5,7),true,(322973/1000000)⟩, ⟨areaIndex (3,5,7),false,(24461/50000)⟩, ⟨areaIndex (1,2,3),true,(13797/31250)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 16,[13, 245, 7, 4, 266, 248, 230],⟨areaIndex (2,7,8),true,(118193/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 4, 272, 263, 24, 195, 201],⟨areaIndex (1,7,9),true,(43393/200000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 272, 2],⟨areaIndex (1,2,3),true,(220827/500000)⟩⟩, .regular ⟨.polynomial 43,[5, 1, 4],⟨areaIndex (1,4,9),true,(250909/500000)⟩⟩,
   .regular ⟨.polynomial 45,[259, 8, 252],⟨areaIndex (3,5,7),true,(316297/1000000)⟩⟩, .regular ⟨.polynomial 21,[235, 199, 8],⟨areaIndex (3,5,7),false,(122303/250000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 236, 200],⟨areaIndex (5,7,9),false,(335803/1000000)⟩⟩, .regular ⟨.polynomial 22,[11, 201, 252],⟨areaIndex (3,8,9),true,(189849/500000)⟩⟩,
   .regular ⟨.polynomial 24,[29, 9, 253],⟨areaIndex (4,8,9),true,(86141/250000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (1,2,5),true,(220827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[247, 204, 8, 280, 16, 268, 1],⟨areaIndex (4,7,8),true,(65891/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 259, 15, 266, 24, 26],⟨areaIndex (2,5,8),true,(37059/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(37059/200000)⟩, ⟨areaIndex (4,7,8),true,(65891/500000)⟩, ⟨areaIndex (1,2,5),true,(220827/500000)⟩,
   ⟨areaIndex (4,8,9),true,(86141/250000)⟩, ⟨areaIndex (3,8,9),true,(189849/500000)⟩, ⟨areaIndex (5,7,9),false,(335803/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(122303/250000)⟩, ⟨areaIndex (3,5,7),true,(316297/1000000)⟩, ⟨areaIndex (1,4,9),true,(250909/500000)⟩,
   ⟨areaIndex (1,2,3),true,(220827/500000)⟩, ⟨areaIndex (1,7,9),true,(43393/200000)⟩, ⟨areaIndex (2,7,8),true,(118193/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[6, 260, 16, 267, 266, 15],⟨areaIndex (5,8,9),true,(32579/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[243, 16, 207, 8, 10, 3, 286],⟨areaIndex (1,2,7),true,(7209/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[244, 1, 6, 269, 244],⟨areaIndex (3,8,9),false,(276303/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[245, 2, 7, 270, 275, 264],⟨areaIndex (4,5,8),true,(49283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 261, 210, 20, 29, 4, 23],⟨areaIndex (2,5,7),true,(25817/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[2, 262, 211, 21, 271, 4],⟨areaIndex (5,7,9),true,(81449/500000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 266],⟨areaIndex (2,3,5),true,(718043/1000000)⟩⟩, .regular ⟨.polynomial 50,[18, 267],⟨areaIndex (2,4,5),true,(718043/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 290, 20],⟨areaIndex (1,2,3),true,(443111/1000000)⟩⟩, .regular ⟨.polynomial 0,[251, 215, 3],⟨areaIndex (3,5,7),false,(244601/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 11, 270],⟨areaIndex (4,5,7),true,(80837/250000)⟩⟩, .regular ⟨.polynomial 46,[12, 24, 268],⟨areaIndex (4,8,9),true,(43117/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(43117/125000)⟩, ⟨areaIndex (4,5,7),true,(80837/250000)⟩, ⟨areaIndex (3,5,7),false,(244601/500000)⟩,
   ⟨areaIndex (1,2,3),true,(443111/1000000)⟩, ⟨areaIndex (2,4,5),true,(718043/1000000)⟩, ⟨areaIndex (2,3,5),true,(718043/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(81449/500000)⟩, ⟨areaIndex (2,5,7),true,(25817/100000)⟩, ⟨areaIndex (4,5,8),true,(49283/500000)⟩,
   ⟨areaIndex (3,8,9),false,(276303/500000)⟩, ⟨areaIndex (1,2,7),true,(7209/31250)⟩, ⟨areaIndex (5,8,9),true,(32579/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 33,[14, 290, 297, 5, 264],⟨areaIndex (2,5,9),true,(77703/500000)⟩⟩, .regular ⟨.polynomial 47,[310, 1, 302, 21, 266],⟨areaIndex (1,4,8),true,(59237/500000)⟩⟩,
   .regular ⟨.polynomial 4,[281, 8, 280, 274, 4],⟨areaIndex (5,8,9),true,(162901/1000000)⟩⟩, .regular ⟨.polynomial 37,[22, 272, 221, 275, 20],⟨areaIndex (3,7,8),true,(4091/31250)⟩⟩,
   .regular ⟨.polynomial 9,[282, 273, 222, 1, 13],⟨areaIndex (5,7,9),true,(1629/10000)⟩⟩, .regular ⟨.polynomial 53,[301, 12, 288, 19, 299, 9, 229],⟨areaIndex (1,4,7),true,(82651/500000)⟩⟩,
   .regular ⟨.polynomial 14,[284, 294, 5, 289, 296, 7, 230],⟨areaIndex (4,7,9),true,(120249/1000000)⟩⟩, .regular ⟨.polynomial 15,[299, 2, 290, 6, 295, 285, 260],⟨areaIndex (2,3,7),true,(119487/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 277, 7, 4, 298, 280, 262],⟨areaIndex (2,7,8),true,(23691/200000)⟩⟩, .regular ⟨.polynomial 40,[12, 4, 304, 295, 23, 227, 233],⟨areaIndex (1,7,9),true,(54471/250000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 304, 2],⟨areaIndex (1,2,3),true,(17727/40000)⟩⟩, .regular ⟨.polynomial 43,[5, 1, 4],⟨areaIndex (1,4,9),true,(100687/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(100687/200000)⟩, ⟨areaIndex (1,2,3),true,(17727/40000)⟩, ⟨areaIndex (1,7,9),true,(54471/250000)⟩,
   ⟨areaIndex (2,7,8),true,(23691/200000)⟩, ⟨areaIndex (2,3,7),true,(119487/1000000)⟩, ⟨areaIndex (4,7,9),true,(120249/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(82651/500000)⟩, ⟨areaIndex (5,7,9),true,(1629/10000)⟩, ⟨areaIndex (3,7,8),true,(4091/31250)⟩,
   ⟨areaIndex (5,8,9),true,(162901/1000000)⟩, ⟨areaIndex (1,4,8),true,(59237/500000)⟩, ⟨areaIndex (2,5,9),true,(77703/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 45,[291, 8, 284],⟨areaIndex (3,5,7),true,(19807/62500)⟩⟩, .regular ⟨.polynomial 21,[267, 231, 8],⟨areaIndex (3,5,7),false,(1223/2500)⟩⟩,
   .regular ⟨.polynomial 21,[1, 268, 232],⟨areaIndex (5,7,9),false,(83797/250000)⟩⟩, .regular ⟨.polynomial 22,[11, 233, 284],⟨areaIndex (3,8,9),true,(380313/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[29, 9, 285],⟨areaIndex (4,8,9),true,(345031/1000000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (1,2,5),true,(17727/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[279, 236, 8, 312, 16, 300, 1],⟨areaIndex (4,7,8),true,(32989/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 291, 15, 298, 24, 26],⟨areaIndex (2,5,8),true,(11599/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[6, 292, 16, 299, 298, 15],⟨areaIndex (5,8,9),true,(81451/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[275, 16, 239, 8, 10, 3, 318],⟨areaIndex (1,2,7),true,(115647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[276, 1, 6, 301, 276],⟨areaIndex (3,8,9),false,(552599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[277, 2, 7, 302, 307, 296],⟨areaIndex (4,5,8),true,(98567/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(98567/1000000)⟩, ⟨areaIndex (3,8,9),false,(552599/1000000)⟩, ⟨areaIndex (1,2,7),true,(115647/500000)⟩,
   ⟨areaIndex (5,8,9),true,(81451/500000)⟩, ⟨areaIndex (2,5,8),true,(11599/62500)⟩, ⟨areaIndex (4,7,8),true,(32989/250000)⟩,
   ⟨areaIndex (1,2,5),true,(17727/40000)⟩, ⟨areaIndex (4,8,9),true,(345031/1000000)⟩, ⟨areaIndex (3,8,9),true,(380313/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(83797/250000)⟩, ⟨areaIndex (3,5,7),false,(1223/2500)⟩, ⟨areaIndex (3,5,7),true,(19807/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 293, 242, 20, 29, 4, 23],⟨areaIndex (2,5,7),true,(64659/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[2, 294, 243, 21, 303, 4],⟨areaIndex (5,7,9),true,(162903/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 298],⟨areaIndex (2,3,5),true,(143661/200000)⟩⟩, .regular ⟨.polynomial 50,[18, 299],⟨areaIndex (2,4,5),true,(143661/200000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 322, 20],⟨areaIndex (1,2,3),true,(443781/1000000)⟩⟩, .regular ⟨.polynomial 0,[283, 247, 3],⟨areaIndex (3,5,7),false,(489197/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 11, 302],⟨areaIndex (4,5,7),true,(323523/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 24, 300],⟨areaIndex (4,8,9),true,(69041/200000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 322, 329, 5, 296],⟨areaIndex (2,5,9),true,(31129/200000)⟩⟩, .regular ⟨.polynomial 47,[342, 1, 334, 21, 298],⟨areaIndex (1,4,8),true,(14837/125000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 306, 9, 313, 4],⟨areaIndex (2,5,8),true,(185723/1000000)⟩⟩, .regular ⟨.polynomial 4,[314, 9, 313, 307, 5],⟨areaIndex (5,8,9),true,(162903/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(162903/1000000)⟩, ⟨areaIndex (2,5,8),true,(185723/1000000)⟩, ⟨areaIndex (1,4,8),true,(14837/125000)⟩,
   ⟨areaIndex (2,5,9),true,(31129/200000)⟩, ⟨areaIndex (4,8,9),true,(69041/200000)⟩, ⟨areaIndex (4,5,7),true,(323523/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(489197/1000000)⟩, ⟨areaIndex (1,2,3),true,(443781/1000000)⟩, ⟨areaIndex (2,4,5),true,(143661/200000)⟩,
   ⟨areaIndex (2,3,5),true,(143661/200000)⟩, ⟨areaIndex (5,7,9),true,(162903/1000000)⟩, ⟨areaIndex (2,5,7),true,(64659/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 37,[23, 305, 254, 308, 21],⟨areaIndex (3,7,8),true,(131323/1000000)⟩⟩, .regular ⟨.polynomial 53,[333, 12, 320, 19, 331, 9, 261],⟨areaIndex (1,4,7),true,(165569/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[316, 326, 5, 321, 328, 7, 262],⟨areaIndex (4,7,9),true,(120291/1000000)⟩⟩, .regular ⟨.polynomial 15,[331, 13, 322, 6, 327, 317, 292],⟨areaIndex (2,3,7),true,(23903/200000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 309, 7, 3, 330, 312, 294],⟨areaIndex (2,7,8),true,(118603/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 15, 336, 327, 23, 259, 265],⟨areaIndex (1,7,9),true,(54567/250000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 336, 2],⟨areaIndex (1,2,3),true,(443809/1000000)⟩⟩, .regular ⟨.polynomial 43,[5, 1, 4],⟨areaIndex (1,4,9),true,(7877/15625)⟩⟩,
   .regular ⟨.polynomial 45,[323, 7, 316],⟨areaIndex (3,5,7),true,(317323/1000000)⟩⟩, .regular ⟨.polynomial 45,[15, 324, 317],⟨areaIndex (3,7,8),false,(303197/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 300, 264],⟨areaIndex (5,7,9),false,(334777/1000000)⟩⟩, .regular ⟨.polynomial 55,[326, 301, 11],⟨areaIndex (3,8,9),false,(276299/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(276299/500000)⟩, ⟨areaIndex (5,7,9),false,(334777/1000000)⟩, ⟨areaIndex (3,7,8),false,(303197/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(317323/1000000)⟩, ⟨areaIndex (1,4,9),true,(7877/15625)⟩, ⟨areaIndex (1,2,3),true,(443809/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(54567/250000)⟩, ⟨areaIndex (2,7,8),true,(118603/1000000)⟩, ⟨areaIndex (2,3,7),true,(23903/200000)⟩,
   ⟨areaIndex (4,7,9),true,(120291/1000000)⟩, ⟨areaIndex (1,4,7),true,(165569/1000000)⟩, ⟨areaIndex (3,7,8),true,(131323/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 22,[11, 266, 317],⟨areaIndex (3,8,9),true,(95181/250000)⟩⟩, .regular ⟨.polynomial 24,[30, 10, 318],⟨areaIndex (4,8,9),true,(345247/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (1,2,5),true,(443809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[312, 269, 9, 345, 17, 333, 1],⟨areaIndex (4,7,8),true,(66017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[22, 324, 15, 331, 314, 346],⟨areaIndex (1,3,8),false,(596013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[307, 27, 271, 8, 10, 2, 350],⟨areaIndex (1,2,7),true,(115773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[308, 18, 5, 333, 278, 344],⟨areaIndex (2,3,8),false,(609223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[309, 19, 6, 334, 336, 308],⟨areaIndex (4,8,9),false,(543469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[8, 325, 274, 19, 29, 21, 23],⟨areaIndex (2,5,7),true,(258851/1000000)⟩⟩, .regular ⟨.polynomial 28,[16, 329],⟨areaIndex (2,3,5),true,(718453/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 330],⟨areaIndex (2,4,5),true,(718453/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 353, 19],⟨areaIndex (1,2,3),true,(444061/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(444061/1000000)⟩, ⟨areaIndex (2,4,5),true,(718453/1000000)⟩, ⟨areaIndex (2,3,5),true,(718453/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(258851/1000000)⟩, ⟨areaIndex (4,8,9),false,(543469/1000000)⟩, ⟨areaIndex (2,3,8),false,(609223/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(115773/500000)⟩, ⟨areaIndex (1,3,8),false,(596013/1000000)⟩, ⟨areaIndex (4,7,8),true,(66017/500000)⟩,
   ⟨areaIndex (1,2,5),true,(443809/1000000)⟩, ⟨areaIndex (4,8,9),true,(345247/1000000)⟩, ⟨areaIndex (3,8,9),true,(95181/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 32,[36, 8, 332],⟨areaIndex (4,5,7),true,(323601/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 22, 330],⟨areaIndex (4,8,9),true,(13813/40000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 352, 359, 4, 326],⟨areaIndex (2,5,9),true,(155749/1000000)⟩⟩, .regular ⟨.polynomial 47,[372, 1, 364, 19, 328],⟨areaIndex (1,4,8),true,(14849/125000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 336, 7, 343, 34],⟨areaIndex (2,5,8),true,(2903/15625)⟩⟩, .regular ⟨.polynomial 37,[20, 334, 283, 337, 18],⟨areaIndex (3,7,8),true,(131599/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[362, 9, 349, 15, 360, 7, 290],⟨areaIndex (1,4,7),true,(20711/125000)⟩⟩, .regular ⟨.polynomial 14,[345, 355, 4, 350, 357, 6, 291],⟨areaIndex (4,7,9),true,(12031/100000)⟩⟩,
   .regular ⟨.polynomial 15,[360, 42, 351, 5, 356, 346, 321],⟨areaIndex (2,3,7),true,(59763/500000)⟩⟩, .regular ⟨.polynomial 16,[11, 338, 6, 3, 359, 341, 323],⟨areaIndex (2,7,8),true,(11869/100000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 44, 365, 356, 19, 288, 294],⟨areaIndex (1,7,9),true,(54607/250000)⟩⟩, .regular ⟨.polynomial 20,[17, 365, 2],⟨areaIndex (1,2,3),true,(55509/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(55509/125000)⟩, ⟨areaIndex (1,7,9),true,(54607/250000)⟩, ⟨areaIndex (2,7,8),true,(11869/100000)⟩,
   ⟨areaIndex (2,3,7),true,(59763/500000)⟩, ⟨areaIndex (4,7,9),true,(12031/100000)⟩, ⟨areaIndex (1,4,7),true,(20711/125000)⟩,
   ⟨areaIndex (3,7,8),true,(131599/1000000)⟩, ⟨areaIndex (2,5,8),true,(2903/15625)⟩, ⟨areaIndex (1,4,8),true,(14849/125000)⟩,
   ⟨areaIndex (2,5,9),true,(155749/1000000)⟩, ⟨areaIndex (4,8,9),true,(13813/40000)⟩, ⟨areaIndex (4,5,7),true,(323601/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 43,[5, 1, 4],⟨areaIndex (1,4,9),true,(252213/500000)⟩⟩, .regular ⟨.polynomial 45,[352, 7, 345],⟨areaIndex (3,5,7),true,(317599/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 328, 292],⟨areaIndex (5,7,9),false,(334501/1000000)⟩⟩, .regular ⟨.polynomial 22,[9, 293, 344],⟨areaIndex (3,8,9),true,(381/1000)⟩⟩,
   .regular ⟨.polynomial 24,[24, 8, 345],⟨areaIndex (4,8,9),true,(5396/15625)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (1,2,5),true,(55509/125000)⟩⟩,
   .regular ⟨.polynomial 56,[19],⟨areaIndex (2,3,4),false,(281547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[340, 297, 8, 373, 15, 361, 2],⟨areaIndex (4,7,8),true,(33017/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[50, 352, 14, 359, 370, 17, 366],⟨areaIndex (2,8,9),true,(2747/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[335, 55, 299, 7, 9, 3, 378],⟨areaIndex (1,2,7),true,(4633/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[34, 351, 300, 16, 24, 17, 19],⟨areaIndex (2,5,7),true,(32369/125000)⟩⟩, .regular ⟨.polynomial 28,[13, 355],⟨areaIndex (2,3,5),true,(35927/50000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(35927/50000)⟩, ⟨areaIndex (2,5,7),true,(32369/125000)⟩, ⟨areaIndex (1,2,7),true,(4633/20000)⟩,
   ⟨areaIndex (2,8,9),true,(2747/25000)⟩, ⟨areaIndex (4,7,8),true,(33017/250000)⟩, ⟨areaIndex (2,3,4),false,(281547/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(55509/125000)⟩, ⟨areaIndex (4,8,9),true,(5396/15625)⟩, ⟨areaIndex (3,8,9),true,(381/1000)⟩,
   ⟨areaIndex (5,7,9),false,(334501/1000000)⟩, ⟨areaIndex (3,5,7),true,(317599/1000000)⟩, ⟨areaIndex (1,4,9),true,(252213/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 50,[14, 356],⟨areaIndex (2,4,5),true,(35927/50000)⟩⟩, .regular ⟨.polynomial 30,[3, 379, 16],⟨areaIndex (1,2,3),true,(27761/62500)⟩⟩,
   .regular ⟨.polynomial 57,[342, 374, 3],⟨areaIndex (4,5,7),false,(4237/8000)⟩⟩, .regular ⟨.polynomial 32,[63, 7, 359],⟨areaIndex (4,5,7),true,(64727/200000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 20, 357],⟨areaIndex (4,8,9),true,(172689/500000)⟩⟩, .regular ⟨.polynomial 33,[11, 379, 386, 5, 353],⟨areaIndex (2,5,9),true,(38949/250000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 344, 380, 374, 6],⟨areaIndex (3,4,9),false,(7619/25000)⟩⟩, .regular ⟨.polynomial 47,[400, 2, 392, 18, 356],⟨areaIndex (1,4,8),true,(118833/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 364, 9, 371, 62],⟨areaIndex (2,5,8),true,(46457/250000)⟩⟩, .regular ⟨.polynomial 37,[19, 362, 311, 365, 18],⟨areaIndex (3,7,8),true,(16473/125000)⟩⟩,
   .regular ⟨.polynomial 7,[384, 367, 4, 375, 348],⟨areaIndex (2,4,9),true,(391/4000)⟩⟩, .regular ⟨.polynomial 53,[391, 12, 378, 17, 389, 10, 319],⟨areaIndex (1,4,7),true,(82871/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(82871/500000)⟩, ⟨areaIndex (2,4,9),true,(391/4000)⟩, ⟨areaIndex (3,7,8),true,(16473/125000)⟩,
   ⟨areaIndex (2,5,8),true,(46457/250000)⟩, ⟨areaIndex (1,4,8),true,(118833/1000000)⟩, ⟨areaIndex (3,4,9),false,(7619/25000)⟩,
   ⟨areaIndex (2,5,9),true,(38949/250000)⟩, ⟨areaIndex (4,8,9),true,(172689/500000)⟩, ⟨areaIndex (4,5,7),true,(64727/200000)⟩,
   ⟨areaIndex (4,5,7),false,(4237/8000)⟩, ⟨areaIndex (1,2,3),true,(27761/62500)⟩, ⟨areaIndex (2,4,5),true,(35927/50000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 14,[374, 384, 6, 379, 386, 8, 320],⟨areaIndex (4,7,9),true,(60159/500000)⟩⟩, .regular ⟨.polynomial 15,[389, 71, 380, 7, 385, 375, 350],⟨areaIndex (2,3,7),true,(29883/250000)⟩⟩,
   .regular ⟨.polynomial 16,[14, 367, 8, 4, 388, 370, 352],⟨areaIndex (2,7,8),true,(14843/125000)⟩⟩, .regular ⟨.polynomial 40,[13, 73, 394, 385, 21, 317, 323],⟨areaIndex (1,7,9),true,(109247/500000)⟩⟩,
   .regular ⟨.polynomial 59,[14, 64, 395, 19, 22, 24, 324],⟨areaIndex (1,8,9),true,(169869/500000)⟩⟩, .regular ⟨.polynomial 20,[19, 395, 3],⟨areaIndex (1,2,3),true,(222091/500000)⟩⟩,
   .regular ⟨.polynomial 60,[396, 2, 320],⟨areaIndex (1,3,9),true,(93579/200000)⟩⟩, .regular ⟨.polynomial 43,[7, 3, 6],⟨areaIndex (1,4,9),true,(252277/500000)⟩⟩,
   .regular ⟨.polynomial 61,[6, 5, 10],⟨areaIndex (2,3,8),true,(18503/50000)⟩⟩, .regular ⟨.polynomial 62,[361, 393, 17],⟨areaIndex (2,5,7),false,(232471/500000)⟩⟩,
   .regular ⟨.polynomial 63,[394, 7, 26],⟨areaIndex (2,4,8),true,(85953/250000)⟩⟩, .regular ⟨.polynomial 45,[386, 13, 379],⟨areaIndex (3,5,7),true,(39723/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(39723/125000)⟩, ⟨areaIndex (2,4,8),true,(85953/250000)⟩, ⟨areaIndex (2,5,7),false,(232471/500000)⟩,
   ⟨areaIndex (2,3,8),true,(18503/50000)⟩, ⟨areaIndex (1,4,9),true,(252277/500000)⟩, ⟨areaIndex (1,3,9),true,(93579/200000)⟩,
   ⟨areaIndex (1,2,3),true,(222091/500000)⟩, ⟨areaIndex (1,8,9),true,(169869/500000)⟩, ⟨areaIndex (1,7,9),true,(109247/500000)⟩,
   ⟨areaIndex (2,7,8),true,(14843/125000)⟩, ⟨areaIndex (2,3,7),true,(29883/250000)⟩, ⟨areaIndex (4,7,9),true,(60159/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 22,[14, 326, 377],⟨areaIndex (3,8,9),true,(76237/200000)⟩⟩, .regular ⟨.polynomial 24,[29, 12, 378],⟨areaIndex (4,8,9),true,(172693/500000)⟩⟩,
   .regular ⟨.polynomial 27,[26],⟨areaIndex (3,4,5),false,(14073/50000)⟩⟩, .regular ⟨.polynomial 56,[26],⟨areaIndex (2,3,4),false,(14073/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[373, 330, 12, 406, 20, 394, 2],⟨areaIndex (4,7,8),true,(132083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[337, 5, 30, 15, 337],⟨areaIndex (2,3,7),false,(41283/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,3, false⟩,[370, 26, 31, 402, 378, 410, 409],⟨areaIndex (1,3,7),false,(2441/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,7, true⟩,[85, 387, 21, 394, 17, 9],⟨areaIndex (2,7,8),false,(265441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[86, 388, 22, 395, 406, 26, 402],⟨areaIndex (2,8,9),true,(27479/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[371, 81, 8, 396, 371],⟨areaIndex (5,8,9),false,(83579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[70, 387, 336, 24, 34, 25, 28],⟨areaIndex (2,5,7),true,(259003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,9, false⟩,[71, 388, 337, 25, 400, 63],⟨areaIndex (4,7,9),false,(306747/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(306747/1000000)⟩, ⟨areaIndex (2,5,7),true,(259003/1000000)⟩, ⟨areaIndex (5,8,9),false,(83579/250000)⟩,
   ⟨areaIndex (2,8,9),true,(27479/250000)⟩, ⟨areaIndex (2,7,8),false,(265441/1000000)⟩, ⟨areaIndex (1,3,7),false,(2441/8000)⟩,
   ⟨areaIndex (2,3,7),false,(41283/125000)⟩, ⟨areaIndex (4,7,8),true,(132083/1000000)⟩, ⟨areaIndex (2,3,4),false,(14073/50000)⟩,
   ⟨areaIndex (3,4,5),false,(14073/50000)⟩, ⟨areaIndex (4,8,9),true,(172693/500000)⟩, ⟨areaIndex (3,8,9),true,(76237/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(222091/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),false,(2441/8000)⟩, ⟨areaIndex (1,3,8),true,(217141/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(596013/1000000)⟩, ⟨areaIndex (1,3,9),true,(93579/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,8),true,(118833/1000000)⟩, ⟨areaIndex (1,4,9),true,(252277/500000)⟩, ⟨areaIndex (1,4,9),false,(832999510431/1000000000000)⟩,
   ⟨areaIndex (1,8,9),true,(169869/500000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (2,3,4),false,(14073/50000)⟩,
   ⟨areaIndex (2,3,5),true,(35927/50000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),false,(41283/125000)⟩,
   ⟨areaIndex (2,3,8),true,(18503/50000)⟩, ⟨areaIndex (2,3,8),false,(609223/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(85953/250000)⟩,
   ⟨areaIndex (2,4,9),true,(391/4000)⟩, ⟨areaIndex (2,4,9),false,(191421/500000)⟩, ⟨areaIndex (2,5,7),true,(259003/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(46457/250000)⟩, ⟨areaIndex (2,5,9),true,(38949/250000)⟩, ⟨areaIndex (2,5,9),false,(10287/20000)⟩,
   ⟨areaIndex (2,7,8),true,(14843/125000)⟩, ⟨areaIndex (2,7,8),false,(265441/1000000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(27479/250000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(14073/50000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(7619/25000)⟩, ⟨areaIndex (3,5,7),true,(39723/125000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,7,8),true,(16473/125000)⟩, ⟨areaIndex (3,7,8),false,(303197/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(156401/1000000)⟩, ⟨areaIndex (4,5,7),true,(64727/200000)⟩, ⟨areaIndex (4,5,7),false,(4237/8000)⟩,
   ⟨areaIndex (4,5,8),true,(98567/1000000)⟩, ⟨areaIndex (4,7,8),true,(132083/1000000)⟩, ⟨areaIndex (4,7,9),true,(60159/500000)⟩,
   ⟨areaIndex (4,7,9),false,(306747/1000000)⟩, ⟨areaIndex (4,8,9),true,(172693/500000)⟩, ⟨areaIndex (4,8,9),false,(543469/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(162903/1000000)⟩, ⟨areaIndex (5,8,9),false,(83579/250000)⟩,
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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppmppStage0
