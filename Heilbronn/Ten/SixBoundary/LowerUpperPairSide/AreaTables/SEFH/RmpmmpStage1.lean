module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((308579/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((308579/500000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((504341/1000000),(788577/1000000)), ((150157/500000),(117717/200000)), ((21133/200000),(591987/1000000)), ((221213/500000),(209971/250000)), ((770287/1000000),(1)), ((119863/1000000),(265693/1000000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(23571760559/62500000000)⟩, ⟨areaIndex (4,5,9),false,(411279987123/500000000000)⟩, ⟨areaIndex (4,5,7),false,(308413542411/500000000000)⟩,
   ⟨areaIndex (3,5,9),false,(808500309/1000000000)⟩, ⟨areaIndex (3,4,9),false,(161356206177/500000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,4,9),false,(832999510431/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,2,9),false,(103073208113/500000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,7),false,(297667392411/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(145019003679/250000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(1541688559/2000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(271184137951/1000000000000)⟩, ⟨areaIndex (1,5,7),true,(182622091567/1000000000000)⟩, ⟨areaIndex (1,4,5),true,(415672777243/1000000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(8133944681/62500000000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(104980996321/250000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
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
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (308413542411/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (161356206177/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (103073208113/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (297667392411/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (145019003679/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1541688559/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (182622091567/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (415672777243/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (104980996321/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (4,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,4,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 4 2 5 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 4 5 7 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 4 0 1 3 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 4 1 3 5 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 4 5 7 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 7 0 4 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 5 9 1 3 4 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 8 0 4 5 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 8 2 4 5 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 8 9 0 2 4 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 8 9 2 4 5 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,3,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,4,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,2,4,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (3,5,7,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (4,5,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (4,5,7,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (4,7,8,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def terms38 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,2,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,3,4) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,3,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (0,4,7) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (1,2,3) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,8,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (4,5,7) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (4,8,9) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 1 5 0 2 4 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 2 4 0 7 8 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 7 0 3 4 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 9 1 2 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,2,3,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,3,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def terms60 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms61 : SignedPoly := [((1),[(1,2,5),(1,2,9)]), ((-110889/40000),[(1,2,5)]), ((-110889/40000),[(1,5,9)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 5) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := box_seed hbox hs (3,5,9) true true
          [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (21273/62500) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((583/1000) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := box_seed hbox hs (1,3,5) true true
          [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((389/500) : ℝ)^2 ≤ sarea (W 3) (W 5) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (583/1000))
        (w := (389/500)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation62 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 1 7 0 3 4 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,2,3,4)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (2,4,5) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   clause60_holds S hs,
   clause61_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[16, 59, 54],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 55, 23],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 26, 21],⟨areaIndex (4,8,9),false,(7957/12500)⟩⟩, .regular ⟨.polynomial 3,[71, 59, 68, 63, 20],⟨areaIndex (0,2,5),true,(94949/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[65, 58, 64, 62, 19],⟨areaIndex (0,2,8),true,(44647/250000)⟩⟩, .regular ⟨.polynomial 5,[63, 58, 62, 59, 20],⟨areaIndex (0,8,9),true,(31199/200000)⟩⟩,
   .regular ⟨.polynomial 6,[74, 41, 66, 54, 16],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 7,[57, 42, 55, 44, 17],⟨areaIndex (2,5,9),true,(3087/31250)⟩⟩,
   .regular ⟨.polynomial 8,[63, 43, 61, 44, 24],⟨areaIndex (4,7,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 9,[65, 31, 63, 32, 21],⟨areaIndex (4,5,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 10,[75, 33, 66, 52, 17],⟨areaIndex (0,5,9),true,(101819/1000000)⟩⟩, .regular ⟨.polynomial 11,[48, 31, 3, 36, 12],⟨areaIndex (2,5,7),true,(11197/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(11197/100000)⟩, ⟨areaIndex (0,5,9),true,(101819/1000000)⟩, ⟨areaIndex (4,5,8),true,(25703/250000)⟩,
   ⟨areaIndex (4,7,9),true,(25661/250000)⟩, ⟨areaIndex (2,5,9),true,(3087/31250)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩,
   ⟨areaIndex (0,8,9),true,(31199/200000)⟩, ⟨areaIndex (0,2,8),true,(44647/250000)⟩, ⟨areaIndex (0,2,5),true,(94949/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(7957/12500)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[2, 32, 35, 33, 14],⟨areaIndex (5,8,9),true,(15017/125000)⟩⟩, .regular ⟨.polynomial 13,[38, 31, 4, 34, 13],⟨areaIndex (4,7,8),true,(23527/250000)⟩⟩,
   .regular ⟨.polynomial 14,[72, 36, 68, 40, 12],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 15,[8, 44, 68, 53, 29],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[69, 34, 10, 7, 13],⟨areaIndex (0,7,9),true,(25309/200000)⟩⟩, .regular ⟨.polynomial 17,[65, 40, 59, 1, 23],⟨areaIndex (2,5,9),true,(107803/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[41, 36, 9, 5, 15],⟨areaIndex (5,7,9),true,(120763/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 73, 40, 79, 53, 75, 32],⟨areaIndex (2,5,8),true,(8777/62500)⟩⟩,
   .regular ⟨.polynomial 20,[41, 73, 38, 76, 1, 74, 33],⟨areaIndex (5,8,9),true,(28361/200000)⟩⟩, .regular ⟨.polynomial 21,[88, 57, 66, 81, 85, 62, 31],⟨areaIndex (0,3,7),true,(58953/500000)⟩⟩,
   .regular ⟨.polynomial 22,[68, 58, 65, 63, 67, 59, 32],⟨areaIndex (3,5,7),true,(183703/1000000)⟩⟩, .regular ⟨.polynomial 23,[44, 7, 41, 60, 2, 59, 22],⟨areaIndex (5,7,9),true,(124201/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(124201/1000000)⟩, ⟨areaIndex (3,5,7),true,(183703/1000000)⟩, ⟨areaIndex (0,3,7),true,(58953/500000)⟩,
   ⟨areaIndex (5,8,9),true,(28361/200000)⟩, ⟨areaIndex (2,5,8),true,(8777/62500)⟩, ⟨areaIndex (5,7,9),true,(120763/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(107803/1000000)⟩, ⟨areaIndex (0,7,9),true,(25309/200000)⟩, ⟨areaIndex (2,4,9),true,(93141/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(51063/500000)⟩, ⟨areaIndex (4,7,8),true,(23527/250000)⟩, ⟨areaIndex (5,8,9),true,(15017/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[78, 0, 46, 76, 77, 45, 26],⟨areaIndex (0,8,9),true,(82713/500000)⟩⟩, .regular ⟨.polynomial 25,[72, 1, 55, 67, 70, 48, 28],⟨areaIndex (1,4,7),true,(6803/50000)⟩⟩,
   .regular ⟨.polynomial 26,[82, 44, 15, 12, 79, 47, 27],⟨areaIndex (0,7,8),true,(25157/250000)⟩⟩, .regular ⟨.polynomial 27,[64, 45, 9, 13, 11, 48, 28],⟨areaIndex (2,7,8),true,(101329/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[88, 46, 64, 3, 83, 60, 25],⟨areaIndex (0,2,7),true,(166321/1000000)⟩⟩, .regular ⟨.polynomial 29,[66, 47, 54, 61, 65, 8, 26],⟨areaIndex (2,5,7),true,(16287/100000)⟩⟩,
   .regular ⟨.polynomial 30,[88, 84, 15],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 31,[85, 4, 17],⟨areaIndex (0,4,7),true,(35967/125000)⟩⟩,
   .regular ⟨.polynomial 32,[81, 6, 68],⟨areaIndex (1,2,4),true,(16103/50000)⟩⟩, .regular ⟨.polynomial 33,[69, 5, 19],⟨areaIndex (2,4,8),true,(288437/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 61, 10],⟨areaIndex (3,5,9),true,(50113/125000)⟩⟩, .regular ⟨.polynomial 35,[25, 21, 56],⟨areaIndex (4,5,7),true,(906/3125)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(906/3125)⟩, ⟨areaIndex (3,5,9),true,(50113/125000)⟩, ⟨areaIndex (2,4,8),true,(288437/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(16103/50000)⟩, ⟨areaIndex (0,4,7),true,(35967/125000)⟩, ⟨areaIndex (0,3,4),true,(144063/500000)⟩,
   ⟨areaIndex (2,5,7),true,(16287/100000)⟩, ⟨areaIndex (0,2,7),true,(166321/1000000)⟩, ⟨areaIndex (2,7,8),true,(101329/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(25157/250000)⟩, ⟨areaIndex (1,4,7),true,(6803/50000)⟩, ⟨areaIndex (0,8,9),true,(82713/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[37, 27, 12],⟨areaIndex (4,5,7),false,(119143/200000)⟩⟩, .regular ⟨.polynomial 37,[23, 28, 55],⟨areaIndex (4,8,9),true,(36219/125000)⟩⟩,
   .regular ⟨.polynomial 38,[89],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 39,[70],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[56, 76, 8, 11, 93, 24],⟨areaIndex (4,7,9),true,(25903/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[57, 7, 95, 36, 34, 53],⟨areaIndex (0,8,9),false,(122343/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[58, 8, 96, 37, 11, 83],⟨areaIndex (3,4,8),true,(53381/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[58, 0, 97, 101, 59, 84],⟨areaIndex (2,4,8),false,(144979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[59, 1, 98, 102, 58, 48],⟨areaIndex (3,8,9),false,(293241/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[57, 4, 28, 13, 113, 12, 93],⟨areaIndex (1,2,7),true,(125933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[58, 8, 21, 100, 102, 69],⟨areaIndex (4,5,8),true,(25987/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[58, 86, 92, 1, 110, 42, 105],⟨areaIndex (0,7,8),true,(104469/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(104469/1000000)⟩, ⟨areaIndex (4,5,8),true,(25987/250000)⟩, ⟨areaIndex (1,2,7),true,(125933/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(293241/500000)⟩, ⟨areaIndex (2,4,8),false,(144979/250000)⟩, ⟨areaIndex (3,4,8),true,(53381/500000)⟩,
   ⟨areaIndex (0,8,9),false,(122343/250000)⟩, ⟨areaIndex (4,7,9),true,(25903/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(36219/125000)⟩, ⟨areaIndex (4,5,7),false,(119143/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[53, 12, 18, 84, 86, 77, 13],⟨areaIndex (3,7,9),true,(125481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[54, 13, 19, 85, 33, 72],⟨areaIndex (4,7,9),true,(51921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[55, 3, 30, 16, 118, 116, 115],⟨areaIndex (0,1,8),true,(26197/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[56, 4, 31, 17, 12, 95],⟨areaIndex (1,5,8),true,(12389/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[7, 70, 3, 80, 119, 1, 114],⟨areaIndex (0,1,7),true,(10793/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[8, 71, 4, 81, 99, 1, 95],⟨areaIndex (1,5,7),true,(103393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[9, 72, 5, 82, 94, 34, 36],⟨areaIndex (2,5,7),true,(96897/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[18, 76, 41, 8, 121, 120, 2],⟨areaIndex (0,1,8),true,(107157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[19, 77, 42, 9, 116, 52, 27],⟨areaIndex (0,2,8),true,(200923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[20, 78, 43, 10, 110, 46, 40],⟨areaIndex (0,8,9),true,(198581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[21, 79, 44, 11, 95, 3],⟨areaIndex (2,5,8),true,(142159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[60, 35, 9, 23, 26, 20, 107],⟨areaIndex (1,2,7),true,(151067/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(151067/1000000)⟩, ⟨areaIndex (2,5,8),true,(142159/1000000)⟩, ⟨areaIndex (0,8,9),true,(198581/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(200923/1000000)⟩, ⟨areaIndex (0,1,8),true,(107157/1000000)⟩, ⟨areaIndex (2,5,7),true,(96897/500000)⟩,
   ⟨areaIndex (1,5,7),true,(103393/500000)⟩, ⟨areaIndex (0,1,7),true,(10793/100000)⟩, ⟨areaIndex (1,5,8),true,(12389/125000)⟩,
   ⟨areaIndex (0,1,8),true,(26197/250000)⟩, ⟨areaIndex (4,7,9),true,(51921/500000)⟩, ⟨areaIndex (3,7,9),true,(125481/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[61, 39, 22, 13, 61],⟨areaIndex (4,8,9),false,(576807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[0, 79, 11, 47, 121, 4, 54],⟨areaIndex (0,2,7),true,(210207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[1, 80, 12, 48, 115, 4],⟨areaIndex (0,7,9),true,(29529/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[2, 81, 13, 49, 100, 4, 45],⟨areaIndex (2,5,7),true,(104251/500000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 36],⟨areaIndex (0,2,4),true,(89081/125000)⟩⟩, .regular ⟨.polynomial 41,[17, 83],⟨areaIndex (0,4,9),true,(704319/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[38, 87],⟨areaIndex (2,4,5),true,(701179/1000000)⟩⟩, .regular ⟨.polynomial 43,[83, 5, 103],⟨areaIndex (0,4,7),false,(57837/100000)⟩⟩,
   .regular ⟨.polynomial 44,[126, 122, 25],⟨areaIndex (0,3,4),true,(146381/500000)⟩⟩, .regular ⟨.polynomial 45,[47, 6, 20],⟨areaIndex (0,3,9),true,(48879/125000)⟩⟩,
   .regular ⟨.polynomial 46,[124, 22, 56],⟨areaIndex (0,4,7),true,(291577/1000000)⟩⟩, .regular ⟨.polynomial 47,[11, 116, 110],⟨areaIndex (1,2,3),true,(337067/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(337067/1000000)⟩, ⟨areaIndex (0,4,7),true,(291577/1000000)⟩, ⟨areaIndex (0,3,9),true,(48879/125000)⟩,
   ⟨areaIndex (0,3,4),true,(146381/500000)⟩, ⟨areaIndex (0,4,7),false,(57837/100000)⟩, ⟨areaIndex (2,4,5),true,(701179/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(704319/1000000)⟩, ⟨areaIndex (0,2,4),true,(89081/125000)⟩, ⟨areaIndex (2,5,7),true,(104251/500000)⟩,
   ⟨areaIndex (0,7,9),true,(29529/200000)⟩, ⟨areaIndex (0,2,7),true,(210207/1000000)⟩, ⟨areaIndex (4,8,9),false,(576807/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[100, 23, 90],⟨areaIndex (3,8,9),true,(311481/1000000)⟩⟩, .regular ⟨.polynomial 49,[26, 59, 94],⟨areaIndex (4,5,7),true,(18191/62500)⟩⟩,
   .regular ⟨.polynomial 50,[60, 24, 92],⟨areaIndex (4,8,9),true,(5819/20000)⟩⟩, .regular ⟨.polynomial 6,[143, 59, 10, 123, 85],⟨areaIndex (0,2,9),true,(12073/125000)⟩⟩,
   .regular ⟨.polynomial 51,[37, 114, 124, 116, 87],⟨areaIndex (2,5,9),true,(118603/1000000)⟩⟩, .regular ⟨.polynomial 52,[133, 43, 131, 10, 93],⟨areaIndex (4,5,8),true,(104397/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 62, 12, 114, 94],⟨areaIndex (4,7,9),true,(52553/500000)⟩⟩, .regular ⟨.polynomial 53,[144, 12, 135, 40, 86],⟨areaIndex (0,2,5),true,(103401/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 98, 1, 101, 80],⟨areaIndex (4,7,8),true,(12211/125000)⟩⟩, .regular ⟨.polynomial 14,[139, 6, 135, 8, 39],⟨areaIndex (3,4,8),true,(22897/200000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 111, 16, 120, 96],⟨areaIndex (2,4,9),true,(47313/500000)⟩⟩, .regular ⟨.polynomial 18,[106, 101, 4, 62, 22],⟨areaIndex (5,7,9),true,(27547/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(27547/200000)⟩, ⟨areaIndex (2,4,9),true,(47313/500000)⟩, ⟨areaIndex (3,4,8),true,(22897/200000)⟩,
   ⟨areaIndex (4,7,8),true,(12211/125000)⟩, ⟨areaIndex (0,2,5),true,(103401/1000000)⟩, ⟨areaIndex (4,7,9),true,(52553/500000)⟩,
   ⟨areaIndex (4,5,8),true,(104397/1000000)⟩, ⟨areaIndex (2,5,9),true,(118603/1000000)⟩, ⟨areaIndex (0,2,9),true,(12073/125000)⟩,
   ⟨areaIndex (4,8,9),true,(5819/20000)⟩, ⟨areaIndex (4,5,7),true,(18191/62500)⟩, ⟨areaIndex (3,8,9),true,(311481/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[20, 138, 105, 19, 56, 140, 16],⟨areaIndex (2,5,8),true,(164411/1000000)⟩⟩, .regular ⟨.polynomial 20,[106, 19, 103, 141, 1, 139, 17],⟨areaIndex (5,8,9),true,(150353/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[3, 151, 20, 47, 10, 130, 102],⟨areaIndex (1,5,9),true,(34803/125000)⟩⟩, .regular ⟨.polynomial 21,[154, 123, 132, 22, 34, 128, 97],⟨areaIndex (0,3,7),true,(6121/50000)⟩⟩,
   .regular ⟨.polynomial 55,[40, 5, 106, 23, 30, 124, 44],⟨areaIndex (0,7,9),true,(81589/500000)⟩⟩, .regular ⟨.polynomial 22,[135, 125, 35, 130, 134, 22, 99],⟨areaIndex (3,5,7),true,(47063/250000)⟩⟩,
   .regular ⟨.polynomial 23,[111, 7, 108, 23, 4, 126, 46],⟨areaIndex (5,7,9),true,(151733/1000000)⟩⟩, .regular ⟨.polynomial 56,[22, 124, 120, 29, 21, 127, 103],⟨areaIndex (2,3,7),true,(1476/15625)⟩⟩,
   .regular ⟨.polynomial 25,[139, 1, 122, 5, 137, 115, 95],⟨areaIndex (1,4,7),true,(142443/1000000)⟩⟩, .regular ⟨.polynomial 27,[26, 111, 16, 12, 10, 114, 94],⟨areaIndex (2,7,8),true,(5203/50000)⟩⟩,
   .regular ⟨.polynomial 57,[22, 3, 140, 127, 55, 45, 54],⟨areaIndex (1,7,9),true,(15713/100000)⟩⟩, .regular ⟨.polynomial 30,[153, 149, 13],⟨areaIndex (0,3,4),true,(60097/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(60097/200000)⟩, ⟨areaIndex (1,7,9),true,(15713/100000)⟩, ⟨areaIndex (2,7,8),true,(5203/50000)⟩,
   ⟨areaIndex (1,4,7),true,(142443/1000000)⟩, ⟨areaIndex (2,3,7),true,(1476/15625)⟩, ⟨areaIndex (5,7,9),true,(151733/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(47063/250000)⟩, ⟨areaIndex (0,7,9),true,(81589/500000)⟩, ⟨areaIndex (0,3,7),true,(6121/50000)⟩,
   ⟨areaIndex (1,5,9),true,(34803/125000)⟩, ⟨areaIndex (5,8,9),true,(150353/1000000)⟩, ⟨areaIndex (2,5,8),true,(164411/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[150, 48, 15],⟨areaIndex (0,4,7),true,(295157/1000000)⟩⟩, .regular ⟨.polynomial 58,[37, 142, 5],⟨areaIndex (1,2,3),true,(338531/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[143, 3, 49],⟨areaIndex (1,3,9),true,(375611/1000000)⟩⟩, .regular ⟨.polynomial 33,[135, 5, 18],⟨areaIndex (2,4,8),true,(73687/250000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 51, 9],⟨areaIndex (3,5,9),true,(232733/500000)⟩⟩, .regular ⟨.polynomial 35,[23, 20, 122],⟨areaIndex (4,5,7),true,(59017/200000)⟩⟩,
   .regular ⟨.polynomial 36,[103, 23, 11],⟨areaIndex (4,5,7),false,(565721/1000000)⟩⟩, .regular ⟨.polynomial 37,[22, 24, 121],⟨areaIndex (4,8,9),true,(147897/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (1,2,5),true,(338531/1000000)⟩⟩, .regular ⟨.polynomial 60,[38],⟨areaIndex (2,3,4),false,(298821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[122, 142, 9, 44, 40, 23],⟨areaIndex (4,7,9),true,(105981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[123, 7, 161, 50, 31, 119],⟨areaIndex (0,8,9),false,(241417/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(241417/500000)⟩, ⟨areaIndex (4,7,9),true,(105981/1000000)⟩, ⟨areaIndex (2,3,4),false,(298821/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(338531/1000000)⟩, ⟨areaIndex (4,8,9),true,(147897/500000)⟩, ⟨areaIndex (4,5,7),false,(565721/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(59017/200000)⟩, ⟨areaIndex (3,5,9),true,(232733/500000)⟩, ⟨areaIndex (2,4,8),true,(73687/250000)⟩,
   ⟨areaIndex (1,3,9),true,(375611/1000000)⟩, ⟨areaIndex (1,2,3),true,(338531/1000000)⟩, ⟨areaIndex (0,4,7),true,(295157/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[124, 8, 162, 51, 164, 41],⟨areaIndex (4,5,8),true,(105063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[119, 145, 16, 49, 10, 147, 138],⟨areaIndex (3,7,9),true,(63437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[118, 0, 15, 155, 54, 168, 52],⟨areaIndex (0,7,8),true,(219/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[71, 21, 47, 19, 179, 178, 176],⟨areaIndex (0,1,7),true,(27747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[117, 10, 48, 148, 150, 141, 11],⟨areaIndex (3,7,9),true,(33073/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[118, 4, 28, 13, 8, 157],⟨areaIndex (1,5,8),true,(58933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[117, 23, 1, 24, 16, 9, 162],⟨areaIndex (1,2,7),true,(89627/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[70, 133, 2, 143, 161, 1, 28],⟨areaIndex (1,5,7),true,(11037/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[13, 137, 35, 7, 182, 181, 4],⟨areaIndex (0,1,8),true,(21701/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[14, 138, 36, 8, 52, 37, 55],⟨areaIndex (0,2,8),true,(223391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[15, 139, 37, 9, 52, 107, 29],⟨areaIndex (0,8,9),true,(10613/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[120, 33, 15, 10, 120],⟨areaIndex (4,8,9),false,(70893/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(70893/125000)⟩, ⟨areaIndex (0,8,9),true,(10613/50000)⟩, ⟨areaIndex (0,2,8),true,(223391/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(21701/200000)⟩, ⟨areaIndex (1,5,7),true,(11037/50000)⟩, ⟨areaIndex (1,2,7),true,(89627/500000)⟩,
   ⟨areaIndex (1,5,8),true,(58933/500000)⟩, ⟨areaIndex (3,7,9),true,(33073/250000)⟩, ⟨areaIndex (0,1,7),true,(27747/250000)⟩,
   ⟨areaIndex (0,7,8),true,(219/2000)⟩, ⟨areaIndex (3,7,9),true,(63437/500000)⟩, ⟨areaIndex (4,5,8),true,(105063/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[0, 138, 13, 39, 55, 2, 44],⟨areaIndex (0,2,7),true,(110651/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[1, 139, 14, 40, 54, 36, 44],⟨areaIndex (2,5,7),true,(222693/1000000)⟩⟩,
   .support 61 ⟨areaIndex (1,2,5), areaIndex (1,2,9), areaIndex (1,5,9), (110889/40000)⟩ [17, 131] ⟨areaIndex (1,5,9),true,(313357/1000000)⟩, .regular ⟨.polynomial 40,[12, 29],⟨areaIndex (0,2,4),true,(72041/100000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 142],⟨areaIndex (0,4,9),true,(14187/20000)⟩⟩, .regular ⟨.polynomial 42,[31, 146],⟨areaIndex (2,4,5),true,(70391/100000)⟩⟩,
   .regular ⟨.polynomial 43,[142, 5, 162],⟨areaIndex (0,4,7),false,(22691/40000)⟩⟩, .regular ⟨.polynomial 0,[143, 9, 181],⟨areaIndex (2,4,8),false,(282593/500000)⟩⟩,
   .regular ⟨.polynomial 45,[40, 39, 15],⟨areaIndex (0,3,9),true,(41789/100000)⟩⟩, .regular ⟨.polynomial 46,[183, 18, 48],⟨areaIndex (0,4,7),true,(75047/250000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 175, 38],⟨areaIndex (1,2,3),true,(183359/500000)⟩⟩, .regular ⟨.polynomial 48,[159, 18, 149],⟨areaIndex (3,8,9),true,(79573/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(79573/250000)⟩, ⟨areaIndex (1,2,3),true,(183359/500000)⟩, ⟨areaIndex (0,4,7),true,(75047/250000)⟩,
   ⟨areaIndex (0,3,9),true,(41789/100000)⟩, ⟨areaIndex (2,4,8),false,(282593/500000)⟩, ⟨areaIndex (0,4,7),false,(22691/40000)⟩,
   ⟨areaIndex (2,4,5),true,(70391/100000)⟩, ⟨areaIndex (0,4,9),true,(14187/20000)⟩, ⟨areaIndex (0,2,4),true,(72041/100000)⟩,
   ⟨areaIndex (1,5,9),true,(313357/1000000)⟩, ⟨areaIndex (2,5,7),true,(222693/1000000)⟩, ⟨areaIndex (0,2,7),true,(110651/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 49,[23, 51, 153],⟨areaIndex (4,5,7),true,(295751/1000000)⟩⟩, .regular ⟨.polynomial 50,[52, 26, 151],⟨areaIndex (4,8,9),true,(296669/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[202, 51, 10, 182, 144],⟨areaIndex (0,2,9),true,(97693/1000000)⟩⟩, .regular ⟨.polynomial 51,[30, 173, 183, 175, 146],⟨areaIndex (2,5,9),true,(6329/50000)⟩⟩,
   .regular ⟨.polynomial 52,[192, 36, 190, 10, 152],⟨areaIndex (4,5,8),true,(105351/1000000)⟩⟩, .regular ⟨.polynomial 8,[7, 54, 12, 173, 153],⟨areaIndex (4,7,9),true,(26763/250000)⟩⟩,
   .regular ⟨.polynomial 53,[203, 12, 194, 33, 145],⟨areaIndex (0,2,5),true,(109969/1000000)⟩⟩, .regular ⟨.polynomial 10,[204, 162, 195, 16, 146],⟨areaIndex (0,5,9),true,(26567/250000)⟩⟩,
   .regular ⟨.polynomial 62,[35, 3, 184, 55, 145],⟨areaIndex (1,5,8),true,(14747/125000)⟩⟩, .regular ⟨.polynomial 13,[8, 159, 3, 162, 141],⟨areaIndex (4,7,8),true,(49663/500000)⟩⟩,
   .regular ⟨.polynomial 14,[200, 8, 196, 10, 34],⟨areaIndex (3,4,8),true,(118449/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 172, 18, 181, 157],⟨areaIndex (2,4,9),true,(95351/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(95351/1000000)⟩, ⟨areaIndex (3,4,8),true,(118449/1000000)⟩, ⟨areaIndex (4,7,8),true,(49663/500000)⟩,
   ⟨areaIndex (1,5,8),true,(14747/125000)⟩, ⟨areaIndex (0,5,9),true,(26567/250000)⟩, ⟨areaIndex (0,2,5),true,(109969/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(26763/250000)⟩, ⟨areaIndex (4,5,8),true,(105351/1000000)⟩, ⟨areaIndex (2,5,9),true,(6329/50000)⟩,
   ⟨areaIndex (0,2,9),true,(97693/1000000)⟩, ⟨areaIndex (4,8,9),true,(296669/1000000)⟩, ⟨areaIndex (4,5,7),true,(295751/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 19,[22, 198, 165, 20, 50, 200, 17],⟨areaIndex (2,5,8),true,(171673/1000000)⟩⟩, .regular ⟨.polynomial 20,[166, 20, 163, 201, 54, 199, 18],⟨areaIndex (5,8,9),true,(156413/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[50, 51, 175, 34, 21, 191, 160],⟨areaIndex (1,4,7),true,(78453/500000)⟩⟩, .regular ⟨.polynomial 21,[214, 183, 192, 23, 35, 188, 157],⟨areaIndex (0,3,7),true,(123817/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[37, 4, 166, 24, 29, 184, 20],⟨areaIndex (0,7,9),true,(85971/500000)⟩⟩, .regular ⟨.polynomial 22,[195, 185, 33, 190, 194, 23, 159],⟨areaIndex (3,5,7),true,(190709/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[171, 6, 168, 24, 4, 186, 22],⟨areaIndex (5,7,9),true,(157253/1000000)⟩⟩, .regular ⟨.polynomial 56,[55, 184, 180, 30, 22, 187, 163],⟨areaIndex (2,3,7),true,(99291/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[26, 170, 16, 10, 8, 173, 153],⟨areaIndex (2,7,8),true,(2113/20000)⟩⟩, .regular ⟨.polynomial 57,[22, 2, 199, 186, 48, 40, 113],⟨areaIndex (1,7,9),true,(1751/10000)⟩⟩,
   .regular ⟨.polynomial 64,[170, 58, 48],⟨areaIndex (0,2,3),false,(879913/1000000)⟩⟩, .regular ⟨.polynomial 30,[213, 209, 12],⟨areaIndex (0,3,4),true,(304449/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(304449/1000000)⟩, ⟨areaIndex (0,2,3),false,(879913/1000000)⟩, ⟨areaIndex (1,7,9),true,(1751/10000)⟩,
   ⟨areaIndex (2,7,8),true,(2113/20000)⟩, ⟨areaIndex (2,3,7),true,(99291/1000000)⟩, ⟨areaIndex (5,7,9),true,(157253/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(190709/1000000)⟩, ⟨areaIndex (0,7,9),true,(85971/500000)⟩, ⟨areaIndex (0,3,7),true,(123817/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(78453/500000)⟩, ⟨areaIndex (5,8,9),true,(156413/1000000)⟩, ⟨areaIndex (2,5,8),true,(171673/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 31,[210, 45, 14],⟨areaIndex (0,4,7),true,(150913/500000)⟩⟩, .regular ⟨.polynomial 58,[42, 202, 5],⟨areaIndex (1,2,3),true,(74309/200000)⟩⟩,
   .regular ⟨.polynomial 32,[43, 11, 194],⟨areaIndex (1,2,4),true,(10729/25000)⟩⟩, .regular ⟨.polynomial 33,[195, 6, 17],⟨areaIndex (2,4,8),true,(37247/125000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 47, 9],⟨areaIndex (3,5,9),true,(240127/500000)⟩⟩, .regular ⟨.polynomial 35,[24, 19, 182],⟨areaIndex (4,5,7),true,(297677/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[163, 24, 11],⟨areaIndex (4,5,7),false,(111651/200000)⟩⟩, .regular ⟨.polynomial 37,[21, 25, 181],⟨areaIndex (4,8,9),true,(149689/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (1,2,5),true,(74309/200000)⟩⟩, .regular ⟨.polynomial 60,[39],⟨areaIndex (2,3,4),false,(29609/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[182, 202, 9, 45, 41, 22],⟨areaIndex (4,7,9),true,(26869/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[183, 7, 221, 49, 32, 179],⟨areaIndex (0,8,9),false,(239747/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(239747/500000)⟩, ⟨areaIndex (4,7,9),true,(26869/250000)⟩, ⟨areaIndex (2,3,4),false,(29609/100000)⟩,
   ⟨areaIndex (1,2,5),true,(74309/200000)⟩, ⟨areaIndex (4,8,9),true,(149689/500000)⟩, ⟨areaIndex (4,5,7),false,(111651/200000)⟩,
   ⟨areaIndex (4,5,7),true,(297677/1000000)⟩, ⟨areaIndex (3,5,9),true,(240127/500000)⟩, ⟨areaIndex (2,4,8),true,(37247/125000)⟩,
   ⟨areaIndex (1,2,4),true,(10729/25000)⟩, ⟨areaIndex (1,2,3),true,(74309/200000)⟩, ⟨areaIndex (0,4,7),true,(150913/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[184, 8, 222, 50, 224, 42],⟨areaIndex (4,5,8),true,(105691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[181, 5, 50, 223, 14, 3, 207],⟨areaIndex (2,3,8),false,(636311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[181, 18, 215, 55, 53, 52, 228],⟨areaIndex (0,7,8),true,(112691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[131, 21, 49, 19, 239, 238, 236],⟨areaIndex (0,1,7),true,(28053/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[2, 200, 19, 20, 7, 218, 31],⟨areaIndex (1,5,7),true,(9443/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[178, 11, 51, 209, 189, 229],⟨areaIndex (0,4,7),false,(278037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[179, 12, 52, 210, 212, 203, 13],⟨areaIndex (3,7,9),true,(33463/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[12, 196, 33, 6, 241, 240, 3],⟨areaIndex (0,1,8),true,(21793/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[13, 197, 34, 7, 52, 37, 55],⟨areaIndex (0,2,8),true,(11637/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[14, 198, 35, 8, 52, 37, 28],⟨areaIndex (0,8,9),true,(219169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[179, 27, 11, 16, 19, 13, 226],⟨areaIndex (1,2,7),true,(9683/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[180, 33, 15, 10, 180],⟨areaIndex (4,8,9),false,(70057/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(70057/125000)⟩, ⟨areaIndex (1,2,7),true,(9683/50000)⟩, ⟨areaIndex (0,8,9),true,(219169/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(11637/50000)⟩, ⟨areaIndex (0,1,8),true,(21793/200000)⟩, ⟨areaIndex (3,7,9),true,(33463/250000)⟩,
   ⟨areaIndex (0,4,7),false,(278037/500000)⟩, ⟨areaIndex (1,5,7),true,(9443/40000)⟩, ⟨areaIndex (0,1,7),true,(28053/250000)⟩,
   ⟨areaIndex (0,7,8),true,(112691/1000000)⟩, ⟨areaIndex (2,3,8),false,(636311/1000000)⟩, ⟨areaIndex (4,5,8),true,(105691/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[0, 198, 13, 38, 56, 3, 45],⟨areaIndex (0,2,7),true,(226921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[1, 199, 14, 39, 55, 36, 45],⟨areaIndex (2,5,7),true,(231027/1000000)⟩⟩,
   .support 61 ⟨areaIndex (1,2,5), areaIndex (1,2,9), areaIndex (1,5,9), (110889/40000)⟩ [17, 191] ⟨areaIndex (1,5,9),true,(85979/250000)⟩, .regular ⟨.polynomial 40,[12, 30],⟨areaIndex (0,2,4),true,(725191/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 202],⟨areaIndex (0,4,9),true,(712541/1000000)⟩⟩, .regular ⟨.polynomial 42,[32, 206],⟨areaIndex (2,4,5),true,(1411/2000)⟩⟩,
   .regular ⟨.polynomial 0,[202, 9, 240],⟨areaIndex (2,4,8),false,(555837/1000000)⟩⟩, .regular ⟨.polynomial 45,[39, 38, 12],⟨areaIndex (0,3,9),true,(429611/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[242, 17, 46],⟨areaIndex (0,4,7),true,(305017/1000000)⟩⟩, .regular ⟨.polynomial 47,[10, 234, 37],⟨areaIndex (1,2,3),true,(385951/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[218, 15, 208],⟨areaIndex (3,8,9),true,(79963/250000)⟩⟩, .regular ⟨.polynomial 49,[22, 49, 212],⟨areaIndex (4,5,7),true,(298017/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(298017/1000000)⟩, ⟨areaIndex (3,8,9),true,(79963/250000)⟩, ⟨areaIndex (1,2,3),true,(385951/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(305017/1000000)⟩, ⟨areaIndex (0,3,9),true,(429611/1000000)⟩, ⟨areaIndex (2,4,8),false,(555837/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(1411/2000)⟩, ⟨areaIndex (0,4,9),true,(712541/1000000)⟩, ⟨areaIndex (0,2,4),true,(725191/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(85979/250000)⟩, ⟨areaIndex (2,5,7),true,(231027/1000000)⟩, ⟨areaIndex (0,2,7),true,(226921/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 50,[50, 25, 210],⟨areaIndex (4,8,9),true,(149901/500000)⟩⟩, .regular ⟨.polynomial 6,[261, 49, 9, 241, 203],⟨areaIndex (0,2,9),true,(98353/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[29, 232, 242, 234, 205],⟨areaIndex (2,5,9),true,(32751/250000)⟩⟩, .regular ⟨.polynomial 52,[251, 35, 249, 9, 211],⟨areaIndex (4,5,8),true,(105859/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 52, 11, 232, 212],⟨areaIndex (4,7,9),true,(54079/500000)⟩⟩, .regular ⟨.polynomial 53,[262, 11, 253, 32, 204],⟨areaIndex (0,2,5),true,(5681/50000)⟩⟩,
   .regular ⟨.polynomial 10,[263, 221, 254, 15, 205],⟨areaIndex (0,5,9),true,(27373/250000)⟩⟩, .regular ⟨.polynomial 62,[34, 3, 243, 54, 204],⟨areaIndex (1,5,8),true,(3139/25000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 218, 3, 221, 200],⟨areaIndex (4,7,8),true,(100157/1000000)⟩⟩, .regular ⟨.polynomial 14,[259, 8, 255, 10, 33],⟨areaIndex (3,4,8),true,(15023/125000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 231, 17, 240, 216],⟨areaIndex (2,4,9),true,(47903/500000)⟩⟩, .regular ⟨.polynomial 19,[21, 257, 224, 19, 50, 259, 29],⟨areaIndex (2,5,8),true,(17759/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(17759/100000)⟩, ⟨areaIndex (2,4,9),true,(47903/500000)⟩, ⟨areaIndex (3,4,8),true,(15023/125000)⟩,
   ⟨areaIndex (4,7,8),true,(100157/1000000)⟩, ⟨areaIndex (1,5,8),true,(3139/25000)⟩, ⟨areaIndex (0,5,9),true,(27373/250000)⟩,
   ⟨areaIndex (0,2,5),true,(5681/50000)⟩, ⟨areaIndex (4,7,9),true,(54079/500000)⟩, ⟨areaIndex (4,5,8),true,(105859/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(32751/250000)⟩, ⟨areaIndex (0,2,9),true,(98353/1000000)⟩, ⟨areaIndex (4,8,9),true,(149901/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 20,[225, 19, 222, 260, 53, 258, 30],⟨areaIndex (5,8,9),true,(161021/1000000)⟩⟩, .regular ⟨.polynomial 63,[49, 51, 234, 33, 20, 250, 219],⟨areaIndex (1,4,7),true,(165169/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[273, 242, 251, 22, 34, 247, 216],⟨areaIndex (0,3,7),true,(124577/1000000)⟩⟩, .regular ⟨.polynomial 55,[36, 4, 225, 23, 29, 243, 20],⟨areaIndex (0,7,9),true,(177429/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[254, 244, 35, 249, 253, 22, 218],⟨areaIndex (3,5,7),true,(4831/25000)⟩⟩, .regular ⟨.polynomial 23,[230, 6, 227, 23, 4, 245, 22],⟨areaIndex (5,7,9),true,(161011/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[54, 243, 239, 29, 22, 246, 222],⟨areaIndex (2,3,7),true,(50771/500000)⟩⟩, .regular ⟨.polynomial 27,[25, 229, 16, 10, 8, 232, 212],⟨areaIndex (2,7,8),true,(26637/250000)⟩⟩,
   .regular ⟨.polynomial 57,[22, 2, 258, 245, 47, 37, 172],⟨areaIndex (1,7,9),true,(11593/62500)⟩⟩, .regular ⟨.polynomial 64,[229, 57, 47],⟨areaIndex (0,2,3),false,(436609/500000)⟩⟩,
   .regular ⟨.polynomial 30,[272, 268, 12],⟨areaIndex (0,3,4),true,(38273/125000)⟩⟩, .regular ⟨.polynomial 31,[269, 44, 14],⟨areaIndex (0,4,7),true,(38231/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(38231/125000)⟩, ⟨areaIndex (0,3,4),true,(38273/125000)⟩, ⟨areaIndex (0,2,3),false,(436609/500000)⟩,
   ⟨areaIndex (1,7,9),true,(11593/62500)⟩, ⟨areaIndex (2,7,8),true,(26637/250000)⟩, ⟨areaIndex (2,3,7),true,(50771/500000)⟩,
   ⟨areaIndex (5,7,9),true,(161011/1000000)⟩, ⟨areaIndex (3,5,7),true,(4831/25000)⟩, ⟨areaIndex (0,7,9),true,(177429/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(124577/1000000)⟩, ⟨areaIndex (1,4,7),true,(165169/1000000)⟩, ⟨areaIndex (5,8,9),true,(161021/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 58,[37, 261, 5],⟨areaIndex (1,2,3),true,(194101/500000)⟩⟩, .regular ⟨.polynomial 32,[38, 11, 253],⟨areaIndex (1,2,4),true,(451829/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[254, 6, 17],⟨areaIndex (2,4,8),true,(59941/200000)⟩⟩, .regular ⟨.polynomial 34,[10, 44, 9],⟨areaIndex (3,5,9),true,(488103/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[24, 19, 241],⟨areaIndex (4,5,7),true,(37377/125000)⟩⟩, .regular ⟨.polynomial 36,[222, 24, 11],⟨areaIndex (4,5,7),false,(553391/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[21, 25, 240],⟨areaIndex (4,8,9),true,(60263/200000)⟩⟩, .regular ⟨.polynomial 38,[6],⟨areaIndex (1,2,5),true,(194101/500000)⟩⟩,
   .regular ⟨.polynomial 60,[38],⟨areaIndex (2,3,4),false,(589/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[241, 261, 9, 44, 40, 22],⟨areaIndex (4,7,9),true,(54203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[242, 7, 280, 49, 32, 238],⟨areaIndex (0,8,9),false,(238849/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[243, 8, 281, 50, 283, 41],⟨areaIndex (4,5,8),true,(106041/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(106041/1000000)⟩, ⟨areaIndex (0,8,9),false,(238849/500000)⟩, ⟨areaIndex (4,7,9),true,(54203/500000)⟩,
   ⟨areaIndex (2,3,4),false,(589/2000)⟩, ⟨areaIndex (1,2,5),true,(194101/500000)⟩, ⟨areaIndex (4,8,9),true,(60263/200000)⟩,
   ⟨areaIndex (4,5,7),false,(553391/1000000)⟩, ⟨areaIndex (4,5,7),true,(37377/125000)⟩, ⟨areaIndex (3,5,9),true,(488103/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(59941/200000)⟩, ⟨areaIndex (1,2,4),true,(451829/1000000)⟩, ⟨areaIndex (1,2,3),true,(194101/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[240, 5, 50, 282, 14, 3, 266],⟨areaIndex (2,3,8),false,(156753/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[240, 18, 274, 50, 53, 52, 287],⟨areaIndex (0,7,8),true,(114061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[190, 21, 48, 19, 298, 297, 295],⟨areaIndex (0,1,7),true,(112931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[2, 259, 19, 20, 7, 277, 31],⟨areaIndex (1,5,7),true,(246167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[237, 11, 50, 268, 248, 288],⟨areaIndex (0,4,7),false,(27387/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[238, 12, 51, 269, 271, 262, 13],⟨areaIndex (3,7,9),true,(3367/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[12, 255, 33, 6, 300, 299, 3],⟨areaIndex (0,1,8),true,(21851/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[13, 256, 34, 7, 51, 37, 54],⟨areaIndex (0,2,8),true,(59527/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[14, 257, 35, 8, 51, 37, 28],⟨areaIndex (0,8,9),true,(44771/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[238, 27, 11, 16, 19, 13, 285],⟨areaIndex (1,2,7),true,(202143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[239, 33, 15, 10, 239],⟨areaIndex (4,8,9),false,(277749/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[0, 257, 13, 38, 55, 3, 45],⟨areaIndex (0,2,7),true,(230569/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(230569/1000000)⟩, ⟨areaIndex (4,8,9),false,(277749/500000)⟩, ⟨areaIndex (1,2,7),true,(202143/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(44771/200000)⟩, ⟨areaIndex (0,2,8),true,(59527/250000)⟩, ⟨areaIndex (0,1,8),true,(21851/200000)⟩,
   ⟨areaIndex (3,7,9),true,(3367/25000)⟩, ⟨areaIndex (0,4,7),false,(27387/50000)⟩, ⟨areaIndex (1,5,7),true,(246167/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(112931/1000000)⟩, ⟨areaIndex (0,7,8),true,(114061/1000000)⟩, ⟨areaIndex (2,3,8),false,(156753/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[1, 258, 14, 39, 54, 36, 45],⟨areaIndex (2,5,7),true,(9451/40000)⟩⟩, .support 61 ⟨areaIndex (1,2,5), areaIndex (1,2,9), areaIndex (1,5,9), (110889/40000)⟩ [17, 250] ⟨areaIndex (1,5,9),true,(179667/500000)⟩,
   .regular ⟨.polynomial 40,[12, 30],⟨areaIndex (0,2,4),true,(727459/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 261],⟨areaIndex (0,4,9),true,(713911/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[32, 265],⟨areaIndex (2,4,5),true,(353199/500000)⟩⟩, .regular ⟨.polynomial 0,[261, 9, 299],⟨areaIndex (2,4,8),false,(550469/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[39, 38, 12],⟨areaIndex (0,3,9),true,(218343/500000)⟩⟩, .regular ⟨.polynomial 46,[301, 17, 46],⟨areaIndex (0,4,7),true,(153609/500000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 293, 37],⟨areaIndex (1,2,3),true,(79337/200000)⟩⟩, .regular ⟨.polynomial 48,[277, 15, 267],⟨areaIndex (3,8,9),true,(8017/25000)⟩⟩,
   .regular ⟨.polynomial 49,[22, 49, 271],⟨areaIndex (4,5,7),true,(149599/500000)⟩⟩, .regular ⟨.polynomial 50,[50, 25, 269],⟨areaIndex (4,8,9),true,(301563/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(301563/1000000)⟩, ⟨areaIndex (4,5,7),true,(149599/500000)⟩, ⟨areaIndex (3,8,9),true,(8017/25000)⟩,
   ⟨areaIndex (1,2,3),true,(79337/200000)⟩, ⟨areaIndex (0,4,7),true,(153609/500000)⟩, ⟨areaIndex (0,3,9),true,(218343/500000)⟩,
   ⟨areaIndex (2,4,8),false,(550469/1000000)⟩, ⟨areaIndex (2,4,5),true,(353199/500000)⟩, ⟨areaIndex (0,4,9),true,(713911/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(727459/1000000)⟩, ⟨areaIndex (1,5,9),true,(179667/500000)⟩, ⟨areaIndex (2,5,7),true,(9451/40000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 6,[320, 49, 9, 300, 262],⟨areaIndex (0,2,9),true,(98679/1000000)⟩⟩, .regular ⟨.polynomial 51,[29, 291, 301, 293, 264],⟨areaIndex (2,5,9),true,(33309/250000)⟩⟩,
   .regular ⟨.polynomial 52,[310, 35, 308, 9, 270],⟨areaIndex (4,5,8),true,(13267/125000)⟩⟩, .regular ⟨.polynomial 8,[7, 52, 11, 291, 271],⟨areaIndex (4,7,9),true,(108699/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[321, 11, 312, 32, 263],⟨areaIndex (0,2,5),true,(7217/62500)⟩⟩, .regular ⟨.polynomial 10,[322, 280, 313, 15, 264],⟨areaIndex (0,5,9),true,(111119/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[34, 3, 302, 54, 263],⟨areaIndex (1,5,8),true,(16309/125000)⟩⟩, .regular ⟨.polynomial 13,[8, 277, 3, 280, 259],⟨areaIndex (4,7,8),true,(50291/500000)⟩⟩,
   .regular ⟨.polynomial 14,[318, 8, 314, 10, 33],⟨areaIndex (3,4,8),true,(6057/50000)⟩⟩, .regular ⟨.polynomial 15,[8, 290, 17, 299, 275],⟨areaIndex (2,4,9),true,(96007/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[21, 316, 283, 19, 50, 318, 29],⟨areaIndex (2,5,8),true,(181721/1000000)⟩⟩, .regular ⟨.polynomial 20,[284, 19, 281, 319, 53, 317, 30],⟨areaIndex (5,8,9),true,(82171/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(82171/500000)⟩, ⟨areaIndex (2,5,8),true,(181721/1000000)⟩, ⟨areaIndex (2,4,9),true,(96007/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(6057/50000)⟩, ⟨areaIndex (4,7,8),true,(50291/500000)⟩, ⟨areaIndex (1,5,8),true,(16309/125000)⟩,
   ⟨areaIndex (0,5,9),true,(111119/1000000)⟩, ⟨areaIndex (0,2,5),true,(7217/62500)⟩, ⟨areaIndex (4,7,9),true,(108699/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(13267/125000)⟩, ⟨areaIndex (2,5,9),true,(33309/250000)⟩, ⟨areaIndex (0,2,9),true,(98679/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 54,[2, 329, 20, 40, 11, 308, 280],⟨areaIndex (1,5,9),true,(185513/500000)⟩⟩, .regular ⟨.polynomial 63,[50, 52, 294, 34, 21, 310, 279],⟨areaIndex (1,4,7),true,(169843/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[333, 302, 311, 23, 35, 307, 276],⟨areaIndex (0,3,7),true,(124959/1000000)⟩⟩, .regular ⟨.polynomial 55,[37, 5, 285, 24, 30, 303, 21],⟨areaIndex (0,7,9),true,(90307/500000)⟩⟩,
   .regular ⟨.polynomial 22,[314, 304, 36, 309, 313, 23, 278],⟨areaIndex (3,5,7),true,(24361/125000)⟩⟩, .regular ⟨.polynomial 23,[290, 7, 287, 24, 5, 305, 23],⟨areaIndex (5,7,9),true,(2552/15625)⟩⟩,
   .regular ⟨.polynomial 56,[55, 303, 299, 30, 23, 306, 282],⟨areaIndex (2,3,7),true,(51429/500000)⟩⟩, .regular ⟨.polynomial 27,[26, 289, 17, 11, 9, 292, 272],⟨areaIndex (2,7,8),true,(107013/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[23, 2, 318, 305, 48, 38, 232],⟨areaIndex (1,7,9),true,(191219/1000000)⟩⟩, .regular ⟨.polynomial 64,[289, 58, 48],⟨areaIndex (0,2,3),false,(869893/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[332, 328, 13],⟨areaIndex (0,3,4),true,(15357/50000)⟩⟩, .regular ⟨.polynomial 31,[329, 45, 15],⟨areaIndex (0,4,7),true,(307643/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(307643/1000000)⟩, ⟨areaIndex (0,3,4),true,(15357/50000)⟩, ⟨areaIndex (0,2,3),false,(869893/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(191219/1000000)⟩, ⟨areaIndex (2,7,8),true,(107013/1000000)⟩, ⟨areaIndex (2,3,7),true,(51429/500000)⟩,
   ⟨areaIndex (5,7,9),true,(2552/15625)⟩, ⟨areaIndex (3,5,7),true,(24361/125000)⟩, ⟨areaIndex (0,7,9),true,(90307/500000)⟩,
   ⟨areaIndex (0,3,7),true,(124959/1000000)⟩, ⟨areaIndex (1,4,7),true,(169843/1000000)⟩, ⟨areaIndex (1,5,9),true,(185513/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 58,[38, 321, 5],⟨areaIndex (1,2,3),true,(398001/1000000)⟩⟩, .regular ⟨.polynomial 32,[39, 11, 313],⟨areaIndex (1,2,4),true,(232493/500000)⟩⟩,
   .regular ⟨.polynomial 33,[314, 6, 18],⟨areaIndex (2,4,8),true,(60119/200000)⟩⟩, .regular ⟨.polynomial 34,[10, 45, 9],⟨areaIndex (3,5,9),true,(15403/31250)⟩⟩,
   .regular ⟨.polynomial 35,[25, 20, 301],⟨areaIndex (4,5,7),true,(149859/500000)⟩⟩, .regular ⟨.polynomial 36,[282, 25, 11],⟨areaIndex (4,5,7),false,(550533/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[22, 26, 300],⟨areaIndex (4,8,9),true,(302281/1000000)⟩⟩, .regular ⟨.polynomial 38,[6],⟨areaIndex (1,2,5),true,(398001/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[39],⟨areaIndex (2,3,4),false,(146801/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[301, 321, 9, 45, 41, 23],⟨areaIndex (4,7,9),true,(21763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[302, 7, 340, 50, 33, 298],⟨areaIndex (0,8,9),false,(19071/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[303, 8, 341, 51, 343, 42],⟨areaIndex (4,5,8),true,(10623/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(10623/100000)⟩, ⟨areaIndex (0,8,9),false,(19071/40000)⟩, ⟨areaIndex (4,7,9),true,(21763/200000)⟩,
   ⟨areaIndex (2,3,4),false,(146801/500000)⟩, ⟨areaIndex (1,2,5),true,(398001/1000000)⟩, ⟨areaIndex (4,8,9),true,(302281/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(550533/1000000)⟩, ⟨areaIndex (4,5,7),true,(149859/500000)⟩, ⟨areaIndex (3,5,9),true,(15403/31250)⟩,
   ⟨areaIndex (2,4,8),true,(60119/200000)⟩, ⟨areaIndex (1,2,4),true,(232493/500000)⟩, ⟨areaIndex (1,2,3),true,(398001/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[300, 5, 51, 342, 14, 3, 326],⟨areaIndex (2,3,8),false,(24863/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[300, 18, 334, 51, 54, 53, 347],⟨areaIndex (0,7,8),true,(57427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[250, 21, 49, 19, 358, 357, 355],⟨areaIndex (0,1,7),true,(14173/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[2, 319, 19, 20, 7, 337, 32],⟨areaIndex (1,5,7),true,(252379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[297, 11, 51, 328, 308, 348],⟨areaIndex (0,4,7),false,(135623/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[298, 12, 52, 329, 331, 322, 13],⟨areaIndex (3,7,9),true,(67593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[12, 315, 34, 6, 360, 359, 3],⟨areaIndex (0,1,8),true,(109433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[13, 316, 35, 7, 52, 38, 55],⟨areaIndex (0,2,8),true,(120531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[14, 317, 36, 8, 52, 38, 28],⟨areaIndex (0,8,9),true,(56589/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[298, 27, 11, 16, 19, 13, 345],⟨areaIndex (1,2,7),true,(207209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[299, 34, 15, 10, 299],⟨areaIndex (4,8,9),false,(137997/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[0, 317, 13, 39, 56, 3, 46],⟨areaIndex (0,2,7),true,(46537/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(46537/200000)⟩, ⟨areaIndex (4,8,9),false,(137997/250000)⟩, ⟨areaIndex (1,2,7),true,(207209/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(56589/250000)⟩, ⟨areaIndex (0,2,8),true,(120531/500000)⟩, ⟨areaIndex (0,1,8),true,(109433/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(67593/500000)⟩, ⟨areaIndex (0,4,7),false,(135623/250000)⟩, ⟨areaIndex (1,5,7),true,(252379/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(14173/125000)⟩, ⟨areaIndex (0,7,8),true,(57427/500000)⟩, ⟨areaIndex (2,3,8),false,(24863/40000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[1, 318, 14, 40, 55, 37, 46],⟨areaIndex (2,5,7),true,(239361/1000000)⟩⟩, .regular ⟨.polynomial 40,[11, 29],⟨areaIndex (0,2,4),true,(728717/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 320],⟨areaIndex (0,4,9),true,(44669/62500)⟩⟩, .regular ⟨.polynomial 42,[31, 324],⟨areaIndex (2,4,5),true,(706863/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[320, 8, 358],⟨areaIndex (2,4,8),false,(109503/200000)⟩⟩, .regular ⟨.polynomial 45,[38, 37, 11],⟨areaIndex (0,3,9),true,(440759/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[360, 16, 46],⟨areaIndex (0,4,7),true,(77109/250000)⟩⟩, .regular ⟨.polynomial 47,[9, 352, 36],⟨areaIndex (1,2,3),true,(403067/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[336, 14, 326],⟨areaIndex (3,8,9),true,(160593/500000)⟩⟩, .regular ⟨.polynomial 49,[21, 49, 330],⟨areaIndex (4,5,7),true,(74953/250000)⟩⟩,
   .regular ⟨.polynomial 50,[50, 24, 328],⟨areaIndex (4,8,9),true,(302397/1000000)⟩⟩, .regular ⟨.polynomial 6,[379, 49, 9, 359, 321],⟨areaIndex (0,2,9),true,(49427/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(49427/500000)⟩, ⟨areaIndex (4,8,9),true,(302397/1000000)⟩, ⟨areaIndex (4,5,7),true,(74953/250000)⟩,
   ⟨areaIndex (3,8,9),true,(160593/500000)⟩, ⟨areaIndex (1,2,3),true,(403067/1000000)⟩, ⟨areaIndex (0,4,7),true,(77109/250000)⟩,
   ⟨areaIndex (0,3,9),true,(440759/1000000)⟩, ⟨areaIndex (2,4,8),false,(109503/200000)⟩, ⟨areaIndex (2,4,5),true,(706863/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(44669/62500)⟩, ⟨areaIndex (0,2,4),true,(728717/1000000)⟩, ⟨areaIndex (2,5,7),true,(239361/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 51,[28, 350, 360, 352, 323],⟨areaIndex (2,5,9),true,(2691/20000)⟩⟩, .regular ⟨.polynomial 52,[369, 34, 367, 9, 329],⟨areaIndex (4,5,8),true,(106279/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 52, 11, 350, 330],⟨areaIndex (4,7,9),true,(21797/200000)⟩⟩, .regular ⟨.polynomial 53,[380, 11, 371, 31, 322],⟨areaIndex (0,2,5),true,(23311/200000)⟩⟩,
   .regular ⟨.polynomial 10,[381, 339, 372, 51, 323],⟨areaIndex (0,5,9),true,(3511/31250)⟩⟩, .regular ⟨.polynomial 62,[33, 3, 361, 54, 322],⟨areaIndex (1,5,8),true,(4177/31250)⟩⟩,
   .regular ⟨.polynomial 13,[8, 336, 3, 339, 318],⟨areaIndex (4,7,8),true,(25201/250000)⟩⟩, .regular ⟨.polynomial 14,[377, 8, 373, 10, 32],⟨areaIndex (3,4,8),true,(30409/250000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 349, 17, 358, 334],⟨areaIndex (2,4,9),true,(96121/1000000)⟩⟩, .regular ⟨.polynomial 19,[20, 375, 342, 19, 49, 377, 28],⟨areaIndex (2,5,8),true,(11519/62500)⟩⟩,
   .regular ⟨.polynomial 20,[343, 19, 340, 378, 52, 376, 29],⟨areaIndex (5,8,9),true,(33293/200000)⟩⟩, .regular ⟨.polynomial 54,[2, 388, 20, 39, 11, 367, 339],⟨areaIndex (1,5,9),true,(189707/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(189707/500000)⟩, ⟨areaIndex (5,8,9),true,(33293/200000)⟩, ⟨areaIndex (2,5,8),true,(11519/62500)⟩,
   ⟨areaIndex (2,4,9),true,(96121/1000000)⟩, ⟨areaIndex (3,4,8),true,(30409/250000)⟩, ⟨areaIndex (4,7,8),true,(25201/250000)⟩,
   ⟨areaIndex (1,5,8),true,(4177/31250)⟩, ⟨areaIndex (0,5,9),true,(3511/31250)⟩, ⟨areaIndex (0,2,5),true,(23311/200000)⟩,
   ⟨areaIndex (4,7,9),true,(21797/200000)⟩, ⟨areaIndex (4,5,8),true,(106279/1000000)⟩, ⟨areaIndex (2,5,9),true,(2691/20000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 63,[49, 51, 353, 33, 21, 369, 338],⟨areaIndex (1,4,7),true,(172451/1000000)⟩⟩, .regular ⟨.polynomial 21,[392, 361, 370, 23, 34, 366, 335],⟨areaIndex (0,3,7),true,(125179/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[36, 5, 344, 24, 29, 362, 21],⟨areaIndex (0,7,9),true,(18239/100000)⟩⟩, .regular ⟨.polynomial 22,[373, 363, 35, 368, 372, 23, 337],⟨areaIndex (3,5,7),true,(48973/250000)⟩⟩,
   .regular ⟨.polynomial 23,[349, 7, 346, 24, 5, 364, 23],⟨areaIndex (5,7,9),true,(164669/1000000)⟩⟩, .regular ⟨.polynomial 56,[54, 362, 358, 29, 23, 365, 341],⟨areaIndex (2,3,7),true,(103613/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[26, 348, 17, 11, 9, 351, 331],⟨areaIndex (2,7,8),true,(4291/40000)⟩⟩, .regular ⟨.polynomial 57,[23, 2, 377, 364, 47, 37, 291],⟨areaIndex (1,7,9),true,(97321/500000)⟩⟩,
   .regular ⟨.polynomial 64,[348, 57, 47],⟨areaIndex (0,2,3),false,(868039/1000000)⟩⟩, .regular ⟨.polynomial 30,[391, 387, 13],⟨areaIndex (0,3,4),true,(76909/250000)⟩⟩,
   .regular ⟨.polynomial 31,[388, 44, 15],⟨areaIndex (0,4,7),true,(154329/500000)⟩⟩, .regular ⟨.polynomial 58,[37, 380, 5],⟨areaIndex (1,2,3),true,(201911/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(201911/500000)⟩, ⟨areaIndex (0,4,7),true,(154329/500000)⟩, ⟨areaIndex (0,3,4),true,(76909/250000)⟩,
   ⟨areaIndex (0,2,3),false,(868039/1000000)⟩, ⟨areaIndex (1,7,9),true,(97321/500000)⟩, ⟨areaIndex (2,7,8),true,(4291/40000)⟩,
   ⟨areaIndex (2,3,7),true,(103613/1000000)⟩, ⟨areaIndex (5,7,9),true,(164669/1000000)⟩, ⟨areaIndex (3,5,7),true,(48973/250000)⟩,
   ⟨areaIndex (0,7,9),true,(18239/100000)⟩, ⟨areaIndex (0,3,7),true,(125179/1000000)⟩, ⟨areaIndex (1,4,7),true,(172451/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 32,[38, 11, 372],⟨areaIndex (1,2,4),true,(23633/50000)⟩⟩, .regular ⟨.polynomial 33,[373, 6, 18],⟨areaIndex (2,4,8),true,(301079/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 44, 9],⟨areaIndex (3,5,9),true,(495747/1000000)⟩⟩, .regular ⟨.polynomial 35,[25, 20, 360],⟨areaIndex (4,5,7),true,(300083/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[341, 25, 11],⟨areaIndex (4,5,7),false,(274453/500000)⟩⟩, .regular ⟨.polynomial 37,[22, 26, 359],⟨areaIndex (4,8,9),true,(302789/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (1,2,5),true,(201911/500000)⟩⟩, .regular ⟨.polynomial 60,[39],⟨areaIndex (2,3,4),false,(293137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[360, 380, 9, 44, 41, 23],⟨areaIndex (4,7,9),true,(2181/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[361, 7, 399, 49, 33, 357],⟨areaIndex (0,8,9),false,(238137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[362, 8, 400, 50, 402, 42],⟨areaIndex (4,5,8),true,(10633/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[359, 5, 50, 401, 14, 3, 385],⟨areaIndex (2,3,8),false,(154659/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(154659/250000)⟩, ⟨areaIndex (4,5,8),true,(10633/100000)⟩, ⟨areaIndex (0,8,9),false,(238137/500000)⟩,
   ⟨areaIndex (4,7,9),true,(2181/20000)⟩, ⟨areaIndex (2,3,4),false,(293137/1000000)⟩, ⟨areaIndex (1,2,5),true,(201911/500000)⟩,
   ⟨areaIndex (4,8,9),true,(302789/1000000)⟩, ⟨areaIndex (4,5,7),false,(274453/500000)⟩, ⟨areaIndex (4,5,7),true,(300083/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(495747/1000000)⟩, ⟨areaIndex (2,4,8),true,(301079/1000000)⟩, ⟨areaIndex (1,2,4),true,(23633/50000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[359, 18, 393, 50, 53, 52, 406],⟨areaIndex (0,7,8),true,(57647/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[309, 21, 48, 19, 417, 416, 414],⟨areaIndex (0,1,7),true,(2273/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[2, 378, 19, 20, 7, 396, 32],⟨areaIndex (1,5,7),true,(256193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[356, 11, 50, 387, 367, 407],⟨areaIndex (0,4,7),false,(269703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[357, 12, 51, 388, 390, 381, 13],⟨areaIndex (3,7,9),true,(67743/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[12, 374, 34, 6, 419, 418, 3],⟨areaIndex (0,1,8),true,(109537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[13, 375, 35, 7, 52, 38, 54],⟨areaIndex (0,2,8),true,(15173/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[14, 376, 36, 8, 52, 38, 28],⟨areaIndex (0,8,9),true,(113987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[357, 27, 11, 16, 19, 13, 404],⟨areaIndex (1,2,7),true,(210211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[358, 34, 15, 10, 358],⟨areaIndex (4,8,9),false,(109953/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[0, 376, 13, 39, 56, 3, 46],⟨areaIndex (0,2,7),true,(4679/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[1, 377, 14, 40, 55, 37, 46],⟨areaIndex (2,5,7),true,(241233/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(241233/1000000)⟩, ⟨areaIndex (0,2,7),true,(4679/20000)⟩, ⟨areaIndex (4,8,9),false,(109953/200000)⟩,
   ⟨areaIndex (1,2,7),true,(210211/1000000)⟩, ⟨areaIndex (0,8,9),true,(113987/500000)⟩, ⟨areaIndex (0,2,8),true,(15173/62500)⟩,
   ⟨areaIndex (0,1,8),true,(109537/1000000)⟩, ⟨areaIndex (3,7,9),true,(67743/500000)⟩, ⟨areaIndex (0,4,7),false,(269703/500000)⟩,
   ⟨areaIndex (1,5,7),true,(256193/1000000)⟩, ⟨areaIndex (0,1,7),true,(2273/20000)⟩, ⟨areaIndex (0,7,8),true,(57647/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 40,[11, 29],⟨areaIndex (0,2,4),true,(729419/1000000)⟩⟩, .regular ⟨.polynomial 41,[12, 379],⟨areaIndex (0,4,9),true,(89393/125000)⟩⟩,
   .regular ⟨.polynomial 42,[31, 383],⟨areaIndex (2,4,5),true,(5657/8000)⟩⟩, .regular ⟨.polynomial 0,[379, 8, 417],⟨areaIndex (2,4,8),false,(545809/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[38, 37, 11],⟨areaIndex (0,3,9),true,(88611/200000)⟩⟩, .regular ⟨.polynomial 46,[419, 16, 46],⟨areaIndex (0,4,7),true,(154549/500000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 411, 36],⟨areaIndex (1,2,3),true,(50853/125000)⟩⟩, .regular ⟨.polynomial 65,[372, 403, 7],⟨areaIndex (4,5,7),false,(34209/62500)⟩⟩,
   .regular ⟨.polynomial 48,[396, 15, 386],⟨areaIndex (3,8,9),true,(160743/500000)⟩⟩, .regular ⟨.polynomial 49,[22, 50, 390],⟨areaIndex (4,5,7),true,(150067/500000)⟩⟩,
   .regular ⟨.polynomial 50,[51, 25, 388],⟨areaIndex (4,8,9),true,(151427/500000)⟩⟩, .regular ⟨.polynomial 6,[439, 50, 10, 419, 381],⟨areaIndex (0,2,9),true,(12369/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(12369/125000)⟩, ⟨areaIndex (4,8,9),true,(151427/500000)⟩, ⟨areaIndex (4,5,7),true,(150067/500000)⟩,
   ⟨areaIndex (3,8,9),true,(160743/500000)⟩, ⟨areaIndex (4,5,7),false,(34209/62500)⟩, ⟨areaIndex (1,2,3),true,(50853/125000)⟩,
   ⟨areaIndex (0,4,7),true,(154549/500000)⟩, ⟨areaIndex (0,3,9),true,(88611/200000)⟩, ⟨areaIndex (2,4,8),false,(545809/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(5657/8000)⟩, ⟨areaIndex (0,4,9),true,(89393/125000)⟩, ⟨areaIndex (0,2,4),true,(729419/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 51,[29, 410, 420, 412, 383],⟨areaIndex (2,5,9),true,(13533/100000)⟩⟩, .regular ⟨.polynomial 52,[429, 35, 427, 10, 389],⟨areaIndex (4,5,8),true,(53179/500000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 53, 12, 410, 390],⟨areaIndex (4,7,9),true,(13643/125000)⟩⟩, .regular ⟨.polynomial 53,[440, 12, 431, 32, 382],⟨areaIndex (0,2,5),true,(29299/250000)⟩⟩,
   .regular ⟨.polynomial 10,[441, 399, 432, 52, 383],⟨areaIndex (0,5,9),true,(113237/1000000)⟩⟩, .regular ⟨.polynomial 62,[34, 3, 421, 55, 382],⟨areaIndex (1,5,8),true,(6781/50000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 396, 3, 399, 378],⟨areaIndex (4,7,8),true,(50461/500000)⟩⟩, .regular ⟨.polynomial 14,[437, 8, 433, 10, 33],⟨areaIndex (3,4,8),true,(15239/125000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 409, 18, 418, 394],⟨areaIndex (2,4,9),true,(19237/200000)⟩⟩, .regular ⟨.polynomial 19,[21, 435, 402, 20, 50, 437, 29],⟨areaIndex (2,5,8),true,(185847/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[403, 20, 400, 438, 53, 436, 30],⟨areaIndex (5,8,9),true,(41931/250000)⟩⟩, .regular ⟨.polynomial 63,[49, 51, 412, 33, 21, 428, 397],⟨areaIndex (1,4,7),true,(173993/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(173993/1000000)⟩, ⟨areaIndex (5,8,9),true,(41931/250000)⟩, ⟨areaIndex (2,5,8),true,(185847/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(19237/200000)⟩, ⟨areaIndex (3,4,8),true,(15239/125000)⟩, ⟨areaIndex (4,7,8),true,(50461/500000)⟩,
   ⟨areaIndex (1,5,8),true,(6781/50000)⟩, ⟨areaIndex (0,5,9),true,(113237/1000000)⟩, ⟨areaIndex (0,2,5),true,(29299/250000)⟩,
   ⟨areaIndex (4,7,9),true,(13643/125000)⟩, ⟨areaIndex (4,5,8),true,(53179/500000)⟩, ⟨areaIndex (2,5,9),true,(13533/100000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 21,[451, 420, 429, 23, 34, 425, 394],⟨areaIndex (0,3,7),true,(15663/125000)⟩⟩, .regular ⟨.polynomial 55,[36, 4, 403, 24, 29, 421, 21],⟨areaIndex (0,7,9),true,(183447/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[432, 422, 35, 427, 431, 23, 396],⟨areaIndex (3,5,7),true,(39301/200000)⟩⟩, .regular ⟨.polynomial 23,[408, 6, 405, 24, 4, 423, 23],⟨areaIndex (5,7,9),true,(165453/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[54, 421, 417, 29, 23, 424, 400],⟨areaIndex (2,3,7),true,(52021/500000)⟩⟩, .regular ⟨.polynomial 27,[26, 407, 16, 10, 8, 410, 390],⟨areaIndex (2,7,8),true,(107427/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[23, 2, 436, 423, 47, 37, 350],⟨areaIndex (1,7,9),true,(196677/1000000)⟩⟩, .regular ⟨.polynomial 64,[407, 57, 47],⟨areaIndex (0,2,3),false,(433539/500000)⟩⟩,
   .regular ⟨.polynomial 30,[450, 446, 12],⟨areaIndex (0,3,4),true,(38489/125000)⟩⟩, .regular ⟨.polynomial 31,[447, 44, 14],⟨areaIndex (0,4,7),true,(9663/31250)⟩⟩,
   .regular ⟨.polynomial 58,[37, 439, 5],⟨areaIndex (1,2,3),true,(407253/1000000)⟩⟩, .regular ⟨.polynomial 32,[38, 11, 431],⟨areaIndex (1,2,4),true,(119301/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(119301/250000)⟩, ⟨areaIndex (1,2,3),true,(407253/1000000)⟩, ⟨areaIndex (0,4,7),true,(9663/31250)⟩,
   ⟨areaIndex (0,3,4),true,(38489/125000)⟩, ⟨areaIndex (0,2,3),false,(433539/500000)⟩, ⟨areaIndex (1,7,9),true,(196677/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(107427/1000000)⟩, ⟨areaIndex (2,3,7),true,(52021/500000)⟩, ⟨areaIndex (5,7,9),true,(165453/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(39301/200000)⟩, ⟨areaIndex (0,7,9),true,(183447/1000000)⟩, ⟨areaIndex (0,3,7),true,(15663/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 33,[432, 6, 17],⟨areaIndex (2,4,8),true,(301349/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 44, 9],⟨areaIndex (3,5,9),true,(124361/250000)⟩⟩,
   .regular ⟨.polynomial 35,[24, 19, 419],⟨areaIndex (4,5,7),true,(7507/25000)⟩⟩, .regular ⟨.polynomial 37,[20, 24, 417],⟨areaIndex (4,8,9),true,(151533/500000)⟩⟩,
   .regular ⟨.polynomial 38,[5],⟨areaIndex (1,2,5),true,(407253/1000000)⟩⟩, .regular ⟨.polynomial 60,[38],⟨areaIndex (2,3,4),false,(2343/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[418, 438, 8, 43, 40, 21],⟨areaIndex (4,7,9),true,(109179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[419, 6, 457, 48, 31, 415],⟨areaIndex (0,8,9),false,(237997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[420, 7, 458, 49, 460, 41],⟨areaIndex (4,5,8),true,(53193/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[417, 5, 49, 459, 13, 3, 443],⟨areaIndex (2,3,8),false,(616901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[417, 17, 451, 49, 52, 51, 464],⟨areaIndex (0,7,8),true,(28887/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[367, 20, 47, 18, 475, 474, 472],⟨areaIndex (0,1,7),true,(28453/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(28453/250000)⟩, ⟨areaIndex (0,7,8),true,(28887/250000)⟩, ⟨areaIndex (2,3,8),false,(616901/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(53193/500000)⟩, ⟨areaIndex (0,8,9),false,(237997/500000)⟩, ⟨areaIndex (4,7,9),true,(109179/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(2343/8000)⟩, ⟨areaIndex (1,2,5),true,(407253/1000000)⟩, ⟨areaIndex (4,8,9),true,(151533/500000)⟩,
   ⟨areaIndex (4,5,7),true,(7507/25000)⟩, ⟨areaIndex (3,5,9),true,(124361/250000)⟩, ⟨areaIndex (2,4,8),true,(301349/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[2, 436, 18, 19, 7, 454, 30],⟨areaIndex (1,5,7),true,(64623/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[414, 10, 49, 445, 425, 465],⟨areaIndex (0,4,7),false,(268767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[415, 11, 50, 446, 448, 439, 12],⟨areaIndex (3,7,9),true,(27133/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[43, 432, 32, 6, 477, 476, 3],⟨areaIndex (0,1,8),true,(54809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[44, 433, 33, 7, 51, 36, 53],⟨areaIndex (0,2,8),true,(30489/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[45, 434, 34, 8, 51, 36, 27],⟨areaIndex (0,8,9),true,(114577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[415, 26, 11, 15, 18, 13, 462],⟨areaIndex (1,2,7),true,(211991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[416, 32, 15, 10, 416],⟨areaIndex (4,8,9),false,(10969/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[0, 434, 13, 37, 55, 3, 44],⟨areaIndex (0,2,7),true,(58679/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[1, 435, 14, 38, 54, 35, 44],⟨areaIndex (2,5,7),true,(30293/125000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 28],⟨areaIndex (0,2,4),true,(29193/40000)⟩⟩, .regular ⟨.polynomial 41,[12, 437],⟨areaIndex (0,4,9),true,(357699/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(357699/500000)⟩, ⟨areaIndex (0,2,4),true,(29193/40000)⟩, ⟨areaIndex (2,5,7),true,(30293/125000)⟩,
   ⟨areaIndex (0,2,7),true,(58679/250000)⟩, ⟨areaIndex (4,8,9),false,(10969/20000)⟩, ⟨areaIndex (1,2,7),true,(211991/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(114577/500000)⟩, ⟨areaIndex (0,2,8),true,(30489/125000)⟩, ⟨areaIndex (0,1,8),true,(54809/500000)⟩,
   ⟨areaIndex (3,7,9),true,(27133/200000)⟩, ⟨areaIndex (0,4,7),false,(268767/500000)⟩, ⟨areaIndex (1,5,7),true,(64623/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 42,[30, 441],⟨areaIndex (2,4,5),true,(707277/1000000)⟩⟩, .regular ⟨.polynomial 0,[437, 8, 475],⟨areaIndex (2,4,8),false,(108933/200000)⟩⟩,
   .regular ⟨.polynomial 45,[37, 36, 11],⟨areaIndex (0,3,9),true,(6944/15625)⟩⟩, .regular ⟨.polynomial 46,[477, 16, 44],⟨areaIndex (0,4,7),true,(30947/100000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 469, 35],⟨areaIndex (1,2,3),true,(409033/1000000)⟩⟩, .regular ⟨.polynomial 65,[430, 461, 7],⟨areaIndex (4,5,7),false,(546233/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[454, 15, 444],⟨areaIndex (3,8,9),true,(64333/200000)⟩⟩, .regular ⟨.polynomial 49,[22, 48, 448],⟨areaIndex (4,5,7),true,(75077/250000)⟩⟩,
   .regular ⟨.polynomial 50,[49, 25, 446],⟨areaIndex (4,8,9),true,(303101/1000000)⟩⟩, .regular ⟨.polynomial 6,[497, 48, 10, 477, 439],⟨areaIndex (0,2,9),true,(1547/15625)⟩⟩,
   .regular ⟨.polynomial 51,[29, 468, 478, 470, 441],⟨areaIndex (2,5,9),true,(135789/1000000)⟩⟩, .regular ⟨.polynomial 52,[487, 34, 485, 10, 447],⟨areaIndex (4,5,8),true,(53201/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(53201/500000)⟩, ⟨areaIndex (2,5,9),true,(135789/1000000)⟩, ⟨areaIndex (0,2,9),true,(1547/15625)⟩,
   ⟨areaIndex (4,8,9),true,(303101/1000000)⟩, ⟨areaIndex (4,5,7),true,(75077/250000)⟩, ⟨areaIndex (3,8,9),true,(64333/200000)⟩,
   ⟨areaIndex (4,5,7),false,(546233/1000000)⟩, ⟨areaIndex (1,2,3),true,(409033/1000000)⟩, ⟨areaIndex (0,4,7),true,(30947/100000)⟩,
   ⟨areaIndex (0,3,9),true,(6944/15625)⟩, ⟨areaIndex (2,4,8),false,(108933/200000)⟩, ⟨areaIndex (2,4,5),true,(707277/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 8,[8, 51, 12, 468, 448],⟨areaIndex (4,7,9),true,(54617/500000)⟩⟩, .regular ⟨.polynomial 53,[498, 12, 489, 32, 440],⟨areaIndex (0,2,5),true,(58787/500000)⟩⟩,
   .regular ⟨.polynomial 62,[33, 2, 478, 52, 439],⟨areaIndex (1,5,8),true,(68391/500000)⟩⟩, .regular ⟨.polynomial 13,[7, 453, 2, 456, 435],⟨areaIndex (4,7,8),true,(100987/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[494, 7, 490, 9, 32],⟨areaIndex (3,4,8),true,(122067/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 466, 17, 475, 451],⟨areaIndex (2,4,9),true,(96221/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 492, 459, 19, 48, 494, 28],⟨areaIndex (2,5,8),true,(186783/1000000)⟩⟩, .regular ⟨.polynomial 20,[460, 19, 457, 495, 51, 493, 29],⟨areaIndex (5,8,9),true,(21061/125000)⟩⟩,
   .regular ⟨.polynomial 63,[47, 49, 469, 32, 20, 485, 454],⟨areaIndex (1,4,7),true,(87453/500000)⟩⟩, .regular ⟨.polynomial 21,[508, 477, 486, 22, 33, 482, 451],⟨areaIndex (0,3,7),true,(125377/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[35, 4, 460, 23, 28, 478, 20],⟨areaIndex (0,7,9),true,(36831/200000)⟩⟩, .regular ⟨.polynomial 22,[489, 479, 34, 484, 488, 22, 453],⟨areaIndex (3,5,7),true,(63/320)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(63/320)⟩, ⟨areaIndex (0,7,9),true,(36831/200000)⟩, ⟨areaIndex (0,3,7),true,(125377/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(87453/500000)⟩, ⟨areaIndex (5,8,9),true,(21061/125000)⟩, ⟨areaIndex (2,5,8),true,(186783/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(96221/1000000)⟩, ⟨areaIndex (3,4,8),true,(122067/1000000)⟩, ⟨areaIndex (4,7,8),true,(100987/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(68391/500000)⟩, ⟨areaIndex (0,2,5),true,(58787/500000)⟩, ⟨areaIndex (4,7,9),true,(54617/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 23,[465, 6, 462, 23, 4, 480, 22],⟨areaIndex (5,7,9),true,(165963/1000000)⟩⟩, .regular ⟨.polynomial 56,[52, 478, 474, 28, 22, 481, 457],⟨areaIndex (2,3,7),true,(13037/125000)⟩⟩,
   .regular ⟨.polynomial 27,[25, 464, 15, 10, 8, 467, 447],⟨areaIndex (2,7,8),true,(21503/200000)⟩⟩, .regular ⟨.polynomial 57,[22, 2, 493, 480, 46, 36, 407],⟨areaIndex (1,7,9),true,(98951/500000)⟩⟩,
   .regular ⟨.polynomial 64,[464, 55, 46],⟨areaIndex (0,2,3),false,(43327/50000)⟩⟩, .regular ⟨.polynomial 30,[507, 503, 12],⟨areaIndex (0,3,4),true,(308067/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[504, 43, 14],⟨areaIndex (0,4,7),true,(61907/200000)⟩⟩, .regular ⟨.polynomial 58,[36, 496, 5],⟨areaIndex (1,2,3),true,(409287/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[37, 11, 488],⟨areaIndex (1,2,4),true,(479897/1000000)⟩⟩, .regular ⟨.polynomial 33,[489, 6, 17],⟨areaIndex (2,4,8),true,(150751/500000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 43, 9],⟨areaIndex (3,5,9),true,(498503/1000000)⟩⟩, .regular ⟨.polynomial 35,[23, 19, 476],⟨areaIndex (4,5,7),true,(300389/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(300389/1000000)⟩, ⟨areaIndex (3,5,9),true,(498503/1000000)⟩, ⟨areaIndex (2,4,8),true,(150751/500000)⟩,
   ⟨areaIndex (1,2,4),true,(479897/1000000)⟩, ⟨areaIndex (1,2,3),true,(409287/1000000)⟩, ⟨areaIndex (0,4,7),true,(61907/200000)⟩,
   ⟨areaIndex (0,3,4),true,(308067/1000000)⟩, ⟨areaIndex (0,2,3),false,(43327/50000)⟩, ⟨areaIndex (1,7,9),true,(98951/500000)⟩,
   ⟨areaIndex (2,7,8),true,(21503/200000)⟩, ⟨areaIndex (2,3,7),true,(13037/125000)⟩, ⟨areaIndex (5,7,9),true,(165963/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 37,[20, 23, 474],⟨areaIndex (4,8,9),true,(303221/1000000)⟩⟩, .regular ⟨.polynomial 38,[5],⟨areaIndex (1,2,5),true,(409287/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[37],⟨areaIndex (2,3,4),false,(292723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[475, 495, 8, 42, 39, 21],⟨areaIndex (4,7,9),true,(109253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[476, 6, 514, 47, 30, 472],⟨areaIndex (0,8,9),false,(95167/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[477, 7, 515, 48, 517, 40],⟨areaIndex (4,5,8),true,(53209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[474, 5, 48, 516, 13, 3, 500],⟨areaIndex (2,3,8),false,(2463/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[474, 17, 508, 48, 51, 50, 521],⟨areaIndex (0,7,8),true,(2893/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[424, 20, 46, 18, 532, 531, 529],⟨areaIndex (0,1,7),true,(28477/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[2, 493, 18, 19, 7, 511, 30],⟨areaIndex (1,5,7),true,(259879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[471, 10, 48, 502, 482, 522],⟨areaIndex (0,4,7),false,(536423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[472, 11, 49, 503, 505, 496, 12],⟨areaIndex (3,7,9),true,(135777/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(135777/1000000)⟩, ⟨areaIndex (0,4,7),false,(536423/1000000)⟩, ⟨areaIndex (1,5,7),true,(259879/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(28477/250000)⟩, ⟨areaIndex (0,7,8),true,(2893/25000)⟩, ⟨areaIndex (2,3,8),false,(2463/4000)⟩,
   ⟨areaIndex (4,5,8),true,(53209/500000)⟩, ⟨areaIndex (0,8,9),false,(95167/200000)⟩, ⟨areaIndex (4,7,9),true,(109253/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(292723/1000000)⟩, ⟨areaIndex (1,2,5),true,(409287/1000000)⟩, ⟨areaIndex (4,8,9),true,(303221/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[42, 489, 32, 6, 534, 533, 3],⟨areaIndex (0,1,8),true,(13709/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[43, 490, 33, 7, 50, 35, 52],⟨areaIndex (0,2,8),true,(48927/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[471, 25, 10, 14, 17, 12, 518],⟨areaIndex (1,2,7),true,(213071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[472, 31, 14, 9, 472],⟨areaIndex (4,8,9),false,(273827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[0, 490, 12, 36, 53, 2, 42],⟨areaIndex (0,2,7),true,(235181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[1, 491, 13, 37, 52, 34, 42],⟨areaIndex (2,5,7),true,(243009/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 27],⟨areaIndex (0,2,4),true,(146017/200000)⟩⟩, .regular ⟨.polynomial 41,[11, 493],⟨areaIndex (0,4,9),true,(71557/100000)⟩⟩,
   .regular ⟨.polynomial 42,[29, 497],⟨areaIndex (2,4,5),true,(141473/200000)⟩⟩, .regular ⟨.polynomial 0,[493, 7, 531],⟨areaIndex (2,4,8),false,(271971/500000)⟩⟩,
   .regular ⟨.polynomial 45,[36, 35, 10],⟨areaIndex (0,3,9),true,(445309/1000000)⟩⟩, .regular ⟨.polynomial 46,[533, 15, 43],⟨areaIndex (0,4,7),true,(309707/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(309707/1000000)⟩, ⟨areaIndex (0,3,9),true,(445309/1000000)⟩, ⟨areaIndex (2,4,8),false,(271971/500000)⟩,
   ⟨areaIndex (2,4,5),true,(141473/200000)⟩, ⟨areaIndex (0,4,9),true,(71557/100000)⟩, ⟨areaIndex (0,2,4),true,(146017/200000)⟩,
   ⟨areaIndex (2,5,7),true,(243009/1000000)⟩, ⟨areaIndex (0,2,7),true,(235181/1000000)⟩, ⟨areaIndex (4,8,9),false,(273827/500000)⟩,
   ⟨areaIndex (1,2,7),true,(213071/1000000)⟩, ⟨areaIndex (0,2,8),true,(48927/200000)⟩, ⟨areaIndex (0,1,8),true,(13709/125000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 47,[9, 525, 34],⟨areaIndex (1,2,3),true,(410367/1000000)⟩⟩, .regular ⟨.polynomial 65,[486, 517, 7],⟨areaIndex (4,5,7),false,(17049/31250)⟩⟩,
   .regular ⟨.polynomial 48,[510, 14, 500],⟨areaIndex (3,8,9),true,(321777/1000000)⟩⟩, .regular ⟨.polynomial 49,[21, 47, 504],⟨areaIndex (4,5,7),true,(60081/200000)⟩⟩,
   .regular ⟨.polynomial 50,[48, 24, 502],⟨areaIndex (4,8,9),true,(7581/25000)⟩⟩, .regular ⟨.polynomial 6,[553, 47, 10, 533, 495],⟨areaIndex (0,2,9),true,(24761/250000)⟩⟩,
   .regular ⟨.polynomial 51,[28, 524, 534, 526, 497],⟨areaIndex (2,5,9),true,(68031/500000)⟩⟩, .regular ⟨.polynomial 52,[543, 33, 541, 10, 503],⟨areaIndex (4,5,8),true,(26607/250000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 50, 12, 524, 504],⟨areaIndex (4,7,9),true,(10929/100000)⟩⟩, .regular ⟨.polynomial 53,[554, 12, 545, 31, 496],⟨areaIndex (0,2,5),true,(58899/500000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 508, 1, 511, 490],⟨areaIndex (4,7,8),true,(4041/40000)⟩⟩, .regular ⟨.polynomial 14,[549, 6, 545, 8, 30],⟨areaIndex (3,4,8),true,(122157/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(122157/1000000)⟩, ⟨areaIndex (4,7,8),true,(4041/40000)⟩, ⟨areaIndex (0,2,5),true,(58899/500000)⟩,
   ⟨areaIndex (4,7,9),true,(10929/100000)⟩, ⟨areaIndex (4,5,8),true,(26607/250000)⟩, ⟨areaIndex (2,5,9),true,(68031/500000)⟩,
   ⟨areaIndex (0,2,9),true,(24761/250000)⟩, ⟨areaIndex (4,8,9),true,(7581/25000)⟩, ⟨areaIndex (4,5,7),true,(60081/200000)⟩,
   ⟨areaIndex (3,8,9),true,(321777/1000000)⟩, ⟨areaIndex (4,5,7),false,(17049/31250)⟩, ⟨areaIndex (1,2,3),true,(410367/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 15,[6, 521, 16, 530, 506],⟨areaIndex (2,4,9),true,(48123/500000)⟩⟩, .regular ⟨.polynomial 20,[514, 17, 511, 549, 48, 547, 26],⟨areaIndex (5,8,9),true,(33791/200000)⟩⟩,
   .regular ⟨.polynomial 63,[44, 46, 523, 29, 18, 539, 508],⟨areaIndex (1,4,7),true,(5483/31250)⟩⟩, .regular ⟨.polynomial 22,[541, 531, 29, 536, 540, 18, 505],⟨areaIndex (3,5,7),true,(197097/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[517, 3, 514, 19, 2, 532, 18],⟨areaIndex (5,7,9),true,(166283/1000000)⟩⟩, .regular ⟨.polynomial 56,[47, 530, 526, 24, 18, 533, 509],⟨areaIndex (2,3,7),true,(13057/125000)⟩⟩,
   .regular ⟨.polynomial 27,[21, 516, 11, 7, 5, 519, 499],⟨areaIndex (2,7,8),true,(6723/62500)⟩⟩, .regular ⟨.polynomial 57,[18, 2, 545, 532, 41, 31, 459],⟨areaIndex (1,7,9),true,(99323/500000)⟩⟩,
   .regular ⟨.polynomial 30,[558, 554, 8],⟨areaIndex (0,3,4),true,(308157/1000000)⟩⟩, .regular ⟨.polynomial 31,[555, 37, 10],⟨areaIndex (0,4,7),true,(61949/200000)⟩⟩,
   .regular ⟨.polynomial 58,[31, 547, 4],⟨areaIndex (1,2,3),true,(410527/1000000)⟩⟩, .regular ⟨.polynomial 32,[32, 8, 539],⟨areaIndex (1,2,4),true,(481527/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(481527/1000000)⟩, ⟨areaIndex (1,2,3),true,(410527/1000000)⟩, ⟨areaIndex (0,4,7),true,(61949/200000)⟩,
   ⟨areaIndex (0,3,4),true,(308157/1000000)⟩, ⟨areaIndex (1,7,9),true,(99323/500000)⟩, ⟨areaIndex (2,7,8),true,(6723/62500)⟩,
   ⟨areaIndex (2,3,7),true,(13057/125000)⟩, ⟨areaIndex (5,7,9),true,(166283/1000000)⟩, ⟨areaIndex (3,5,7),true,(197097/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(5483/31250)⟩, ⟨areaIndex (5,8,9),true,(33791/200000)⟩, ⟨areaIndex (2,4,9),true,(48123/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 33,[540, 5, 13],⟨areaIndex (2,4,8),true,(301593/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 37, 8],⟨areaIndex (3,5,9),true,(499157/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 15, 527],⟨areaIndex (4,5,7),true,(300453/1000000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (1,2,5),true,(410527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[524, 544, 6, 35, 32, 15],⟨areaIndex (4,7,9),true,(109303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[525, 4, 563, 39, 565, 32],⟨areaIndex (4,5,8),true,(106437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[521, 12, 555, 39, 41, 40, 568],⟨areaIndex (0,7,8),true,(115829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[471, 15, 37, 13, 579, 578, 576],⟨areaIndex (0,1,7),true,(22793/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[517, 5, 38, 548, 528, 568],⟨areaIndex (0,4,7),false,(267879/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[518, 6, 39, 549, 551, 542, 7],⟨areaIndex (3,7,9),true,(67923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[32, 535, 23, 4, 39, 24, 41],⟨areaIndex (0,2,8),true,(245071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[516, 18, 6, 8, 11, 7, 563],⟨areaIndex (1,2,7),true,(42747/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(42747/200000)⟩, ⟨areaIndex (0,2,8),true,(245071/1000000)⟩, ⟨areaIndex (3,7,9),true,(67923/500000)⟩,
   ⟨areaIndex (0,4,7),false,(267879/500000)⟩, ⟨areaIndex (0,1,7),true,(22793/200000)⟩, ⟨areaIndex (0,7,8),true,(115829/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(106437/1000000)⟩, ⟨areaIndex (4,7,9),true,(109303/1000000)⟩, ⟨areaIndex (1,2,5),true,(410527/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(300453/1000000)⟩, ⟨areaIndex (3,5,9),true,(499157/1000000)⟩, ⟨areaIndex (2,4,8),true,(301593/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 40,[5, 17],⟨areaIndex (0,2,4),true,(730247/1000000)⟩⟩, .regular ⟨.polynomial 41,[6, 535],⟨areaIndex (0,4,9),true,(715679/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 539],⟨areaIndex (2,4,5),true,(353709/500000)⟩⟩, .regular ⟨.polynomial 0,[535, 4, 573],⟨areaIndex (2,4,8),false,(271753/500000)⟩⟩,
   .regular ⟨.polynomial 46,[574, 9, 29],⟨areaIndex (0,4,7),true,(154927/500000)⟩⟩, .regular ⟨.polynomial 48,[549, 7, 539],⟨areaIndex (3,8,9),true,(160923/500000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 31, 543],⟨areaIndex (4,5,7),true,(150231/500000)⟩⟩, .regular ⟨.polynomial 6,[591, 30, 6, 571, 533],⟨areaIndex (0,2,9),true,(49533/500000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 562, 572, 564, 535],⟨areaIndex (2,5,9),true,(34057/250000)⟩⟩, .regular ⟨.polynomial 8,[4, 32, 7, 561, 541],⟨areaIndex (4,7,9),true,(109327/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 544, 0, 547, 526],⟨areaIndex (4,7,8),true,(12631/125000)⟩⟩, .regular ⟨.polynomial 15,[3, 556, 9, 565, 541],⟨areaIndex (2,4,9),true,(96261/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(96261/1000000)⟩, ⟨areaIndex (4,7,8),true,(12631/125000)⟩, ⟨areaIndex (4,7,9),true,(109327/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(34057/250000)⟩, ⟨areaIndex (0,2,9),true,(49533/500000)⟩, ⟨areaIndex (4,5,7),true,(150231/500000)⟩,
   ⟨areaIndex (3,8,9),true,(160923/500000)⟩, ⟨areaIndex (0,4,7),true,(154927/500000)⟩, ⟨areaIndex (2,4,8),false,(271753/500000)⟩,
   ⟨areaIndex (2,4,5),true,(353709/500000)⟩, ⟨areaIndex (0,4,9),true,(715679/1000000)⟩, ⟨areaIndex (0,2,4),true,(730247/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 20,[549, 10, 546, 584, 31, 582, 15],⟨areaIndex (5,8,9),true,(169239/1000000)⟩⟩, .regular ⟨.polynomial 63,[28, 29, 558, 17, 11, 574, 543],⟨areaIndex (1,4,7),true,(17579/100000)⟩⟩,
   .regular ⟨.polynomial 23,[551, 2, 548, 11, 1, 566, 10],⟨areaIndex (5,7,9),true,(166477/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 549, 6, 4, 3, 552, 532],⟨areaIndex (2,7,8),true,(269/2500)⟩⟩,
   .regular ⟨.polynomial 32,[16, 2, 568],⟨areaIndex (1,2,4),true,(19301/40000)⟩⟩, .regular ⟨.polynomial 33,[569, 1, 6],⟨areaIndex (2,4,8),true,(18853/62500)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(18853/62500)⟩, ⟨areaIndex (1,2,4),true,(19301/40000)⟩, ⟨areaIndex (2,7,8),true,(269/2500)⟩,
   ⟨areaIndex (5,7,9),true,(166477/1000000)⟩, ⟨areaIndex (1,4,7),true,(17579/100000)⟩, ⟨areaIndex (5,8,9),true,(169239/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(19301/40000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(18853/62500)⟩, ⟨areaIndex (3,8,9),true,(160923/500000)⟩,
   ⟨areaIndex (5,7,9),true,(166477/1000000)⟩, ⟨areaIndex (5,8,9),true,(169239/1000000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state44.contains) = true := by decide +kernel
  intro e he
  exact hb45 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmpStage1
