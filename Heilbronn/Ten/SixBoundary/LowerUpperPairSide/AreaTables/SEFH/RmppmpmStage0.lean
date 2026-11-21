module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppmpmStage0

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(23571760559/62500000000)⟩, ⟨areaIndex (4,5,9),false,(411279987123/500000000000)⟩, ⟨areaIndex (3,5,9),false,(808500309/1000000000)⟩,
   ⟨areaIndex (3,4,7),false,(326409358509/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(393939/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(471302153/500000000)⟩, ⟨areaIndex (1,4,9),false,(832999510431/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(21273/62500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(271184137951/1000000000000)⟩, ⟨areaIndex (1,5,7),true,(164344190909/1000000000000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(415672777243/1000000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(8133944681/62500000000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(308579/500000)⟩,
   ⟨areaIndex (0,2,3),true,(104980996321/250000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (326409358509/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393939/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (21273/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (271184137951/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (164344190909/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (415672777243/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (8133944681/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (308579/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (104980996321/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((-1),[(5,7,8)]), ((-1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (4,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,3,5,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,3,4,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 2 3 4 5 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 2 4 7 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 7 3 4 5 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 9 3 4 5 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 4 0 1 3 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 4 1 3 5 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 4 5 7 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 7 3 4 5 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 7 3 4 5 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 5 4 7 8 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 8 0 1 3 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 8 1 3 4 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 5 9 1 3 4 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 8 2 4 5 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 7 9 0 2 4 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 7 9 1 2 3 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 7 9 3 4 5 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 8 9 1 2 4 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,3,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,2,3,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,2,4,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,4,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,4,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (3,4,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (3,5,7,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (4,7,8,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[(0,3,4),(3,4,7)]), ((-1023/1000),[(0,3,4)]), ((-1023/1000),[(0,4,7)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 0) (c := 1) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms44 : SignedPoly := [((-1),[(2,5,8),(5,7,8)]), ((1023/1000),[(2,5,8)]), ((-1023/1000),[(2,5,7)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 9) (d := 7) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms45 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (2,4,5) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,5,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (3,8,9) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (4,8,9) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 2 7 3 4 8 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 3 5 2 4 7 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 4 9 1 3 5 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 8 9 2 4 5 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (2,3,5,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 16],⟨areaIndex (5,7,8),false,(22271/100000)⟩⟩, .regular ⟨.polynomial 1,[5, 25, 20],⟨areaIndex (3,4,8),false,(207939/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 21, 19],⟨areaIndex (5,8,9),false,(1408/3125)⟩⟩, .regular ⟨.polynomial 3,[48, 38, 47, 39, 14],⟨areaIndex (3,5,7),true,(162431/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 31, 55, 41, 9],⟨areaIndex (0,3,4),true,(46559/200000)⟩⟩, .regular ⟨.polynomial 5,[10, 3, 42, 24, 32],⟨areaIndex (2,4,8),false,(308783/500000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 24, 37, 26, 11],⟨areaIndex (4,7,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 7,[5, 8, 32, 26, 34],⟨areaIndex (4,8,9),false,(116411/200000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 41, 59, 55, 16],⟨areaIndex (0,2,5),true,(114399/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 36, 60, 45, 14],⟨areaIndex (0,3,5),true,(228009/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 29, 61, 34, 14],⟨areaIndex (0,5,8),true,(119693/1000000)⟩⟩, .regular ⟨.polynomial 11,[56, 30, 53, 35, 15],⟨areaIndex (1,5,8),true,(30151/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(30151/125000)⟩, ⟨areaIndex (0,5,8),true,(119693/1000000)⟩, ⟨areaIndex (0,3,5),true,(228009/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(114399/1000000)⟩, ⟨areaIndex (4,8,9),false,(116411/200000)⟩, ⟨areaIndex (4,7,9),true,(25661/250000)⟩,
   ⟨areaIndex (2,4,8),false,(308783/500000)⟩, ⟨areaIndex (0,3,4),true,(46559/200000)⟩, ⟨areaIndex (3,5,7),true,(162431/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(1408/3125)⟩, ⟨areaIndex (3,4,8),false,(207939/1000000)⟩, ⟨areaIndex (5,7,8),false,(22271/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48, 31, 45, 36, 16],⟨areaIndex (2,5,8),true,(153457/500000)⟩⟩, .regular ⟨.polynomial 13,[9, 32, 37, 33, 17],⟨areaIndex (5,7,8),true,(104211/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[34, 30, 7, 0, 14],⟨areaIndex (4,7,8),true,(97159/1000000)⟩⟩, .regular ⟨.polynomial 15,[39, 32, 36, 34, 12],⟨areaIndex (3,4,8),true,(14397/125000)⟩⟩,
   .regular ⟨.polynomial 15,[40, 33, 37, 35, 14],⟨areaIndex (5,8,9),true,(249563/1000000)⟩⟩, .regular ⟨.polynomial 16,[63, 35, 56, 48, 24],⟨areaIndex (2,5,9),true,(107757/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[37, 72, 42, 71, 2, 9, 22],⟨areaIndex (0,2,8),true,(139139/500000)⟩⟩, .regular ⟨.polynomial 18,[4, 71, 35, 72, 12, 0, 11],⟨areaIndex (0,2,7),true,(81603/500000)⟩⟩,
   .regular ⟨.polynomial 19,[47, 58, 38, 64, 45, 60, 22],⟨areaIndex (1,4,7),true,(65413/500000)⟩⟩, .regular ⟨.polynomial 20,[40, 64, 45, 62, 5, 60, 25],⟨areaIndex (1,8,9),true,(211017/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[79, 54, 66, 75, 77, 59, 32],⟨areaIndex (0,3,7),true,(13587/125000)⟩⟩, .regular ⟨.polynomial 22,[68, 55, 63, 60, 67, 56, 33],⟨areaIndex (3,5,7),true,(180913/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(180913/1000000)⟩, ⟨areaIndex (0,3,7),true,(13587/125000)⟩, ⟨areaIndex (1,8,9),true,(211017/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(65413/500000)⟩, ⟨areaIndex (0,2,7),true,(81603/500000)⟩, ⟨areaIndex (0,2,8),true,(139139/500000)⟩,
   ⟨areaIndex (2,5,9),true,(107757/1000000)⟩, ⟨areaIndex (5,8,9),true,(249563/1000000)⟩, ⟨areaIndex (3,4,8),true,(14397/125000)⟩,
   ⟨areaIndex (4,7,8),true,(97159/1000000)⟩, ⟨areaIndex (5,7,8),true,(104211/1000000)⟩, ⟨areaIndex (2,5,8),true,(153457/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[10, 55, 40, 57, 7, 56, 18],⟨areaIndex (5,7,9),true,(31557/200000)⟩⟩, .regular ⟨.polynomial 24,[52, 55, 44, 60, 49, 57, 23],⟨areaIndex (2,5,7),true,(207969/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[53, 55, 49, 58, 51, 0, 27],⟨areaIndex (2,3,7),true,(4677/50000)⟩⟩, .regular ⟨.polynomial 26,[43, 54, 44, 3, 20, 51, 29],⟨areaIndex (4,7,8),true,(106329/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[85, 47, 73, 78, 84, 12, 42],⟨areaIndex (1,4,8),true,(18861/200000)⟩⟩, .regular ⟨.polynomial 28,[55, 17, 8, 53, 73, 48, 28],⟨areaIndex (1,3,4),true,(19419/100000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 5, 56, 69, 74, 48, 32],⟨areaIndex (1,4,7),true,(3723/25000)⟩⟩, .regular ⟨.polynomial 30,[64, 47, 13, 3, 62, 17, 32],⟨areaIndex (2,7,8),true,(6511/62500)⟩⟩,
   .regular ⟨.polynomial 31,[85, 7, 83, 61, 23, 25, 37],⟨areaIndex (0,7,9),true,(153211/1000000)⟩⟩, .regular ⟨.polynomial 32,[82, 8, 78, 62, 80, 55, 39],⟨areaIndex (1,7,9),true,(59669/500000)⟩⟩,
   .regular ⟨.polynomial 33,[61, 50, 53, 56, 58, 27, 34],⟨areaIndex (3,4,8),true,(117041/1000000)⟩⟩, .regular ⟨.polynomial 33,[62, 51, 54, 57, 59, 28, 33],⟨areaIndex (5,7,9),true,(106141/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(106141/500000)⟩, ⟨areaIndex (3,4,8),true,(117041/1000000)⟩, ⟨areaIndex (1,7,9),true,(59669/500000)⟩,
   ⟨areaIndex (0,7,9),true,(153211/1000000)⟩, ⟨areaIndex (2,7,8),true,(6511/62500)⟩, ⟨areaIndex (1,4,7),true,(3723/25000)⟩,
   ⟨areaIndex (1,3,4),true,(19419/100000)⟩, ⟨areaIndex (1,4,8),true,(18861/200000)⟩, ⟨areaIndex (4,7,8),true,(106329/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(4677/50000)⟩, ⟨areaIndex (2,5,7),true,(207969/1000000)⟩, ⟨areaIndex (5,7,9),true,(31557/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[84, 52, 68, 14, 5, 64, 28],⟨areaIndex (1,2,7),true,(12761/125000)⟩⟩, .regular ⟨.polynomial 35,[14, 4, 59],⟨areaIndex (0,3,9),true,(354907/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 82, 11],⟨areaIndex (1,2,3),true,(72157/250000)⟩⟩, .regular ⟨.polynomial 37,[2, 8, 71],⟨areaIndex (1,2,4),true,(43001/125000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 28, 59],⟨areaIndex (1,4,5),true,(428513/1000000)⟩⟩, .regular ⟨.polynomial 39,[73, 9, 13],⟨areaIndex (2,4,8),true,(60701/200000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 66, 61],⟨areaIndex (3,4,5),true,(303041/1000000)⟩⟩, .regular ⟨.polynomial 41,[19, 65, 7],⟨areaIndex (3,5,9),true,(97239/200000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 37, 60],⟨areaIndex (4,8,9),true,(301973/1000000)⟩⟩, .support 43 ⟨areaIndex (0,3,4), areaIndex (3,4,7), areaIndex (0,4,7), (1023/1000)⟩ [40, 48] ⟨areaIndex (0,4,7),true,(39629/250000)⟩,
   .support 44 ⟨areaIndex (2,5,8), areaIndex (5,7,8), areaIndex (2,5,7), (1023/1000)⟩ [33, 45] ⟨areaIndex (2,5,7),true,(240097/1000000)⟩, .regular ⟨.polynomial 45,[8],⟨areaIndex (1,2,5),true,(72157/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(72157/250000)⟩, ⟨areaIndex (2,5,7),true,(240097/1000000)⟩, ⟨areaIndex (0,4,7),true,(39629/250000)⟩,
   ⟨areaIndex (4,8,9),true,(301973/1000000)⟩, ⟨areaIndex (3,5,9),true,(97239/200000)⟩, ⟨areaIndex (3,4,5),true,(303041/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(60701/200000)⟩, ⟨areaIndex (1,4,5),true,(428513/1000000)⟩, ⟨areaIndex (1,2,4),true,(43001/125000)⟩,
   ⟨areaIndex (1,2,3),true,(72157/250000)⟩, ⟨areaIndex (0,3,9),true,(354907/1000000)⟩, ⟨areaIndex (1,2,7),true,(12761/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[5],⟨areaIndex (2,3,5),false,(696959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[64, 81, 3, 29, 11, 83, 74],⟨areaIndex (3,7,9),true,(120629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[63, 69, 39, 100, 27, 76, 26],⟨areaIndex (3,7,8),true,(52709/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[63, 44, 18, 5, 109, 11, 97],⟨areaIndex (1,2,7),true,(68347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[63, 25, 96, 0, 23, 10, 17],⟨areaIndex (4,7,8),true,(126817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[64, 26, 97, 1, 41, 40, 77],⟨areaIndex (5,7,8),true,(141641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,5, false⟩,[63, 4, 20, 98, 13, 11, 72],⟨areaIndex (4,5,7),true,(376193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[60, 0, 8, 87, 89, 80, 11],⟨areaIndex (3,7,9),true,(134479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[61, 1, 9, 88, 87, 74],⟨areaIndex (4,7,9),true,(112897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[61, 76, 81, 22, 82, 58],⟨areaIndex (4,8,9),false,(41223/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[62, 77, 82, 23, 14, 76],⟨areaIndex (5,8,9),true,(278617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,5,9, true⟩,[60, 23, 2, 4, 60],⟨areaIndex (5,7,9),false,(33347/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(33347/100000)⟩, ⟨areaIndex (5,8,9),true,(278617/1000000)⟩, ⟨areaIndex (4,8,9),false,(41223/100000)⟩,
   ⟨areaIndex (4,7,9),true,(112897/1000000)⟩, ⟨areaIndex (3,7,9),true,(134479/1000000)⟩, ⟨areaIndex (4,5,7),true,(376193/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(141641/1000000)⟩, ⟨areaIndex (4,7,8),true,(126817/1000000)⟩, ⟨areaIndex (1,2,7),true,(68347/500000)⟩,
   ⟨areaIndex (3,7,8),true,(52709/500000)⟩, ⟨areaIndex (3,7,9),true,(120629/1000000)⟩, ⟨areaIndex (2,3,5),false,(696959/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[61, 1, 15, 79, 17, 85],⟨areaIndex (3,4,8),true,(24353/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[62, 2, 16, 80, 62],⟨areaIndex (5,8,9),false,(427587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[4, 78, 5, 9, 95, 49, 44],⟨areaIndex (2,5,7),true,(294557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[5, 79, 6, 10, 81, 4],⟨areaIndex (5,7,9),true,(29109/125000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 80],⟨areaIndex (4,5,9),true,(741491/1000000)⟩⟩, .regular ⟨.polynomial 47,[97, 2, 10],⟨areaIndex (2,4,5),true,(611/800)⟩⟩,
   .regular ⟨.polynomial 1,[5, 90, 85],⟨areaIndex (3,4,5),true,(61553/200000)⟩⟩, .regular ⟨.polynomial 48,[43, 11, 3],⟨areaIndex (3,5,9),true,(68533/125000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 12, 84],⟨areaIndex (3,8,9),true,(332897/1000000)⟩⟩, .regular ⟨.polynomial 50,[16, 12, 85],⟨areaIndex (4,8,9),true,(166357/500000)⟩⟩,
   .regular ⟨.polynomial 51,[22, 101, 116, 4, 80],⟨areaIndex (2,5,9),true,(126141/1000000)⟩⟩, .regular ⟨.polynomial 52,[108, 0, 105, 5, 22],⟨areaIndex (2,4,9),true,(24669/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(24669/200000)⟩, ⟨areaIndex (2,5,9),true,(126141/1000000)⟩, ⟨areaIndex (4,8,9),true,(166357/500000)⟩,
   ⟨areaIndex (3,8,9),true,(332897/1000000)⟩, ⟨areaIndex (3,5,9),true,(68533/125000)⟩, ⟨areaIndex (3,4,5),true,(61553/200000)⟩,
   ⟨areaIndex (2,4,5),true,(611/800)⟩, ⟨areaIndex (4,5,9),true,(741491/1000000)⟩, ⟨areaIndex (5,7,9),true,(29109/125000)⟩,
   ⟨areaIndex (2,5,7),true,(294557/1000000)⟩, ⟨areaIndex (5,8,9),false,(427587/1000000)⟩, ⟨areaIndex (3,4,8),true,(24353/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 53,[117, 16, 116, 4, 81],⟨areaIndex (3,5,7),true,(188213/1000000)⟩⟩, .regular ⟨.polynomial 54,[7, 98, 1, 6, 74],⟨areaIndex (2,3,4),true,(132501/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[26, 1, 119, 11, 25],⟨areaIndex (1,5,7),true,(83521/250000)⟩⟩, .regular ⟨.polynomial 56,[27, 7, 120, 4, 26],⟨areaIndex (1,5,9),true,(336739/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[100, 11, 8, 95, 80],⟨areaIndex (5,8,9),true,(304481/1000000)⟩⟩, .regular ⟨.polynomial 58,[14, 93, 106, 23, 17],⟨areaIndex (2,7,8),true,(121649/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[102, 8, 9, 97, 16],⟨areaIndex (3,4,8),true,(14477/100000)⟩⟩, .regular ⟨.polynomial 16,[125, 14, 3, 7, 86],⟨areaIndex (2,5,9),true,(26529/200000)⟩⟩,
   .regular ⟨.polynomial 59,[0, 96, 109, 3, 20],⟨areaIndex (2,8,9),true,(30477/250000)⟩⟩, .regular ⟨.polynomial 22,[126, 113, 6, 7, 125, 15, 91],⟨areaIndex (3,5,7),true,(221243/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[3, 111, 13, 114, 107, 4, 24],⟨areaIndex (2,3,7),true,(135207/1000000)⟩⟩, .regular ⟨.polynomial 61,[115, 15, 112, 16, 11, 1, 34],⟨areaIndex (4,7,9),true,(7669/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(7669/50000)⟩, ⟨areaIndex (2,3,7),true,(135207/1000000)⟩, ⟨areaIndex (3,5,7),true,(221243/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(30477/250000)⟩, ⟨areaIndex (2,5,9),true,(26529/200000)⟩, ⟨areaIndex (3,4,8),true,(14477/100000)⟩,
   ⟨areaIndex (2,7,8),true,(121649/1000000)⟩, ⟨areaIndex (5,8,9),true,(304481/1000000)⟩, ⟨areaIndex (1,5,9),true,(336739/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(83521/250000)⟩, ⟨areaIndex (2,3,4),true,(132501/1000000)⟩, ⟨areaIndex (3,5,7),true,(188213/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 62,[129, 0, 9, 109, 128, 19, 91],⟨areaIndex (3,5,7),true,(57919/250000)⟩⟩, .regular ⟨.polynomial 63,[19, 101, 30, 4, 117, 8, 27],⟨areaIndex (2,5,7),true,(176123/500000)⟩⟩,
   .regular ⟨.polynomial 64,[3, 0, 1],⟨areaIndex (2,3,5),true,(719129/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(719129/1000000)⟩, ⟨areaIndex (2,5,7),true,(176123/500000)⟩, ⟨areaIndex (3,5,7),true,(57919/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 38)
    (index := areaIndex (2,3,5)) (low := (719129/1000000))
    (high := (696959/1000000)) hb8
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppmpmStage0
