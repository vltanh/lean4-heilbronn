module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(191737/250000)), ((21139/200000),(99763/250000)), ((308579/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((308579/500000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((129727/250000),(788577/1000000)), ((19693/62500),(117717/200000)), ((21133/200000),(579929/1000000)), ((114931/250000),(835251/1000000)), ((770287/1000000),(1)), ((119863/1000000),(265693/1000000))]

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(23571760559/62500000000)⟩, ⟨areaIndex (4,5,9),false,(411279987123/500000000000)⟩, ⟨areaIndex (4,5,7),false,(37737666639/62500000000)⟩,
   ⟨areaIndex (3,5,9),false,(808500309/1000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(471302153/500000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,7),false,(36383051889/62500000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(145019003679/250000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,9),true,(272822625211/1000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(6531913/40000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(66092770233/500000000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(104980996321/250000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(167000489569/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (37737666639/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (36383051889/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (272822625211/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (6531913/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (66092770233/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (104980996321/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 4 2 5 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 4 5 7 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 0 1 3 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 4 0 5 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 4 0 7 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 4 3 5 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 4 5 7 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 5 3 7 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 7 3 4 5 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 4 7 2 3 5 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 5 9 0 2 4 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 5 9 1 2 3 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 5 9 1 3 4 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 5 9 2 3 4 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 7 8 0 4 5 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 7 8 2 3 5 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 8 9 2 3 5 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,3,4,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,4,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,2,3,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,2,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,3,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,4,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (3,5,7,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (3,5,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (3,7,8,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (4,5,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (4,7,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation53 : Relation := .fan (0,3,4) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (1,2,3) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (3,5,9) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (3,8,9) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (4,5,7) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 7 9 0 3 4 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 7 9 1 2 3 5

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,4,7,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (3,5,7,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (4,5,7,9)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (0,4,7) 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 8 9 0 2 4 7

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,4,8,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 7 8 0 3 5 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨7,0,2,4,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 5 7 0 2 4 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (0,2,3,4)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .fan (2,3,5) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 1 7 0 3 4 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 2 7 3 4 8 9

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (2,3,5,7)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (0,3,5) 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 0 8 2 3 4 5

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (0,2,4,8)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (0,3,5,8)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (2,4,5,7)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .fan (2,4,5) 7

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨8,0,5,7,9⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 2 8 0 3 4 5

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (3,4,8,9)

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .fan (2,4,8) 7

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .fan (4,8,9) 7

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨5,0,2,3,7⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause109 : Clause := [(relation109.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 55, 50],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 51, 20],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 27, 18],⟨areaIndex (3,8,9),false,(622501/1000000)⟩⟩, .regular ⟨.polynomial 3,[66, 36, 59, 47, 11],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 41, 48, 42, 13],⟨areaIndex (2,5,9),true,(110713/1000000)⟩⟩, .regular ⟨.polynomial 5,[56, 38, 54, 40, 19],⟨areaIndex (4,7,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 25, 56, 26, 16],⟨areaIndex (4,5,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 7,[67, 45, 61, 52, 14],⟨areaIndex (0,2,5),true,(25607/250000)⟩⟩,
   .regular ⟨.polynomial 8,[68, 32, 62, 48, 15],⟨areaIndex (0,5,9),true,(28411/200000)⟩⟩, .regular ⟨.polynomial 9,[47, 26, 4, 35, 12],⟨areaIndex (2,5,7),true,(59017/500000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 27, 30, 28, 12],⟨areaIndex (5,8,9),true,(15341/125000)⟩⟩, .regular ⟨.polynomial 11,[32, 26, 5, 29, 11],⟨areaIndex (4,7,8),true,(23527/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(23527/250000)⟩, ⟨areaIndex (5,8,9),true,(15341/125000)⟩, ⟨areaIndex (2,5,7),true,(59017/500000)⟩,
   ⟨areaIndex (0,5,9),true,(28411/200000)⟩, ⟨areaIndex (0,2,5),true,(25607/250000)⟩, ⟨areaIndex (4,5,8),true,(25703/250000)⟩,
   ⟨areaIndex (4,7,9),true,(25661/250000)⟩, ⟨areaIndex (2,5,9),true,(110713/1000000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩,
   ⟨areaIndex (3,8,9),false,(622501/1000000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65, 31, 62, 34, 10],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 13,[57, 37, 53, 50, 19],⟨areaIndex (2,5,9),true,(12773/100000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 34, 0, 41, 17],⟨areaIndex (2,4,9),true,(94521/1000000)⟩⟩, .regular ⟨.polynomial 15,[42, 32, 39, 9, 16],⟨areaIndex (3,7,9),true,(24279/250000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 31, 0, 5, 13],⟨areaIndex (5,7,9),true,(30707/250000)⟩⟩, .regular ⟨.polynomial 17,[7, 67, 35, 73, 49, 69, 28],⟨areaIndex (2,5,8),true,(72293/500000)⟩⟩,
   .regular ⟨.polynomial 18,[36, 67, 33, 70, 1, 68, 29],⟨areaIndex (5,8,9),true,(18169/125000)⟩⟩, .regular ⟨.polynomial 19,[81, 54, 60, 75, 78, 58, 27],⟨areaIndex (0,3,7),true,(58953/500000)⟩⟩,
   .regular ⟨.polynomial 20,[68, 5, 1, 76, 11, 54, 24],⟨areaIndex (0,8,9),true,(169353/1000000)⟩⟩, .regular ⟨.polynomial 21,[68, 6, 36, 77, 0, 56, 20],⟨areaIndex (0,7,9),true,(128069/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[48, 7, 5, 61, 46, 57, 26],⟨areaIndex (3,7,9),true,(957/8000)⟩⟩, .regular ⟨.polynomial 23,[41, 8, 38, 59, 4, 58, 22],⟨areaIndex (5,7,9),true,(6243/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(6243/50000)⟩, ⟨areaIndex (3,7,9),true,(957/8000)⟩, ⟨areaIndex (0,7,9),true,(128069/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(169353/1000000)⟩, ⟨areaIndex (0,3,7),true,(58953/500000)⟩, ⟨areaIndex (5,8,9),true,(18169/125000)⟩,
   ⟨areaIndex (2,5,8),true,(72293/500000)⟩, ⟨areaIndex (5,7,9),true,(30707/250000)⟩, ⟨areaIndex (3,7,9),true,(24279/250000)⟩,
   ⟨areaIndex (2,4,9),true,(94521/1000000)⟩, ⟨areaIndex (2,5,9),true,(12773/100000)⟩, ⟨areaIndex (3,4,8),true,(51063/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[47, 10, 39, 62, 1, 6, 21],⟨areaIndex (2,5,7),true,(150549/1000000)⟩⟩, .regular ⟨.polynomial 25,[54, 56, 49, 60, 52, 0, 26],⟨areaIndex (2,3,7),true,(53/500)⟩⟩,
   .regular ⟨.polynomial 26,[50, 61, 12, 54, 63, 47, 31],⟨areaIndex (4,7,9),true,(108601/1000000)⟩⟩, .regular ⟨.polynomial 27,[83, 8, 61, 18, 77, 13, 28],⟨areaIndex (0,2,8),true,(92629/500000)⟩⟩,
   .regular ⟨.polynomial 28,[74, 4, 2, 68, 69, 14, 31],⟨areaIndex (1,2,7),true,(23387/250000)⟩⟩, .regular ⟨.polynomial 29,[72, 5, 57, 69, 70, 49, 32],⟨areaIndex (1,4,7),true,(13643/100000)⟩⟩,
   .regular ⟨.polynomial 30,[69, 6, 58, 16, 65, 54, 31],⟨areaIndex (2,3,7),true,(55441/500000)⟩⟩, .regular ⟨.polynomial 31,[83, 46, 22, 19, 80, 49, 32],⟨areaIndex (0,7,8),true,(105231/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[70, 47, 18, 55, 69, 50, 35],⟨areaIndex (2,7,8),true,(105219/1000000)⟩⟩, .regular ⟨.polynomial 33,[71, 48, 59, 63, 2, 14, 30],⟨areaIndex (2,5,7),true,(85627/500000)⟩⟩,
   .regular ⟨.polynomial 34,[87, 84, 21],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 35,[15, 13, 12],⟨areaIndex (0,3,9),true,(457/1250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(457/1250)⟩, ⟨areaIndex (0,3,4),true,(144063/500000)⟩, ⟨areaIndex (2,5,7),true,(85627/500000)⟩,
   ⟨areaIndex (2,7,8),true,(105219/1000000)⟩, ⟨areaIndex (0,7,8),true,(105231/1000000)⟩, ⟨areaIndex (2,3,7),true,(55441/500000)⟩,
   ⟨areaIndex (1,4,7),true,(13643/100000)⟩, ⟨areaIndex (1,2,7),true,(23387/250000)⟩, ⟨areaIndex (0,2,8),true,(92629/500000)⟩,
   ⟨areaIndex (4,7,9),true,(108601/1000000)⟩, ⟨areaIndex (2,3,7),true,(53/500)⟩, ⟨areaIndex (2,5,7),true,(150549/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[86, 4, 24],⟨areaIndex (0,4,7),true,(292339/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 78, 6],⟨areaIndex (1,2,3),true,(29743/100000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 8, 73],⟨areaIndex (1,2,4),true,(161489/500000)⟩⟩, .regular ⟨.polynomial 39,[8, 6, 62],⟨areaIndex (2,3,8),true,(309101/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[75, 7, 28],⟨areaIndex (2,4,8),true,(292327/1000000)⟩⟩, .regular ⟨.polynomial 41,[44, 18, 17],⟨areaIndex (3,5,7),false,(35251/62500)⟩⟩,
   .regular ⟨.polynomial 42,[67, 45, 23],⟨areaIndex (3,8,9),false,(570149/1000000)⟩⟩, .regular ⟨.polynomial 43,[66, 20, 58],⟨areaIndex (3,8,9),true,(489/1600)⟩⟩,
   .regular ⟨.polynomial 44,[37, 32, 62],⟨areaIndex (4,5,7),true,(906/3125)⟩⟩, .regular ⟨.polynomial 45,[33, 18, 60],⟨areaIndex (4,8,9),true,(295709/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[8],⟨areaIndex (1,2,5),true,(29743/100000)⟩⟩, .regular ⟨.polynomial 47,[76],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(29743/100000)⟩, ⟨areaIndex (4,8,9),true,(295709/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(906/3125)⟩, ⟨areaIndex (3,8,9),true,(489/1600)⟩, ⟨areaIndex (3,8,9),false,(570149/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(35251/62500)⟩, ⟨areaIndex (2,4,8),true,(292327/1000000)⟩, ⟨areaIndex (2,3,8),true,(309101/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(161489/500000)⟩, ⟨areaIndex (1,2,3),true,(29743/100000)⟩, ⟨areaIndex (0,4,7),true,(292339/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[86],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 48,[85],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[64, 9, 100, 22, 46, 60],⟨areaIndex (0,8,9),false,(485489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[65, 10, 101, 23, 16, 90],⟨areaIndex (3,4,8),true,(54017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[65, 0, 102, 105, 16, 101],⟨areaIndex (0,8,9),true,(169879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[66, 1, 103, 106, 67, 92],⟨areaIndex (2,4,8),false,(144979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[64, 27, 32, 17, 117, 15, 98],⟨areaIndex (1,2,7),true,(1976/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[65, 9, 2, 105, 107, 75],⟨areaIndex (4,5,8),true,(104577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[65, 25, 97, 1, 114, 28, 109],⟨areaIndex (0,7,8),true,(105363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 82, 39, 17, 120, 119, 117],⟨areaIndex (0,1,8),true,(52737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[62, 13, 24, 93, 95, 85, 82],⟨areaIndex (3,7,9),true,(156401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[63, 3, 41, 18, 9, 10],⟨areaIndex (3,4,8),false,(127907/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(127907/500000)⟩, ⟨areaIndex (3,7,9),true,(156401/1000000)⟩, ⟨areaIndex (0,1,8),true,(52737/500000)⟩,
   ⟨areaIndex (0,7,8),true,(105363/1000000)⟩, ⟨areaIndex (4,5,8),true,(104577/1000000)⟩, ⟨areaIndex (1,2,7),true,(1976/15625)⟩,
   ⟨areaIndex (2,4,8),false,(144979/250000)⟩, ⟨areaIndex (0,8,9),true,(169879/1000000)⟩, ⟨areaIndex (3,4,8),true,(54017/500000)⟩,
   ⟨areaIndex (0,8,9),false,(485489/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[6, 48, 27, 95, 123, 121, 2],⟨areaIndex (0,1,7),true,(54213/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[7, 49, 28, 96, 11, 1],⟨areaIndex (3,4,7),false,(3788/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[20, 80, 85, 87, 124, 122, 1],⟨areaIndex (0,1,8),true,(54223/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[21, 81, 86, 88, 14, 1],⟨areaIndex (3,4,8),false,(245063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[67, 40, 5, 90, 26, 17, 108],⟨areaIndex (1,2,7),true,(164117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[68, 41, 6, 91, 16, 66],⟨areaIndex (4,5,7),false,(116733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[69, 42, 7, 92, 69],⟨areaIndex (5,7,9),false,(3731/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[70, 48, 23, 92, 94, 68],⟨areaIndex (4,8,9),false,(35209/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[25, 83, 9, 91, 125, 40, 64],⟨areaIndex (0,2,7),true,(172383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[26, 84, 10, 92, 107, 51, 55],⟨areaIndex (2,5,7),true,(224721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[27, 85, 11, 93, 94, 51],⟨areaIndex (5,7,9),true,(76537/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 89, 59, 15, 127, 63, 2],⟨areaIndex (0,2,8),true,(209221/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(209221/1000000)⟩, ⟨areaIndex (5,7,9),true,(76537/500000)⟩, ⟨areaIndex (2,5,7),true,(224721/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(172383/1000000)⟩, ⟨areaIndex (4,8,9),false,(35209/62500)⟩, ⟨areaIndex (5,7,9),false,(3731/10000)⟩,
   ⟨areaIndex (4,5,7),false,(116733/200000)⟩, ⟨areaIndex (1,2,7),true,(164117/1000000)⟩, ⟨areaIndex (3,4,8),false,(245063/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(54223/500000)⟩, ⟨areaIndex (3,4,7),false,(3788/15625)⟩, ⟨areaIndex (0,1,7),true,(54213/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[6, 90, 60, 16, 108, 2],⟨areaIndex (2,5,8),true,(37711/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[5, 88, 46, 61, 129, 1, 69],⟨areaIndex (0,2,7),true,(53869/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[6, 89, 47, 62, 110, 1, 60],⟨areaIndex (2,5,7),true,(56417/250000)⟩⟩, .regular ⟨.polynomial 49,[18, 42],⟨areaIndex (0,2,4),true,(89679/125000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 91],⟨areaIndex (0,4,9),true,(705213/1000000)⟩⟩, .regular ⟨.polynomial 51,[44, 95],⟨areaIndex (2,3,5),true,(705069/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[45, 96],⟨areaIndex (2,4,5),true,(705069/1000000)⟩⟩, .regular ⟨.polynomial 53,[132, 129, 27],⟨areaIndex (0,3,4),true,(147017/500000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 121, 49],⟨areaIndex (1,2,3),true,(367999/1000000)⟩⟩, .regular ⟨.polynomial 55,[84, 22, 10],⟨areaIndex (3,5,7),false,(249513/500000)⟩⟩,
   .regular ⟨.polynomial 56,[105, 23, 97],⟨areaIndex (3,8,9),true,(342401/1000000)⟩⟩, .regular ⟨.polynomial 57,[27, 71, 101],⟨areaIndex (4,5,7),true,(58337/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(58337/200000)⟩, ⟨areaIndex (3,8,9),true,(342401/1000000)⟩, ⟨areaIndex (3,5,7),false,(249513/500000)⟩,
   ⟨areaIndex (1,2,3),true,(367999/1000000)⟩, ⟨areaIndex (0,3,4),true,(147017/500000)⟩, ⟨areaIndex (2,4,5),true,(705069/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(705069/1000000)⟩, ⟨areaIndex (0,4,9),true,(705213/1000000)⟩, ⟨areaIndex (0,2,4),true,(89679/125000)⟩,
   ⟨areaIndex (2,5,7),true,(56417/250000)⟩, ⟨areaIndex (0,2,7),true,(53869/250000)⟩, ⟨areaIndex (2,5,8),true,(37711/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 3,[147, 69, 8, 128, 92],⟨areaIndex (0,2,9),true,(97323/1000000)⟩⟩, .regular ⟨.polynomial 4,[38, 122, 129, 7, 94],⟨areaIndex (2,5,9),true,(6717/50000)⟩⟩,
   .regular ⟨.polynomial 58,[138, 45, 136, 7, 100],⟨areaIndex (4,5,8),true,(52609/500000)⟩⟩, .regular ⟨.polynomial 7,[147, 9, 141, 40, 94],⟨areaIndex (0,2,5),true,(150029/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[0, 112, 142, 2, 40],⟨areaIndex (0,5,9),true,(3903/25000)⟩⟩, .regular ⟨.polynomial 60,[114, 18, 113, 107, 7],⟨areaIndex (5,8,9),true,(157863/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[116, 105, 31, 108, 23],⟨areaIndex (3,7,8),true,(108529/1000000)⟩⟩, .regular ⟨.polynomial 11,[7, 106, 64, 109, 24],⟨areaIndex (4,7,8),true,(1559/15625)⟩⟩,
   .regular ⟨.polynomial 62,[145, 51, 142, 52, 28],⟨areaIndex (0,2,8),true,(114119/500000)⟩⟩, .regular ⟨.polynomial 12,[146, 47, 143, 10, 29],⟨areaIndex (0,8,9),true,(242159/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[147, 48, 144, 11, 43],⟨areaIndex (3,4,8),true,(24447/200000)⟩⟩, .regular ⟨.polynomial 14,[132, 115, 9, 122, 98],⟨areaIndex (2,4,9),true,(47641/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(47641/500000)⟩, ⟨areaIndex (3,4,8),true,(24447/200000)⟩, ⟨areaIndex (0,8,9),true,(242159/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(114119/500000)⟩, ⟨areaIndex (4,7,8),true,(1559/15625)⟩, ⟨areaIndex (3,7,8),true,(108529/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(157863/1000000)⟩, ⟨areaIndex (0,5,9),true,(3903/25000)⟩, ⟨areaIndex (0,2,5),true,(150029/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(52609/500000)⟩, ⟨areaIndex (2,5,9),true,(6717/50000)⟩, ⟨areaIndex (0,2,9),true,(97323/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 16,[120, 111, 37, 6, 53],⟨areaIndex (5,7,9),true,(78253/500000)⟩⟩, .regular ⟨.polynomial 26,[121, 132, 11, 125, 134, 13, 49],⟨areaIndex (4,7,9),true,(57421/500000)⟩⟩,
   .regular ⟨.polynomial 30,[137, 1, 126, 12, 133, 122, 99],⟨areaIndex (2,3,7),true,(23237/200000)⟩⟩, .regular ⟨.polynomial 32,[21, 114, 13, 8, 136, 117, 102],⟨areaIndex (2,7,8),true,(109833/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[20, 115, 150, 41, 153, 2, 36],⟨areaIndex (0,7,9),true,(214519/1000000)⟩⟩, .regular ⟨.polynomial 64,[20, 4, 143, 132, 54, 42, 53],⟨areaIndex (1,7,9),true,(17693/100000)⟩⟩,
   .regular ⟨.polynomial 34,[155, 152, 7],⟨areaIndex (0,3,4),true,(61647/200000)⟩⟩, .regular ⟨.polynomial 65,[113, 2, 5],⟨areaIndex (0,4,7),false,(68847/125000)⟩⟩,
   .regular ⟨.polynomial 37,[39, 145, 5],⟨areaIndex (1,2,3),true,(186651/500000)⟩⟩, .regular ⟨.polynomial 39,[6, 5, 14],⟨areaIndex (2,3,8),true,(334547/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[141, 6, 14],⟨areaIndex (2,4,8),true,(302609/1000000)⟩⟩, .regular ⟨.polynomial 66,[132, 16, 125],⟨areaIndex (3,5,7),true,(294529/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(294529/1000000)⟩, ⟨areaIndex (2,4,8),true,(302609/1000000)⟩, ⟨areaIndex (2,3,8),true,(334547/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(186651/500000)⟩, ⟨areaIndex (0,4,7),false,(68847/125000)⟩, ⟨areaIndex (0,3,4),true,(61647/200000)⟩,
   ⟨areaIndex (1,7,9),true,(17693/100000)⟩, ⟨areaIndex (0,7,9),true,(214519/1000000)⟩, ⟨areaIndex (2,7,8),true,(109833/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(23237/200000)⟩, ⟨areaIndex (4,7,9),true,(57421/500000)⟩, ⟨areaIndex (5,7,9),true,(78253/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 41,[111, 49, 11],⟨areaIndex (3,5,7),false,(247797/500000)⟩⟩, .regular ⟨.polynomial 41,[1, 112, 50],⟨areaIndex (5,7,9),false,(357571/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[19, 51, 125],⟨areaIndex (3,8,9),true,(35793/100000)⟩⟩, .regular ⟨.polynomial 44,[24, 19, 129],⟨areaIndex (4,5,7),true,(148997/500000)⟩⟩,
   .regular ⟨.polynomial 67,[113, 14, 15],⟨areaIndex (4,5,7),false,(137803/250000)⟩⟩, .regular ⟨.polynomial 45,[21, 15, 128],⟨areaIndex (4,8,9),true,(153809/500000)⟩⟩,
   .regular ⟨.polynomial 46,[9],⟨areaIndex (1,2,5),true,(186651/500000)⟩⟩, .regular ⟨.polynomial 47,[37],⟨areaIndex (3,4,5),false,(294931/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[37],⟨areaIndex (2,3,4),false,(294931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[131, 10, 167, 24, 32, 127],⟨areaIndex (0,8,9),false,(118727/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[132, 11, 168, 25, 170, 39],⟨areaIndex (4,5,8),true,(53151/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[125, 60, 17, 160, 56, 172, 25],⟨areaIndex (0,7,8),true,(116137/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(116137/1000000)⟩, ⟨areaIndex (4,5,8),true,(53151/500000)⟩, ⟨areaIndex (0,8,9),false,(118727/250000)⟩,
   ⟨areaIndex (2,3,4),false,(294931/1000000)⟩, ⟨areaIndex (3,4,5),false,(294931/1000000)⟩, ⟨areaIndex (1,2,5),true,(186651/500000)⟩,
   ⟨areaIndex (4,8,9),true,(153809/500000)⟩, ⟨areaIndex (4,5,7),false,(137803/250000)⟩, ⟨areaIndex (4,5,7),true,(148997/500000)⟩,
   ⟨areaIndex (3,8,9),true,(35793/100000)⟩, ⟨areaIndex (5,7,9),false,(357571/1000000)⟩, ⟨areaIndex (3,5,7),false,(247797/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[72, 12, 45, 21, 183, 182, 180],⟨areaIndex (0,1,7),true,(112469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[125, 9, 46, 156, 4, 5],⟨areaIndex (3,4,7),false,(109717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[13, 140, 31, 147, 184, 182, 1],⟨areaIndex (0,1,8),true,(111337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[14, 141, 32, 148, 45, 48],⟨areaIndex (2,5,8),true,(2729/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[15, 142, 33, 149, 161, 38, 155],⟨areaIndex (2,8,9),true,(25513/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[16, 143, 34, 150, 9, 3],⟨areaIndex (3,4,8),false,(225419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[17, 144, 35, 151, 150, 29],⟨areaIndex (5,8,9),true,(399/2500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[130, 30, 68, 19, 22, 12, 171],⟨areaIndex (1,2,7),true,(100741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[131, 1, 17, 153, 131],⟨areaIndex (3,8,9),false,(555901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[132, 2, 18, 154, 132],⟨areaIndex (5,8,9),false,(357571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 145, 71, 39, 52, 6, 44],⟨areaIndex (2,5,7),true,(241163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[2, 146, 72, 40, 155, 4],⟨areaIndex (5,7,9),true,(80503/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(80503/500000)⟩, ⟨areaIndex (2,5,7),true,(241163/1000000)⟩, ⟨areaIndex (5,8,9),false,(357571/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(555901/1000000)⟩, ⟨areaIndex (1,2,7),true,(100741/500000)⟩, ⟨areaIndex (5,8,9),true,(399/2500)⟩,
   ⟨areaIndex (3,4,8),false,(225419/1000000)⟩, ⟨areaIndex (2,8,9),true,(25513/250000)⟩, ⟨areaIndex (2,5,8),true,(2729/15625)⟩,
   ⟨areaIndex (0,1,8),true,(111337/1000000)⟩, ⟨areaIndex (3,4,7),false,(109717/500000)⟩, ⟨areaIndex (0,1,7),true,(112469/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[19, 150, 40, 13, 56, 44, 58],⟨areaIndex (0,2,8),true,(129191/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[20, 151, 41, 14, 56, 44, 32],⟨areaIndex (0,8,9),true,(32503/125000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 34],⟨areaIndex (0,2,4),true,(36641/50000)⟩⟩, .regular ⟨.polynomial 50,[15, 150],⟨areaIndex (0,4,9),true,(715987/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[36, 154],⟨areaIndex (2,3,5),true,(709683/1000000)⟩⟩, .regular ⟨.polynomial 52,[37, 155],⟨areaIndex (2,4,5),true,(709683/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[152, 5, 188],⟨areaIndex (2,4,8),false,(106039/200000)⟩⟩, .regular ⟨.polynomial 68,[189, 19, 47],⟨areaIndex (0,4,7),true,(308913/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[150, 190, 6],⟨areaIndex (4,8,9),false,(527113/1000000)⟩⟩, .regular ⟨.polynomial 54,[13, 182, 42],⟨areaIndex (1,2,3),true,(410667/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[145, 83, 10],⟨areaIndex (3,5,7),false,(245547/500000)⟩⟩, .regular ⟨.polynomial 57,[24, 51, 161],⟨areaIndex (4,5,7),true,(149539/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(149539/500000)⟩, ⟨areaIndex (3,5,7),false,(245547/500000)⟩, ⟨areaIndex (1,2,3),true,(410667/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(527113/1000000)⟩, ⟨areaIndex (0,4,7),true,(308913/1000000)⟩, ⟨areaIndex (2,4,8),false,(106039/200000)⟩,
   ⟨areaIndex (2,4,5),true,(709683/1000000)⟩, ⟨areaIndex (2,3,5),true,(709683/1000000)⟩, ⟨areaIndex (0,4,9),true,(715987/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(36641/50000)⟩, ⟨areaIndex (0,8,9),true,(32503/125000)⟩, ⟨areaIndex (0,2,8),true,(129191/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 3,[207, 48, 9, 188, 152],⟨areaIndex (0,2,9),true,(99259/1000000)⟩⟩, .regular ⟨.polynomial 4,[30, 182, 189, 8, 154],⟨areaIndex (2,5,9),true,(72563/500000)⟩⟩,
   .regular ⟨.polynomial 58,[198, 39, 196, 8, 160],⟨areaIndex (4,5,8),true,(106789/1000000)⟩⟩, .regular ⟨.polynomial 7,[207, 10, 201, 32, 154],⟨areaIndex (0,2,5),true,(537/3125)⟩⟩,
   .regular ⟨.polynomial 59,[0, 172, 202, 2, 100],⟨areaIndex (0,5,9),true,(88063/500000)⟩⟩, .regular ⟨.polynomial 60,[174, 17, 173, 167, 6],⟨areaIndex (5,8,9),true,(32383/200000)⟩⟩,
   .regular ⟨.polynomial 61,[42, 165, 91, 168, 40],⟨areaIndex (3,7,8),true,(117281/1000000)⟩⟩, .regular ⟨.polynomial 62,[204, 44, 201, 45, 25],⟨areaIndex (0,2,8),true,(65717/250000)⟩⟩,
   .regular ⟨.polynomial 12,[205, 38, 202, 41, 26],⟨areaIndex (0,8,9),true,(274581/1000000)⟩⟩, .regular ⟨.polynomial 12,[206, 39, 203, 42, 35],⟨areaIndex (3,4,8),true,(32583/250000)⟩⟩,
   .regular ⟨.polynomial 69,[7, 169, 40, 172, 24],⟨areaIndex (4,7,8),true,(53891/500000)⟩⟩, .regular ⟨.polynomial 14,[192, 175, 9, 182, 158],⟨areaIndex (2,4,9),true,(48261/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(48261/500000)⟩, ⟨areaIndex (4,7,8),true,(53891/500000)⟩, ⟨areaIndex (3,4,8),true,(32583/250000)⟩,
   ⟨areaIndex (0,8,9),true,(274581/1000000)⟩, ⟨areaIndex (0,2,8),true,(65717/250000)⟩, ⟨areaIndex (3,7,8),true,(117281/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(32383/200000)⟩, ⟨areaIndex (0,5,9),true,(88063/500000)⟩, ⟨areaIndex (0,2,5),true,(537/3125)⟩,
   ⟨areaIndex (4,5,8),true,(106789/1000000)⟩, ⟨areaIndex (2,5,9),true,(72563/500000)⟩, ⟨areaIndex (0,2,9),true,(99259/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 16,[180, 171, 97, 6, 27],⟨areaIndex (5,7,9),true,(161657/1000000)⟩⟩, .regular ⟨.polynomial 18,[175, 21, 172, 209, 0, 207, 53],⟨areaIndex (5,8,9),true,(32779/200000)⟩⟩,
   .regular ⟨.polynomial 23,[176, 2, 173, 20, 0, 193, 19],⟨areaIndex (5,7,9),true,(85081/500000)⟩⟩, .regular ⟨.polynomial 26,[183, 194, 13, 187, 196, 15, 111],⟨areaIndex (4,7,9),true,(58353/500000)⟩⟩,
   .regular ⟨.polynomial 30,[199, 1, 188, 14, 195, 184, 161],⟨areaIndex (2,3,7),true,(119371/1000000)⟩⟩, .regular ⟨.polynomial 32,[24, 176, 15, 10, 198, 179, 164],⟨areaIndex (2,7,8),true,(56691/500000)⟩⟩,
   .regular ⟨.polynomial 63,[59, 177, 212, 103, 215, 2, 36],⟨areaIndex (0,7,9),true,(239841/1000000)⟩⟩, .regular ⟨.polynomial 64,[21, 4, 205, 194, 48, 104, 115],⟨areaIndex (1,7,9),true,(203559/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[29, 179, 199, 11, 24, 39, 23],⟨areaIndex (0,2,7),true,(47509/200000)⟩⟩, .regular ⟨.polynomial 34,[218, 215, 11],⟨areaIndex (0,3,4),true,(79083/250000)⟩⟩,
   .regular ⟨.polynomial 65,[176, 3, 6],⟨areaIndex (0,4,7),false,(52359/100000)⟩⟩, .regular ⟨.polynomial 71,[217, 177, 14],⟨areaIndex (4,8,9),false,(128139/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(128139/250000)⟩, ⟨areaIndex (0,4,7),false,(52359/100000)⟩, ⟨areaIndex (0,3,4),true,(79083/250000)⟩,
   ⟨areaIndex (0,2,7),true,(47509/200000)⟩, ⟨areaIndex (1,7,9),true,(203559/1000000)⟩, ⟨areaIndex (0,7,9),true,(239841/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(56691/500000)⟩, ⟨areaIndex (2,3,7),true,(119371/1000000)⟩, ⟨areaIndex (4,7,9),true,(58353/500000)⟩,
   ⟨areaIndex (5,7,9),true,(85081/500000)⟩, ⟨areaIndex (5,8,9),true,(32779/200000)⟩, ⟨areaIndex (5,7,9),true,(161657/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 37,[40, 209, 7],⟨areaIndex (1,2,3),true,(413853/1000000)⟩⟩, .regular ⟨.polynomial 40,[204, 7, 14],⟨areaIndex (2,4,8),true,(78541/250000)⟩⟩,
   .regular ⟨.polynomial 66,[195, 19, 188],⟨areaIndex (3,5,7),true,(303281/1000000)⟩⟩, .regular ⟨.polynomial 41,[174, 112, 12],⟨areaIndex (3,5,7),false,(240969/500000)⟩⟩,
   .regular ⟨.polynomial 41,[1, 175, 113],⟨areaIndex (5,7,9),false,(348819/1000000)⟩⟩, .regular ⟨.polynomial 43,[22, 114, 188],⟨areaIndex (3,8,9),true,(183341/500000)⟩⟩,
   .regular ⟨.polynomial 44,[27, 19, 192],⟨areaIndex (4,5,7),true,(307571/1000000)⟩⟩, .regular ⟨.polynomial 67,[176, 15, 16],⟨areaIndex (4,5,7),false,(133923/250000)⟩⟩,
   .regular ⟨.polynomial 45,[21, 16, 191],⟨areaIndex (4,8,9),true,(19843/62500)⟩⟩, .regular ⟨.polynomial 46,[8],⟨areaIndex (1,2,5),true,(413853/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[41],⟨areaIndex (3,4,5),false,(290317/1000000)⟩⟩, .regular ⟨.polynomial 48,[41],⟨areaIndex (2,3,4),false,(290317/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(290317/1000000)⟩, ⟨areaIndex (3,4,5),false,(290317/1000000)⟩, ⟨areaIndex (1,2,5),true,(413853/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(19843/62500)⟩, ⟨areaIndex (4,5,7),false,(133923/250000)⟩, ⟨areaIndex (4,5,7),true,(307571/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(183341/500000)⟩, ⟨areaIndex (5,7,9),false,(348819/1000000)⟩, ⟨areaIndex (3,5,7),false,(240969/500000)⟩,
   ⟨areaIndex (3,5,7),true,(303281/1000000)⟩, ⟨areaIndex (2,4,8),true,(78541/250000)⟩, ⟨areaIndex (1,2,3),true,(413853/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[194, 10, 230, 28, 35, 190],⟨areaIndex (0,8,9),false,(463167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[195, 11, 231, 29, 233, 43],⟨areaIndex (4,5,8),true,(13501/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[192, 5, 29, 232, 196, 26],⟨areaIndex (2,4,8),false,(125799/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[189, 124, 19, 224, 60, 236, 30],⟨areaIndex (0,7,8),true,(121063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[136, 13, 53, 23, 247, 246, 244],⟨areaIndex (0,1,7),true,(56903/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[189, 10, 54, 220, 5, 6],⟨areaIndex (3,4,7),false,(210899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[14, 204, 35, 211, 248, 246, 1],⟨areaIndex (0,1,8),true,(22423/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[15, 205, 36, 212, 50, 56],⟨areaIndex (2,5,8),true,(36697/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[16, 206, 37, 213, 225, 42, 219],⟨areaIndex (2,8,9),true,(21137/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[17, 207, 38, 214, 10, 3],⟨areaIndex (3,4,8),false,(218969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[18, 208, 39, 215, 214, 31],⟨areaIndex (5,8,9),true,(83379/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[194, 32, 132, 20, 22, 13, 235],⟨areaIndex (1,2,7),true,(55649/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(55649/250000)⟩, ⟨areaIndex (5,8,9),true,(83379/500000)⟩, ⟨areaIndex (3,4,8),false,(218969/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(21137/200000)⟩, ⟨areaIndex (2,5,8),true,(36697/200000)⟩, ⟨areaIndex (0,1,8),true,(22423/200000)⟩,
   ⟨areaIndex (3,4,7),false,(210899/1000000)⟩, ⟨areaIndex (0,1,7),true,(56903/500000)⟩, ⟨areaIndex (0,7,8),true,(121063/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(125799/250000)⟩, ⟨areaIndex (4,5,8),true,(13501/125000)⟩, ⟨areaIndex (0,8,9),false,(463167/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[195, 1, 18, 217, 195],⟨areaIndex (5,8,9),false,(348819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[17, 211, 38, 11, 58, 45, 28],⟨areaIndex (0,2,8),true,(282477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[18, 212, 39, 12, 58, 45, 31],⟨areaIndex (0,8,9),true,(35337/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[27, 210, 35, 40, 57, 7, 49],⟨areaIndex (2,5,7),true,(51259/200000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 34],⟨areaIndex (0,2,4),true,(148259/200000)⟩⟩, .regular ⟨.polynomial 50,[13, 212],⟨areaIndex (0,4,9),true,(720913/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[36, 216],⟨areaIndex (2,3,5),true,(44577/62500)⟩⟩, .regular ⟨.polynomial 52,[37, 217],⟨areaIndex (2,4,5),true,(44577/62500)⟩⟩,
   .regular ⟨.polynomial 68,[250, 16, 45],⟨areaIndex (0,4,7),true,(64369/200000)⟩⟩, .regular ⟨.polynomial 1,[211, 251, 6],⟨areaIndex (4,8,9),false,(504441/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 243, 41],⟨areaIndex (1,2,3),true,(434967/1000000)⟩⟩, .regular ⟨.polynomial 57,[21, 48, 221],⟨areaIndex (4,5,7),true,(30879/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(30879/100000)⟩, ⟨areaIndex (1,2,3),true,(434967/1000000)⟩, ⟨areaIndex (4,8,9),false,(504441/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(64369/200000)⟩, ⟨areaIndex (2,4,5),true,(44577/62500)⟩, ⟨areaIndex (2,3,5),true,(44577/62500)⟩,
   ⟨areaIndex (0,4,9),true,(720913/1000000)⟩, ⟨areaIndex (0,2,4),true,(148259/200000)⟩, ⟨areaIndex (2,5,7),true,(51259/200000)⟩,
   ⟨areaIndex (0,8,9),true,(35337/125000)⟩, ⟨areaIndex (0,2,8),true,(282477/1000000)⟩, ⟨areaIndex (5,8,9),false,(348819/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 3,[267, 48, 7, 248, 212],⟨areaIndex (0,2,9),true,(100423/1000000)⟩⟩, .regular ⟨.polynomial 4,[27, 242, 249, 6, 214],⟨areaIndex (2,5,9),true,(30207/200000)⟩⟩,
   .regular ⟨.polynomial 58,[258, 36, 256, 6, 220],⟨areaIndex (4,5,8),true,(54191/500000)⟩⟩, .regular ⟨.polynomial 7,[267, 8, 261, 29, 214],⟨areaIndex (0,2,5),true,(459/2500)⟩⟩,
   .regular ⟨.polynomial 59,[0, 232, 262, 2, 160],⟨areaIndex (0,5,9),true,(93471/500000)⟩⟩, .regular ⟨.polynomial 61,[38, 224, 150, 227, 36],⟨areaIndex (3,7,8),true,(122557/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[263, 33, 260, 36, 20],⟨areaIndex (0,8,9),true,(290579/1000000)⟩⟩, .regular ⟨.polynomial 12,[264, 34, 261, 37, 30],⟨areaIndex (3,4,8),true,(1099/8000)⟩⟩,
   .regular ⟨.polynomial 69,[5, 227, 35, 230, 19],⟨areaIndex (4,7,8),true,(56771/500000)⟩⟩, .regular ⟨.polynomial 14,[250, 233, 7, 240, 216],⟨areaIndex (2,4,9),true,(48601/500000)⟩⟩,
   .regular ⟨.polynomial 17,[18, 264, 232, 17, 52, 266, 47],⟨areaIndex (2,5,8),true,(19733/100000)⟩⟩, .regular ⟨.polynomial 18,[233, 17, 230, 267, 56, 265, 48],⟨areaIndex (5,8,9),true,(174791/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(174791/1000000)⟩, ⟨areaIndex (2,5,8),true,(19733/100000)⟩, ⟨areaIndex (2,4,9),true,(48601/500000)⟩,
   ⟨areaIndex (4,7,8),true,(56771/500000)⟩, ⟨areaIndex (3,4,8),true,(1099/8000)⟩, ⟨areaIndex (0,8,9),true,(290579/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(122557/1000000)⟩, ⟨areaIndex (0,5,9),true,(93471/500000)⟩, ⟨areaIndex (0,2,5),true,(459/2500)⟩,
   ⟨areaIndex (4,5,8),true,(54191/500000)⟩, ⟨areaIndex (2,5,9),true,(30207/200000)⟩, ⟨areaIndex (0,2,9),true,(100423/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 19,[278, 251, 257, 19, 31, 255, 224],⟨areaIndex (0,3,7),true,(126751/1000000)⟩⟩, .regular ⟨.polynomial 23,[235, 3, 232, 17, 1, 252, 34],⟨areaIndex (5,7,9),true,(182087/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[242, 253, 12, 246, 255, 14, 170],⟨areaIndex (4,7,9),true,(29577/250000)⟩⟩, .regular ⟨.polynomial 30,[258, 1, 247, 13, 254, 243, 220],⟨areaIndex (2,3,7),true,(24351/200000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 235, 14, 10, 257, 238, 223],⟨areaIndex (2,7,8),true,(115633/1000000)⟩⟩, .regular ⟨.polynomial 63,[55, 236, 271, 162, 274, 2, 31],⟨areaIndex (0,7,9),true,(10041/40000)⟩⟩,
   .regular ⟨.polynomial 64,[19, 4, 264, 253, 44, 163, 174],⟨areaIndex (1,7,9),true,(220829/1000000)⟩⟩, .regular ⟨.polynomial 70,[26, 238, 258, 12, 22, 34, 21],⟨areaIndex (0,2,7),true,(64417/250000)⟩⟩,
   .regular ⟨.polynomial 34,[277, 274, 12],⟨areaIndex (0,3,4),true,(2587/8000)⟩⟩, .regular ⟨.polynomial 35,[8, 3, 166],⟨areaIndex (0,3,9),true,(534177/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[236, 4, 7],⟨areaIndex (0,4,7),false,(127701/250000)⟩⟩, .regular ⟨.polynomial 71,[277, 237, 16],⟨areaIndex (4,8,9),false,(248279/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(248279/500000)⟩, ⟨areaIndex (0,4,7),false,(127701/250000)⟩, ⟨areaIndex (0,3,9),true,(534177/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(2587/8000)⟩, ⟨areaIndex (0,2,7),true,(64417/250000)⟩, ⟨areaIndex (1,7,9),true,(220829/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(10041/40000)⟩, ⟨areaIndex (2,7,8),true,(115633/1000000)⟩, ⟨areaIndex (2,3,7),true,(24351/200000)⟩,
   ⟨areaIndex (4,7,9),true,(29577/250000)⟩, ⟨areaIndex (5,7,9),true,(182087/1000000)⟩, ⟨areaIndex (0,3,7),true,(126751/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 37,[36, 269, 8],⟨areaIndex (1,2,3),true,(437351/1000000)⟩⟩, .regular ⟨.polynomial 40,[264, 8, 16],⟨areaIndex (2,4,8),true,(12887/40000)⟩⟩,
   .regular ⟨.polynomial 66,[255, 20, 248],⟨areaIndex (3,5,7),true,(308557/1000000)⟩⟩, .regular ⟨.polynomial 41,[234, 172, 13],⟨areaIndex (3,5,7),false,(470013/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[1, 235, 173],⟨areaIndex (5,7,9),false,(343543/1000000)⟩⟩, .regular ⟨.polynomial 43,[23, 174, 248],⟨areaIndex (3,8,9),true,(185979/500000)⟩⟩,
   .regular ⟨.polynomial 44,[27, 21, 252],⟨areaIndex (4,5,7),true,(78731/250000)⟩⟩, .regular ⟨.polynomial 67,[236, 16, 17],⟨areaIndex (4,5,7),false,(104433/200000)⟩⟩,
   .regular ⟨.polynomial 45,[23, 17, 251],⟨areaIndex (4,8,9),true,(6497/20000)⟩⟩, .regular ⟨.polynomial 46,[8],⟨areaIndex (1,2,5),true,(437351/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[39],⟨areaIndex (3,4,5),false,(17923/62500)⟩⟩, .regular ⟨.polynomial 48,[39],⟨areaIndex (2,3,4),false,(17923/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(17923/62500)⟩, ⟨areaIndex (3,4,5),false,(17923/62500)⟩, ⟨areaIndex (1,2,5),true,(437351/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(6497/20000)⟩, ⟨areaIndex (4,5,7),false,(104433/200000)⟩, ⟨areaIndex (4,5,7),true,(78731/250000)⟩,
   ⟨areaIndex (3,8,9),true,(185979/500000)⟩, ⟨areaIndex (5,7,9),false,(343543/1000000)⟩, ⟨areaIndex (3,5,7),false,(470013/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(308557/1000000)⟩, ⟨areaIndex (2,4,8),true,(12887/40000)⟩, ⟨areaIndex (1,2,3),true,(437351/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[254, 10, 290, 46, 35, 250],⟨areaIndex (0,8,9),false,(455047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[255, 11, 291, 47, 293, 41],⟨areaIndex (4,5,8),true,(109227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[252, 5, 31, 292, 256, 28],⟨areaIndex (2,4,8),false,(4871/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[249, 184, 20, 284, 56, 296, 32],⟨areaIndex (0,7,8),true,(123349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[196, 13, 48, 24, 307, 306, 304],⟨areaIndex (0,1,7),true,(115111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[249, 10, 49, 280, 5, 6],⟨areaIndex (3,4,7),false,(101699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[14, 264, 36, 271, 308, 306, 1],⟨areaIndex (0,1,8),true,(56429/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[15, 265, 37, 272, 284, 41, 278],⟨areaIndex (2,8,9),true,(27033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[16, 266, 38, 273, 9, 2],⟨areaIndex (3,4,8),false,(21353/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[252, 31, 190, 18, 20, 11, 293],⟨areaIndex (1,2,7),true,(118583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[253, 34, 16, 275, 253],⟨areaIndex (5,8,9),false,(343543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[15, 269, 38, 9, 54, 43, 27],⟨areaIndex (0,2,8),true,(298421/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(298421/1000000)⟩, ⟨areaIndex (5,8,9),false,(343543/1000000)⟩, ⟨areaIndex (1,2,7),true,(118583/500000)⟩,
   ⟨areaIndex (3,4,8),false,(21353/100000)⟩, ⟨areaIndex (2,8,9),true,(27033/250000)⟩, ⟨areaIndex (0,1,8),true,(56429/500000)⟩,
   ⟨areaIndex (3,4,7),false,(101699/500000)⟩, ⟨areaIndex (0,1,7),true,(115111/1000000)⟩, ⟨areaIndex (0,7,8),true,(123349/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(4871/10000)⟩, ⟨areaIndex (4,5,8),true,(109227/1000000)⟩, ⟨areaIndex (0,8,9),false,(455047/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[16, 270, 39, 10, 54, 43, 30],⟨areaIndex (0,8,9),true,(295449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[25, 268, 34, 40, 53, 38, 47],⟨areaIndex (2,5,7),true,(133679/500000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 33],⟨areaIndex (0,2,4),true,(93229/125000)⟩⟩, .regular ⟨.polynomial 50,[11, 270],⟨areaIndex (0,4,9),true,(723199/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[35, 274],⟨areaIndex (2,3,5),true,(715483/1000000)⟩⟩, .regular ⟨.polynomial 52,[36, 275],⟨areaIndex (2,4,5),true,(715483/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[308, 14, 45],⟨areaIndex (0,4,7),true,(329891/1000000)⟩⟩, .regular ⟨.polynomial 1,[269, 309, 6],⟨areaIndex (4,8,9),false,(61461/125000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 301, 40],⟨areaIndex (1,2,3),true,(451921/1000000)⟩⟩, .regular ⟨.polynomial 57,[19, 48, 279],⟨areaIndex (4,5,7),true,(315769/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[325, 48, 7, 306, 270],⟨areaIndex (0,2,9),true,(101049/1000000)⟩⟩, .regular ⟨.polynomial 4,[25, 300, 307, 6, 272],⟨areaIndex (2,5,9),true,(77243/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(77243/500000)⟩, ⟨areaIndex (0,2,9),true,(101049/1000000)⟩, ⟨areaIndex (4,5,7),true,(315769/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(451921/1000000)⟩, ⟨areaIndex (4,8,9),false,(61461/125000)⟩, ⟨areaIndex (0,4,7),true,(329891/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(715483/1000000)⟩, ⟨areaIndex (2,3,5),true,(715483/1000000)⟩, ⟨areaIndex (0,4,9),true,(723199/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(93229/125000)⟩, ⟨areaIndex (2,5,7),true,(133679/500000)⟩, ⟨areaIndex (0,8,9),true,(295449/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 58,[316, 34, 314, 6, 278],⟨areaIndex (4,5,8),true,(21893/200000)⟩⟩, .regular ⟨.polynomial 7,[325, 8, 319, 27, 272],⟨areaIndex (0,2,5),true,(5951/31250)⟩⟩,
   .regular ⟨.polynomial 59,[0, 290, 320, 2, 218],⟨areaIndex (0,5,9),true,(193231/1000000)⟩⟩, .regular ⟨.polynomial 61,[36, 282, 208, 285, 34],⟨areaIndex (3,7,8),true,(31467/250000)⟩⟩,
   .regular ⟨.polynomial 12,[321, 31, 318, 34, 19],⟨areaIndex (0,8,9),true,(75871/250000)⟩⟩, .regular ⟨.polynomial 12,[322, 32, 319, 35, 28],⟨areaIndex (3,4,8),true,(142409/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[5, 285, 33, 288, 19],⟨areaIndex (4,7,8),true,(29393/250000)⟩⟩, .regular ⟨.polynomial 14,[308, 291, 7, 298, 274],⟨areaIndex (2,4,9),true,(97599/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[18, 322, 290, 17, 51, 324, 45],⟨areaIndex (2,5,8),true,(2569/12500)⟩⟩, .regular ⟨.polynomial 18,[291, 17, 288, 325, 55, 323, 46],⟨areaIndex (5,8,9),true,(181753/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[336, 309, 315, 19, 29, 313, 282],⟨areaIndex (0,3,7),true,(63747/500000)⟩⟩, .regular ⟨.polynomial 23,[293, 3, 290, 17, 1, 310, 32],⟨areaIndex (5,7,9),true,(189939/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(189939/1000000)⟩, ⟨areaIndex (0,3,7),true,(63747/500000)⟩, ⟨areaIndex (5,8,9),true,(181753/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(2569/12500)⟩, ⟨areaIndex (2,4,9),true,(97599/1000000)⟩, ⟨areaIndex (4,7,8),true,(29393/250000)⟩,
   ⟨areaIndex (3,4,8),true,(142409/1000000)⟩, ⟨areaIndex (0,8,9),true,(75871/250000)⟩, ⟨areaIndex (3,7,8),true,(31467/250000)⟩,
   ⟨areaIndex (0,5,9),true,(193231/1000000)⟩, ⟨areaIndex (0,2,5),true,(5951/31250)⟩, ⟨areaIndex (4,5,8),true,(21893/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 26,[300, 311, 12, 304, 313, 14, 228],⟨areaIndex (4,7,9),true,(119377/1000000)⟩⟩, .regular ⟨.polynomial 30,[316, 1, 305, 13, 312, 301, 278],⟨areaIndex (2,3,7),true,(30819/250000)⟩⟩,
   .regular ⟨.polynomial 72,[332, 293, 11, 10, 52, 296, 281],⟨areaIndex (0,7,8),true,(6181/50000)⟩⟩, .regular ⟨.polynomial 32,[22, 294, 15, 11, 316, 297, 282],⟨areaIndex (2,7,8),true,(14631/125000)⟩⟩,
   .regular ⟨.polynomial 63,[55, 295, 330, 221, 333, 3, 31],⟨areaIndex (0,7,9),true,(32619/125000)⟩⟩, .regular ⟨.polynomial 64,[20, 5, 323, 312, 43, 222, 233],⟨areaIndex (1,7,9),true,(232197/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[27, 297, 317, 13, 23, 34, 22],⟨areaIndex (0,2,7),true,(271021/1000000)⟩⟩, .regular ⟨.polynomial 34,[336, 333, 13],⟨areaIndex (0,3,4),true,(328409/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 3, 225],⟨areaIndex (0,3,9),true,(544847/1000000)⟩⟩, .regular ⟨.polynomial 36,[335, 6, 14],⟨areaIndex (0,4,7),true,(20887/62500)⟩⟩,
   .regular ⟨.polynomial 65,[296, 5, 9],⟨areaIndex (0,4,7),false,(15619/31250)⟩⟩, .regular ⟨.polynomial 71,[337, 297, 18],⟨areaIndex (4,8,9),false,(483653/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(483653/1000000)⟩, ⟨areaIndex (0,4,7),false,(15619/31250)⟩, ⟨areaIndex (0,4,7),true,(20887/62500)⟩,
   ⟨areaIndex (0,3,9),true,(544847/1000000)⟩, ⟨areaIndex (0,3,4),true,(328409/1000000)⟩, ⟨areaIndex (0,2,7),true,(271021/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(232197/1000000)⟩, ⟨areaIndex (0,7,9),true,(32619/125000)⟩, ⟨areaIndex (2,7,8),true,(14631/125000)⟩,
   ⟨areaIndex (0,7,8),true,(6181/50000)⟩, ⟨areaIndex (2,3,7),true,(30819/250000)⟩, ⟨areaIndex (4,7,9),true,(119377/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 37,[38, 329, 10],⟨areaIndex (1,2,3),true,(226721/500000)⟩⟩, .regular ⟨.polynomial 40,[324, 9, 18],⟨areaIndex (2,4,8),true,(16381/50000)⟩⟩,
   .regular ⟨.polynomial 66,[315, 22, 308],⟨areaIndex (3,5,7),true,(77967/250000)⟩⟩, .regular ⟨.polynomial 41,[294, 232, 15],⟨areaIndex (3,5,7),false,(462161/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[1, 295, 233],⟨areaIndex (5,7,9),false,(42529/125000)⟩⟩, .regular ⟨.polynomial 43,[25, 234, 308],⟨areaIndex (3,8,9),true,(375269/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[29, 23, 312],⟨areaIndex (4,5,7),true,(320037/1000000)⟩⟩, .regular ⟨.polynomial 67,[296, 18, 19],⟨areaIndex (4,5,7),false,(128311/250000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 19, 311],⟨areaIndex (4,8,9),true,(329949/1000000)⟩⟩, .regular ⟨.polynomial 46,[8],⟨areaIndex (1,2,5),true,(226721/500000)⟩⟩,
   .regular ⟨.polynomial 47,[41],⟨areaIndex (3,4,5),false,(284517/1000000)⟩⟩, .regular ⟨.polynomial 48,[41],⟨areaIndex (2,3,4),false,(284517/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(284517/1000000)⟩, ⟨areaIndex (3,4,5),false,(284517/1000000)⟩, ⟨areaIndex (1,2,5),true,(226721/500000)⟩,
   ⟨areaIndex (4,8,9),true,(329949/1000000)⟩, ⟨areaIndex (4,5,7),false,(128311/250000)⟩, ⟨areaIndex (4,5,7),true,(320037/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(375269/1000000)⟩, ⟨areaIndex (5,7,9),false,(42529/125000)⟩, ⟨areaIndex (3,5,7),false,(462161/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(77967/250000)⟩, ⟨areaIndex (2,4,8),true,(16381/50000)⟩, ⟨areaIndex (1,2,3),true,(226721/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[314, 335, 14, 17, 314],⟨areaIndex (0,2,7),false,(90877/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[315, 11, 351, 49, 315],⟨areaIndex (0,2,8),false,(460957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[316, 12, 352, 50, 39, 312],⟨areaIndex (0,8,9),false,(89909/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[317, 13, 353, 51, 355, 45],⟨areaIndex (4,5,8),true,(110039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[314, 7, 35, 354, 318, 32],⟨areaIndex (2,4,8),false,(118533/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[314, 27, 346, 55, 365, 39, 359],⟨areaIndex (0,5,7),true,(169619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[312, 247, 24, 347, 59, 359, 37],⟨areaIndex (0,7,8),true,(125219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[259, 16, 53, 29, 370, 369, 367],⟨areaIndex (0,1,7),true,(58033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[312, 13, 54, 343, 8, 9],⟨areaIndex (3,4,7),false,(198231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[17, 327, 41, 334, 371, 369, 1],⟨areaIndex (0,1,8),true,(28347/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[18, 328, 42, 335, 347, 46, 341],⟨areaIndex (2,8,9),true,(21949/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[19, 329, 43, 336, 12, 2],⟨areaIndex (3,4,8),false,(209901/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(209901/1000000)⟩, ⟨areaIndex (2,8,9),true,(21949/200000)⟩, ⟨areaIndex (0,1,8),true,(28347/250000)⟩,
   ⟨areaIndex (3,4,7),false,(198231/1000000)⟩, ⟨areaIndex (0,1,7),true,(58033/500000)⟩, ⟨areaIndex (0,7,8),true,(125219/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(169619/1000000)⟩, ⟨areaIndex (2,4,8),false,(118533/250000)⟩, ⟨areaIndex (4,5,8),true,(110039/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(89909/200000)⟩, ⟨areaIndex (0,2,8),false,(460957/1000000)⟩, ⟨areaIndex (0,2,7),false,(90877/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[315, 36, 253, 21, 23, 14, 356],⟨areaIndex (1,2,7),true,(247403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[17, 331, 42, 9, 58, 47, 30],⟨areaIndex (0,2,8),true,(77087/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[18, 332, 43, 10, 58, 47, 33],⟨areaIndex (0,8,9),true,(15189/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[27, 330, 38, 44, 57, 42, 51],⟨areaIndex (2,5,7),true,(137477/500000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 36],⟨areaIndex (0,2,4),true,(749117/1000000)⟩⟩, .regular ⟨.polynomial 51,[37, 335],⟨areaIndex (2,3,5),true,(358449/500000)⟩⟩,
   .regular ⟨.polynomial 52,[38, 336],⟨areaIndex (2,4,5),true,(358449/500000)⟩⟩, .regular ⟨.polynomial 68,[369, 12, 48],⟨areaIndex (0,4,7),true,(335791/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[370, 5, 23],⟨areaIndex (0,4,9),true,(726729/1000000)⟩⟩, .regular ⟨.polynomial 1,[331, 371, 6],⟨areaIndex (4,8,9),false,(483357/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 363, 44],⟨areaIndex (1,2,3),true,(463679/1000000)⟩⟩, .regular ⟨.polynomial 57,[19, 52, 341],⟨areaIndex (4,5,7),true,(320611/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(320611/1000000)⟩, ⟨areaIndex (1,2,3),true,(463679/1000000)⟩, ⟨areaIndex (4,8,9),false,(483357/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(726729/1000000)⟩, ⟨areaIndex (0,4,7),true,(335791/1000000)⟩, ⟨areaIndex (2,4,5),true,(358449/500000)⟩,
   ⟨areaIndex (2,3,5),true,(358449/500000)⟩, ⟨areaIndex (0,2,4),true,(749117/1000000)⟩, ⟨areaIndex (2,5,7),true,(137477/500000)⟩,
   ⟨areaIndex (0,8,9),true,(15189/50000)⟩, ⟨areaIndex (0,2,8),true,(77087/250000)⟩, ⟨areaIndex (1,2,7),true,(247403/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 3,[387, 52, 7, 368, 332],⟨areaIndex (0,2,9),true,(10149/100000)⟩⟩, .regular ⟨.polynomial 4,[27, 362, 369, 7, 334],⟨areaIndex (2,5,9),true,(4901/31250)⟩⟩,
   .regular ⟨.polynomial 7,[386, 8, 380, 28, 333],⟨areaIndex (0,2,5),true,(195099/1000000)⟩⟩, .regular ⟨.polynomial 59,[0, 351, 381, 1, 279],⟨areaIndex (0,5,9),true,(49381/250000)⟩⟩,
   .regular ⟨.polynomial 73,[8, 359, 47, 363, 27],⟨areaIndex (4,7,9),true,(15267/125000)⟩⟩, .regular ⟨.polynomial 61,[38, 344, 270, 347, 36],⟨areaIndex (3,7,8),true,(63999/500000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 345, 1, 348, 37],⟨areaIndex (4,7,8),true,(121021/1000000)⟩⟩, .regular ⟨.polynomial 12,[384, 34, 381, 37, 19],⟨areaIndex (0,8,9),true,(156229/500000)⟩⟩,
   .regular ⟨.polynomial 12,[385, 35, 382, 38, 29],⟨areaIndex (3,4,8),true,(36473/250000)⟩⟩, .regular ⟨.polynomial 14,[370, 353, 7, 360, 336],⟨areaIndex (2,4,9),true,(97869/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[18, 384, 352, 17, 54, 386, 47],⟨areaIndex (2,5,8),true,(212329/1000000)⟩⟩, .regular ⟨.polynomial 18,[353, 14, 350, 387, 59, 385, 48],⟨areaIndex (5,8,9),true,(18787/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(18787/100000)⟩, ⟨areaIndex (2,5,8),true,(212329/1000000)⟩, ⟨areaIndex (2,4,9),true,(97869/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(36473/250000)⟩, ⟨areaIndex (0,8,9),true,(156229/500000)⟩, ⟨areaIndex (4,7,8),true,(121021/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(63999/500000)⟩, ⟨areaIndex (4,7,9),true,(15267/125000)⟩, ⟨areaIndex (0,5,9),true,(49381/250000)⟩,
   ⟨areaIndex (0,2,5),true,(195099/1000000)⟩, ⟨areaIndex (2,5,9),true,(4901/31250)⟩, ⟨areaIndex (0,2,9),true,(10149/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 19,[398, 371, 377, 19, 28, 375, 344],⟨areaIndex (0,3,7),true,(128033/1000000)⟩⟩, .regular ⟨.polynomial 23,[355, 3, 352, 18, 1, 372, 32],⟨areaIndex (5,7,9),true,(39333/200000)⟩⟩,
   .regular ⟨.polynomial 74,[21, 356, 48, 32, 388, 22, 36],⟨areaIndex (4,5,7),true,(65433/200000)⟩⟩, .regular ⟨.polynomial 30,[378, 1, 367, 13, 374, 363, 340],⟨areaIndex (2,3,7),true,(12451/100000)⟩⟩,
   .regular ⟨.polynomial 72,[394, 355, 12, 10, 55, 358, 343],⟨areaIndex (0,7,8),true,(31509/250000)⟩⟩, .regular ⟨.polynomial 32,[23, 356, 15, 11, 378, 359, 344],⟨areaIndex (2,7,8),true,(117989/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[58, 357, 392, 283, 395, 13, 30],⟨areaIndex (0,7,9),true,(268917/1000000)⟩⟩, .regular ⟨.polynomial 64,[20, 5, 385, 374, 45, 284, 295],⟨areaIndex (1,7,9),true,(240873/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[27, 359, 379, 12, 24, 33, 22],⟨areaIndex (0,2,7),true,(70123/250000)⟩⟩, .regular ⟨.polynomial 75,[359, 61, 45],⟨areaIndex (0,2,3),false,(167537/200000)⟩⟩,
   .regular ⟨.polynomial 34,[399, 396, 13],⟨areaIndex (0,3,4),true,(82973/250000)⟩⟩, .regular ⟨.polynomial 35,[10, 4, 288],⟨areaIndex (0,3,9),true,(553351/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(553351/1000000)⟩, ⟨areaIndex (0,3,4),true,(82973/250000)⟩, ⟨areaIndex (0,2,3),false,(167537/200000)⟩,
   ⟨areaIndex (0,2,7),true,(70123/250000)⟩, ⟨areaIndex (1,7,9),true,(240873/1000000)⟩, ⟨areaIndex (0,7,9),true,(268917/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(117989/1000000)⟩, ⟨areaIndex (0,7,8),true,(31509/250000)⟩, ⟨areaIndex (2,3,7),true,(12451/100000)⟩,
   ⟨areaIndex (4,5,7),true,(65433/200000)⟩, ⟨areaIndex (5,7,9),true,(39333/200000)⟩, ⟨areaIndex (0,3,7),true,(128033/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 36,[398, 7, 17],⟨areaIndex (0,4,7),true,(340057/1000000)⟩⟩, .regular ⟨.polynomial 65,[359, 6, 20],⟨areaIndex (0,4,7),false,(122271/250000)⟩⟩,
   .regular ⟨.polynomial 71,[400, 18, 53],⟨areaIndex (0,4,9),true,(735407/1000000)⟩⟩, .regular ⟨.polynomial 71,[401, 361, 19],⟨areaIndex (4,8,9),false,(474679/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[39, 393, 12],⟨areaIndex (1,2,3),true,(464913/1000000)⟩⟩, .regular ⟨.polynomial 40,[388, 11, 22],⟨areaIndex (2,4,8),true,(33201/100000)⟩⟩,
   .regular ⟨.polynomial 66,[379, 24, 372],⟨areaIndex (3,5,7),true,(156999/500000)⟩⟩, .regular ⟨.polynomial 41,[358, 296, 17],⟨areaIndex (3,5,7),false,(91087/200000)⟩⟩,
   .regular ⟨.polynomial 43,[26, 297, 371],⟨areaIndex (3,8,9),true,(377399/1000000)⟩⟩, .regular ⟨.polynomial 67,[358, 28, 19],⟨areaIndex (4,5,7),false,(503759/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[27, 29, 373],⟨areaIndex (4,8,9),true,(336157/1000000)⟩⟩, .regular ⟨.polynomial 46,[6],⟨areaIndex (1,2,5),true,(464913/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(464913/1000000)⟩, ⟨areaIndex (4,8,9),true,(336157/1000000)⟩, ⟨areaIndex (4,5,7),false,(503759/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(377399/1000000)⟩, ⟨areaIndex (3,5,7),false,(91087/200000)⟩, ⟨areaIndex (3,5,7),true,(156999/500000)⟩,
   ⟨areaIndex (2,4,8),true,(33201/100000)⟩, ⟨areaIndex (1,2,3),true,(464913/1000000)⟩, ⟨areaIndex (4,8,9),false,(474679/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(735407/1000000)⟩, ⟨areaIndex (0,4,7),false,(122271/250000)⟩, ⟨areaIndex (0,4,7),true,(340057/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 47,[42],⟨areaIndex (3,4,5),false,(141551/500000)⟩⟩, .regular ⟨.polynomial 48,[42],⟨areaIndex (2,3,4),false,(141551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[376, 397, 13, 17, 376],⟨areaIndex (0,2,7),false,(11213/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[377, 9, 413, 49, 377],⟨areaIndex (0,2,8),false,(456567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[378, 10, 414, 50, 39, 374],⟨areaIndex (0,8,9),false,(89023/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[379, 11, 415, 51, 417, 46],⟨areaIndex (4,5,8),true,(27663/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,5,9, true⟩,[380, 12, 416, 52, 38, 40, 367],⟨areaIndex (5,8,9),false,(335069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[377, 8, 35, 417, 21, 5, 404],⟨areaIndex (2,3,8),false,(542461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[378, 9, 36, 418, 382, 34],⟨areaIndex (2,4,8),false,(93023/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[378, 29, 410, 56, 429, 42, 423],⟨areaIndex (0,5,7),true,(43247/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[376, 311, 26, 411, 60, 423, 38],⟨areaIndex (0,7,8),true,(126523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[323, 16, 55, 31, 434, 433, 431],⟨areaIndex (0,1,7),true,(116721/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(116721/1000000)⟩, ⟨areaIndex (0,7,8),true,(126523/1000000)⟩, ⟨areaIndex (0,5,7),true,(43247/250000)⟩,
   ⟨areaIndex (2,4,8),false,(93023/200000)⟩, ⟨areaIndex (2,3,8),false,(542461/1000000)⟩, ⟨areaIndex (5,8,9),false,(335069/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(27663/250000)⟩, ⟨areaIndex (0,8,9),false,(89023/200000)⟩, ⟨areaIndex (0,2,8),false,(456567/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(11213/25000)⟩, ⟨areaIndex (2,3,4),false,(141551/500000)⟩, ⟨areaIndex (3,4,5),false,(141551/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[376, 33, 56, 407, 10, 11],⟨areaIndex (3,4,7),false,(97403/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[17, 391, 43, 398, 410, 47, 404],⟨areaIndex (2,8,9),true,(110939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[18, 392, 44, 399, 13, 1],⟨areaIndex (3,4,8),false,(207263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[378, 37, 316, 20, 22, 15, 419],⟨areaIndex (1,2,7),true,(255411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[18, 394, 45, 10, 59, 49, 31],⟨areaIndex (0,2,8),true,(158067/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[19, 395, 46, 11, 26, 49, 34],⟨areaIndex (0,8,9),true,(62501/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[26, 393, 49, 47, 59, 43, 52],⟨areaIndex (2,5,7),true,(7021/25000)⟩⟩, .regular ⟨.polynomial 49,[8, 37],⟨areaIndex (0,2,4),true,(375681/500000)⟩⟩,
   .regular ⟨.polynomial 52,[38, 398],⟨areaIndex (2,4,5),true,(717839/1000000)⟩⟩, .regular ⟨.polynomial 68,[431, 10, 50],⟨areaIndex (0,4,7),true,(5321/15625)⟩⟩,
   .regular ⟨.polynomial 1,[432, 4, 23],⟨areaIndex (0,4,9),true,(370831/500000)⟩⟩, .regular ⟨.polynomial 1,[393, 433, 5],⟨areaIndex (4,8,9),false,(59329/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(59329/125000)⟩, ⟨areaIndex (0,4,9),true,(370831/500000)⟩, ⟨areaIndex (0,4,7),true,(5321/15625)⟩,
   ⟨areaIndex (2,4,5),true,(717839/1000000)⟩, ⟨areaIndex (0,2,4),true,(375681/500000)⟩, ⟨areaIndex (2,5,7),true,(7021/25000)⟩,
   ⟨areaIndex (0,8,9),true,(62501/200000)⟩, ⟨areaIndex (0,2,8),true,(158067/500000)⟩, ⟨areaIndex (1,2,7),true,(255411/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(207263/1000000)⟩, ⟨areaIndex (2,8,9),true,(110939/1000000)⟩, ⟨areaIndex (3,4,7),false,(97403/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 54,[8, 425, 44],⟨areaIndex (1,2,3),true,(472921/1000000)⟩⟩, .regular ⟨.polynomial 76,[45, 6, 30],⟨areaIndex (2,3,5),true,(179837/250000)⟩⟩,
   .regular ⟨.polynomial 3,[449, 52, 6, 430, 394],⟨areaIndex (0,2,9),true,(101791/1000000)⟩⟩, .regular ⟨.polynomial 4,[27, 424, 431, 1, 396],⟨areaIndex (2,5,9),true,(158697/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[448, 2, 442, 28, 395],⟨areaIndex (0,2,5),true,(198561/1000000)⟩⟩, .regular ⟨.polynomial 59,[0, 413, 443, 1, 341],⟨areaIndex (0,5,9),true,(200747/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[8, 421, 47, 425, 27],⟨areaIndex (4,7,9),true,(12637/100000)⟩⟩, .regular ⟨.polynomial 12,[444, 32, 441, 34, 16],⟨areaIndex (0,8,9),true,(20011/62500)⟩⟩,
   .regular ⟨.polynomial 12,[445, 33, 442, 35, 27],⟨areaIndex (3,4,8),true,(74543/500000)⟩⟩, .regular ⟨.polynomial 77,[39, 418, 58, 0, 25],⟨areaIndex (4,5,8),true,(4611/40000)⟩⟩,
   .regular ⟨.polynomial 78,[419, 409, 37, 412, 27],⟨areaIndex (3,7,8),true,(130561/1000000)⟩⟩, .regular ⟨.polynomial 69,[1, 410, 36, 413, 28],⟨areaIndex (4,7,8),true,(125297/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(125297/1000000)⟩, ⟨areaIndex (3,7,8),true,(130561/1000000)⟩, ⟨areaIndex (4,5,8),true,(4611/40000)⟩,
   ⟨areaIndex (3,4,8),true,(74543/500000)⟩, ⟨areaIndex (0,8,9),true,(20011/62500)⟩, ⟨areaIndex (4,7,9),true,(12637/100000)⟩,
   ⟨areaIndex (0,5,9),true,(200747/1000000)⟩, ⟨areaIndex (0,2,5),true,(198561/1000000)⟩, ⟨areaIndex (2,5,9),true,(158697/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(101791/1000000)⟩, ⟨areaIndex (2,3,5),true,(179837/250000)⟩, ⟨areaIndex (1,2,3),true,(472921/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 79,[9, 423, 13, 433, 408],⟨areaIndex (2,4,9),true,(99653/1000000)⟩⟩, .regular ⟨.polynomial 17,[18, 447, 415, 17, 55, 449, 47],⟨areaIndex (2,5,8),true,(21871/100000)⟩⟩,
   .regular ⟨.polynomial 18,[416, 15, 413, 450, 60, 448, 48],⟨areaIndex (5,8,9),true,(49027/250000)⟩⟩, .regular ⟨.polynomial 80,[52, 55, 426, 27, 16, 440, 411],⟨areaIndex (1,4,7),true,(10149/50000)⟩⟩,
   .regular ⟨.polynomial 19,[462, 435, 441, 20, 28, 439, 408],⟨areaIndex (0,3,7),true,(64201/500000)⟩⟩, .regular ⟨.polynomial 23,[419, 4, 416, 20, 2, 436, 32],⟨areaIndex (5,7,9),true,(202669/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[9, 433, 45, 437, 429, 60, 18],⟨areaIndex (2,3,7),true,(126279/1000000)⟩⟩, .regular ⟨.polynomial 74,[23, 421, 49, 33, 453, 24, 39],⟨areaIndex (4,5,7),true,(21003/62500)⟩⟩,
   .regular ⟨.polynomial 72,[458, 419, 14, 9, 56, 422, 407],⟨areaIndex (0,7,8),true,(128161/1000000)⟩⟩, .regular ⟨.polynomial 32,[19, 420, 17, 10, 442, 423, 408],⟨areaIndex (2,7,8),true,(119069/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[59, 421, 456, 347, 459, 15, 31],⟨areaIndex (0,7,9),true,(137901/500000)⟩⟩, .regular ⟨.polynomial 64,[22, 5, 449, 438, 47, 348, 359],⟨areaIndex (1,7,9),true,(49597/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(49597/200000)⟩, ⟨areaIndex (0,7,9),true,(137901/500000)⟩, ⟨areaIndex (2,7,8),true,(119069/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(128161/1000000)⟩, ⟨areaIndex (4,5,7),true,(21003/62500)⟩, ⟨areaIndex (2,3,7),true,(126279/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(202669/1000000)⟩, ⟨areaIndex (0,3,7),true,(64201/500000)⟩, ⟨areaIndex (1,4,7),true,(10149/50000)⟩,
   ⟨areaIndex (5,8,9),true,(49027/250000)⟩, ⟨areaIndex (2,5,8),true,(21871/100000)⟩, ⟨areaIndex (2,4,9),true,(99653/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 70,[28, 423, 443, 16, 26, 34, 24],⟨areaIndex (0,2,7),true,(72389/250000)⟩⟩, .regular ⟨.polynomial 75,[423, 62, 47],⟨areaIndex (0,2,3),false,(832787/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[463, 460, 17],⟨areaIndex (0,3,4),true,(167543/500000)⟩⟩, .regular ⟨.polynomial 35,[10, 4, 352],⟨areaIndex (0,3,9),true,(112121/200000)⟩⟩,
   .regular ⟨.polynomial 36,[462, 7, 16],⟨areaIndex (0,4,7),true,(173229/500000)⟩⟩, .regular ⟨.polynomial 65,[423, 6, 22],⟨areaIndex (0,4,7),false,(95593/200000)⟩⟩,
   .regular ⟨.polynomial 71,[464, 22, 55],⟨areaIndex (0,4,9),true,(749333/1000000)⟩⟩, .regular ⟨.polynomial 71,[465, 425, 23],⟨areaIndex (4,8,9),false,(466961/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[40, 457, 13],⟨areaIndex (1,2,3),true,(47469/100000)⟩⟩, .regular ⟨.polynomial 38,[41, 17, 452],⟨areaIndex (1,2,4),true,(551391/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[15, 39, 63],⟨areaIndex (2,3,5),true,(721117/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 13, 24],⟨areaIndex (2,3,8),true,(375909/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(375909/1000000)⟩, ⟨areaIndex (2,3,5),true,(721117/1000000)⟩, ⟨areaIndex (1,2,4),true,(551391/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(47469/100000)⟩, ⟨areaIndex (4,8,9),false,(466961/1000000)⟩, ⟨areaIndex (0,4,9),true,(749333/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(95593/200000)⟩, ⟨areaIndex (0,4,7),true,(173229/500000)⟩, ⟨areaIndex (0,3,9),true,(112121/200000)⟩,
   ⟨areaIndex (0,3,4),true,(167543/500000)⟩, ⟨areaIndex (0,2,3),false,(832787/1000000)⟩, ⟨areaIndex (0,2,7),true,(72389/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 40,[455, 14, 24],⟨areaIndex (2,4,8),true,(168683/500000)⟩⟩, .regular ⟨.polynomial 66,[446, 26, 439],⟨areaIndex (3,5,7),true,(316561/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[425, 363, 20],⟨areaIndex (3,5,7),false,(449431/1000000)⟩⟩, .regular ⟨.polynomial 43,[28, 364, 438],⟨areaIndex (3,8,9),true,(189981/500000)⟩⟩,
   .regular ⟨.polynomial 67,[425, 33, 22],⟨areaIndex (4,5,7),false,(493521/1000000)⟩⟩, .regular ⟨.polynomial 45,[29, 34, 440],⟨areaIndex (4,8,9),true,(344667/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[9],⟨areaIndex (1,2,5),true,(47469/100000)⟩⟩, .regular ⟨.polynomial 47,[8],⟨areaIndex (3,4,5),false,(278883/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[47],⟨areaIndex (2,3,4),false,(282161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[443, 464, 16, 20, 443],⟨areaIndex (0,2,7),false,(442119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[444, 9, 480, 53, 444],⟨areaIndex (0,2,8),false,(451211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[445, 10, 481, 54, 44, 441],⟨areaIndex (0,8,9),false,(54967/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(54967/125000)⟩, ⟨areaIndex (0,2,8),false,(451211/1000000)⟩, ⟨areaIndex (0,2,7),false,(442119/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(282161/1000000)⟩, ⟨areaIndex (3,4,5),false,(278883/1000000)⟩, ⟨areaIndex (1,2,5),true,(47469/100000)⟩,
   ⟨areaIndex (4,8,9),true,(344667/1000000)⟩, ⟨areaIndex (4,5,7),false,(493521/1000000)⟩, ⟨areaIndex (3,8,9),true,(189981/500000)⟩,
   ⟨areaIndex (3,5,7),false,(449431/1000000)⟩, ⟨areaIndex (3,5,7),true,(316561/1000000)⟩, ⟨areaIndex (2,4,8),true,(168683/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,5,9, true⟩,[446, 11, 482, 55, 42, 44, 433],⟨areaIndex (5,8,9),false,(327441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[443, 7, 41, 483, 23, 4, 470],⟨areaIndex (2,3,8),false,(534657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[444, 8, 42, 484, 448, 37],⟨areaIndex (2,4,8),false,(114299/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[444, 32, 476, 59, 495, 46, 489],⟨areaIndex (0,5,7),true,(87799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[388, 14, 57, 33, 499, 498, 496],⟨areaIndex (0,1,7),true,(117229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[441, 33, 58, 472, 8, 9],⟨areaIndex (3,4,7),false,(191929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[15, 456, 43, 463, 492, 2],⟨areaIndex (0,5,8),true,(94069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[16, 457, 44, 464, 476, 51, 470],⟨areaIndex (2,8,9),true,(22417/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[17, 458, 45, 465, 12, 2],⟨areaIndex (3,4,8),false,(203181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[16, 459, 45, 47, 61, 52, 32],⟨areaIndex (0,2,8),true,(161993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[17, 460, 46, 48, 27, 52, 35],⟨areaIndex (0,8,9),true,(160827/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[18, 461, 47, 49, 18],⟨areaIndex (4,5,8),false,(34403/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(34403/125000)⟩, ⟨areaIndex (0,8,9),true,(160827/500000)⟩, ⟨areaIndex (0,2,8),true,(161993/500000)⟩,
   ⟨areaIndex (3,4,8),false,(203181/1000000)⟩, ⟨areaIndex (2,8,9),true,(22417/200000)⟩, ⟨areaIndex (0,5,8),true,(94069/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(191929/1000000)⟩, ⟨areaIndex (0,1,7),true,(117229/1000000)⟩, ⟨areaIndex (0,5,7),true,(87799/500000)⟩,
   ⟨areaIndex (2,4,8),false,(114299/250000)⟩, ⟨areaIndex (2,3,8),false,(534657/1000000)⟩, ⟨areaIndex (5,8,9),false,(327441/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[445, 42, 53, 40, 26, 17, 488],⟨areaIndex (1,2,7),true,(264581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[29, 460, 54, 49, 64, 47, 57],⟨areaIndex (2,5,7),true,(35787/125000)⟩⟩,
   .regular ⟨.polynomial 52,[40, 464],⟨areaIndex (2,4,5),true,(718919/1000000)⟩⟩, .regular ⟨.polynomial 0,[5, 497, 26],⟨areaIndex (0,2,4),true,(47147/62500)⟩⟩,
   .regular ⟨.polynomial 83,[501, 9, 473],⟨areaIndex (0,3,5),true,(280069/1000000)⟩⟩, .regular ⟨.polynomial 1,[499, 6, 23],⟨areaIndex (0,4,9),true,(759321/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[460, 500, 7],⟨areaIndex (4,8,9),false,(465483/1000000)⟩⟩, .regular ⟨.polynomial 76,[48, 5, 29],⟨areaIndex (2,3,5),true,(45571/62500)⟩⟩,
   .regular ⟨.polynomial 3,[515, 55, 4, 496, 460],⟨areaIndex (0,2,9),true,(25591/250000)⟩⟩, .regular ⟨.polynomial 4,[26, 490, 497, 1, 462],⟨areaIndex (2,5,9),true,(161319/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[514, 2, 5, 27, 461],⟨areaIndex (0,2,5),true,(50687/250000)⟩⟩, .regular ⟨.polynomial 59,[0, 479, 6, 1, 407],⟨areaIndex (0,5,9),true,(204947/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(204947/1000000)⟩, ⟨areaIndex (0,2,5),true,(50687/250000)⟩, ⟨areaIndex (2,5,9),true,(161319/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(25591/250000)⟩, ⟨areaIndex (2,3,5),true,(45571/62500)⟩, ⟨areaIndex (4,8,9),false,(465483/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(759321/1000000)⟩, ⟨areaIndex (0,3,5),true,(280069/1000000)⟩, ⟨areaIndex (0,2,4),true,(47147/62500)⟩,
   ⟨areaIndex (2,4,5),true,(718919/1000000)⟩, ⟨areaIndex (2,5,7),true,(35787/125000)⟩, ⟨areaIndex (1,2,7),true,(264581/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 73,[43, 487, 49, 491, 26],⟨areaIndex (4,7,9),true,(32723/250000)⟩⟩, .regular ⟨.polynomial 62,[510, 36, 507, 37, 16],⟨areaIndex (0,2,8),true,(4081/12500)⟩⟩,
   .regular ⟨.polynomial 84,[0, 483, 511, 60, 24],⟨areaIndex (0,5,8),true,(5927/62500)⟩⟩, .regular ⟨.polynomial 85,[509, 61, 0, 38, 28],⟨areaIndex (4,5,8),true,(115983/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[513, 0, 510, 485, 19],⟨areaIndex (0,5,8),true,(19131/200000)⟩⟩, .regular ⟨.polynomial 12,[514, 35, 511, 37, 20],⟨areaIndex (0,8,9),true,(331677/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[515, 36, 512, 38, 30],⟨areaIndex (3,4,8),true,(38313/250000)⟩⟩, .regular ⟨.polynomial 87,[31, 19, 513, 64, 37],⟨areaIndex (0,5,8),false,(18639/62500)⟩⟩,
   .regular ⟨.polynomial 77,[43, 489, 66, 1, 30],⟨areaIndex (4,5,8),true,(30343/250000)⟩⟩, .regular ⟨.polynomial 78,[490, 480, 41, 483, 32],⟨areaIndex (3,7,8),true,(13433/100000)⟩⟩,
   .regular ⟨.polynomial 69,[1, 481, 40, 484, 33],⟨areaIndex (4,7,8),true,(33091/250000)⟩⟩, .regular ⟨.polynomial 79,[14, 494, 17, 504, 479],⟨areaIndex (2,4,9),true,(101807/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(101807/1000000)⟩, ⟨areaIndex (4,7,8),true,(33091/250000)⟩, ⟨areaIndex (3,7,8),true,(13433/100000)⟩,
   ⟨areaIndex (4,5,8),true,(30343/250000)⟩, ⟨areaIndex (0,5,8),false,(18639/62500)⟩, ⟨areaIndex (3,4,8),true,(38313/250000)⟩,
   ⟨areaIndex (0,8,9),true,(331677/1000000)⟩, ⟨areaIndex (0,5,8),true,(19131/200000)⟩, ⟨areaIndex (4,5,8),true,(115983/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(5927/62500)⟩, ⟨areaIndex (0,2,8),true,(4081/12500)⟩, ⟨areaIndex (4,7,9),true,(32723/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 17,[22, 518, 486, 20, 62, 520, 54],⟨areaIndex (2,5,8),true,(225651/1000000)⟩⟩, .regular ⟨.polynomial 18,[487, 19, 484, 521, 67, 519, 55],⟨areaIndex (5,8,9),true,(102637/500000)⟩⟩,
   .regular ⟨.polynomial 88,[23, 523, 18, 520, 41, 6, 39],⟨areaIndex (3,4,5),true,(111969/1000000)⟩⟩, .regular ⟨.polynomial 80,[60, 63, 498, 34, 21, 512, 483],⟨areaIndex (1,4,7),true,(209131/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[490, 4, 487, 25, 2, 507, 37],⟨areaIndex (5,7,9),true,(104351/500000)⟩⟩, .regular ⟨.polynomial 81,[10, 504, 49, 508, 500, 67, 22],⟨areaIndex (2,3,7),true,(130321/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[26, 492, 53, 38, 524, 28, 43],⟨areaIndex (4,5,7),true,(172891/500000)⟩⟩, .regular ⟨.polynomial 72,[26, 490, 19, 9, 63, 493, 478],⟨areaIndex (0,7,8),true,(2043/15625)⟩⟩,
   .regular ⟨.polynomial 32,[24, 491, 22, 10, 513, 494, 479],⟨areaIndex (2,7,8),true,(121371/1000000)⟩⟩, .regular ⟨.polynomial 63,[66, 492, 527, 418, 530, 20, 36],⟨areaIndex (0,7,9),true,(2279/8000)⟩⟩,
   .regular ⟨.polynomial 70,[30, 493, 513, 16, 65, 38, 27],⟨areaIndex (0,2,7),true,(60081/200000)⟩⟩, .regular ⟨.polynomial 75,[493, 68, 50],⟨areaIndex (0,2,3),false,(207163/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(207163/250000)⟩, ⟨areaIndex (0,2,7),true,(60081/200000)⟩, ⟨areaIndex (0,7,9),true,(2279/8000)⟩,
   ⟨areaIndex (2,7,8),true,(121371/1000000)⟩, ⟨areaIndex (0,7,8),true,(2043/15625)⟩, ⟨areaIndex (4,5,7),true,(172891/500000)⟩,
   ⟨areaIndex (2,3,7),true,(130321/1000000)⟩, ⟨areaIndex (5,7,9),true,(104351/500000)⟩, ⟨areaIndex (1,4,7),true,(209131/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(111969/1000000)⟩, ⟨areaIndex (5,8,9),true,(102637/500000)⟩, ⟨areaIndex (2,5,8),true,(225651/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 89,[22, 530, 59],⟨areaIndex (0,2,4),true,(378423/500000)⟩⟩, .regular ⟨.polynomial 34,[534, 531, 18],⟨areaIndex (0,3,4),true,(84813/250000)⟩⟩,
   .regular ⟨.polynomial 90,[535, 21, 507],⟨areaIndex (0,3,5),true,(56331/200000)⟩⟩, .regular ⟨.polynomial 36,[533, 7, 16],⟨areaIndex (0,4,7),true,(89029/250000)⟩⟩,
   .regular ⟨.polynomial 65,[494, 6, 27],⟨areaIndex (0,4,7),false,(46437/100000)⟩⟩, .regular ⟨.polynomial 65,[1, 7, 28],⟨areaIndex (0,4,9),true,(771883/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[536, 496, 24],⟨areaIndex (4,8,9),false,(22773/50000)⟩⟩, .regular ⟨.polynomial 37,[42, 528, 13],⟨areaIndex (1,2,3),true,(243951/500000)⟩⟩,
   .regular ⟨.polynomial 38,[43, 16, 523],⟨areaIndex (1,2,4),true,(70839/125000)⟩⟩, .regular ⟨.polynomial 82,[15, 43, 67],⟨areaIndex (2,3,5),true,(366589/500000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 13, 24],⟨areaIndex (2,3,8),true,(193011/500000)⟩⟩, .regular ⟨.polynomial 91,[526, 45, 16],⟨areaIndex (2,4,5),true,(362539/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(362539/500000)⟩, ⟨areaIndex (2,3,8),true,(193011/500000)⟩, ⟨areaIndex (2,3,5),true,(366589/500000)⟩,
   ⟨areaIndex (1,2,4),true,(70839/125000)⟩, ⟨areaIndex (1,2,3),true,(243951/500000)⟩, ⟨areaIndex (4,8,9),false,(22773/50000)⟩,
   ⟨areaIndex (0,4,9),true,(771883/1000000)⟩, ⟨areaIndex (0,4,7),false,(46437/100000)⟩, ⟨areaIndex (0,4,7),true,(89029/250000)⟩,
   ⟨areaIndex (0,3,5),true,(56331/200000)⟩, ⟨areaIndex (0,3,4),true,(84813/250000)⟩, ⟨areaIndex (0,2,4),true,(378423/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 40,[527, 15, 25],⟨areaIndex (2,4,8),true,(69347/200000)⟩⟩, .regular ⟨.polynomial 66,[518, 27, 511],⟨areaIndex (3,5,7),true,(32033/100000)⟩⟩,
   .regular ⟨.polynomial 41,[497, 435, 21],⟨areaIndex (3,5,7),false,(221699/500000)⟩⟩, .regular ⟨.polynomial 42,[520, 498, 25],⟨areaIndex (3,8,9),false,(510227/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[30, 437, 511],⟨areaIndex (3,8,9),true,(383731/1000000)⟩⟩, .regular ⟨.polynomial 44,[32, 30, 515],⟨areaIndex (4,5,7),true,(21671/62500)⟩⟩,
   .regular ⟨.polynomial 67,[499, 41, 25],⟨areaIndex (4,5,7),false,(241483/500000)⟩⟩, .regular ⟨.polynomial 45,[32, 42, 514],⟨areaIndex (4,8,9),true,(11133/31250)⟩⟩,
   .regular ⟨.polynomial 46,[12],⟨areaIndex (1,2,5),true,(243951/500000)⟩⟩, .regular ⟨.polynomial 47,[30],⟨areaIndex (2,3,5),false,(888031/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[12],⟨areaIndex (3,4,5),false,(133411/500000)⟩⟩, .regular ⟨.polynomial 48,[11],⟨areaIndex (2,3,4),false,(137461/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(137461/500000)⟩, ⟨areaIndex (3,4,5),false,(133411/500000)⟩, ⟨areaIndex (2,3,5),false,(888031/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(243951/500000)⟩, ⟨areaIndex (4,8,9),true,(11133/31250)⟩, ⟨areaIndex (4,5,7),false,(241483/500000)⟩,
   ⟨areaIndex (4,5,7),true,(21671/62500)⟩, ⟨areaIndex (3,8,9),true,(383731/1000000)⟩, ⟨areaIndex (3,8,9),false,(510227/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(221699/500000)⟩, ⟨areaIndex (3,5,7),true,(32033/100000)⟩, ⟨areaIndex (2,4,8),true,(69347/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[518, 539, 20, 25, 518],⟨areaIndex (0,2,7),false,(432461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[519, 12, 555, 47, 519],⟨areaIndex (0,2,8),false,(220921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[520, 13, 556, 48, 53, 516],⟨areaIndex (0,8,9),false,(215161/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,5,9, true⟩,[521, 14, 557, 49, 51, 53, 508],⟨areaIndex (5,8,9),false,(314637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,8, false⟩,[518, 51, 30, 24, 558, 1],⟨areaIndex (0,7,8),false,(98471/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[519, 9, 47, 559, 29, 5, 546],⟨areaIndex (2,3,8),false,(261297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[520, 10, 48, 560, 524, 42],⟨areaIndex (2,4,8),false,(55681/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[520, 37, 552, 66, 571, 56, 28],⟨areaIndex (0,5,7),true,(179629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[516, 47, 43, 19, 8, 9],⟨areaIndex (3,4,8),false,(201367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[2, 46, 36, 548, 9, 0],⟨areaIndex (3,4,7),false,(92329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[19, 532, 48, 539, 31, 2],⟨areaIndex (0,5,8),true,(96751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[20, 533, 49, 540, 552, 61, 546],⟨areaIndex (2,8,9),true,(113697/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(113697/1000000)⟩, ⟨areaIndex (0,5,8),true,(96751/1000000)⟩, ⟨areaIndex (3,4,7),false,(92329/500000)⟩,
   ⟨areaIndex (3,4,8),false,(201367/1000000)⟩, ⟨areaIndex (0,5,7),true,(179629/1000000)⟩, ⟨areaIndex (2,4,8),false,(55681/125000)⟩,
   ⟨areaIndex (2,3,8),false,(261297/500000)⟩, ⟨areaIndex (0,7,8),false,(98471/500000)⟩, ⟨areaIndex (5,8,9),false,(314637/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(215161/500000)⟩, ⟨areaIndex (0,2,8),false,(220921/500000)⟩, ⟨areaIndex (0,2,7),false,(432461/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[21, 534, 50, 541, 13, 2],⟨areaIndex (3,4,8),false,(1549/8000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[18, 535, 50, 52, 36, 62, 38],⟨areaIndex (0,2,8),true,(166993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[19, 536, 51, 53, 32, 62, 40],⟨areaIndex (0,8,9),true,(167101/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[20, 537, 52, 54, 20],⟨areaIndex (4,5,8),false,(128801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[521, 47, 63, 22, 31, 19, 564],⟨areaIndex (1,2,7),true,(276031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[34, 536, 64, 54, 29, 52, 67],⟨areaIndex (2,5,7),true,(7373/25000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 572, 29],⟨areaIndex (0,2,4),true,(773721/1000000)⟩⟩, .regular ⟨.polynomial 83,[576, 8, 548],⟨areaIndex (0,3,5),true,(282751/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[574, 5, 24],⟨areaIndex (0,4,9),true,(391729/500000)⟩⟩, .regular ⟨.polynomial 1,[535, 575, 6],⟨areaIndex (4,8,9),false,(90587/200000)⟩⟩,
   .regular ⟨.polynomial 76,[52, 4, 32],⟨areaIndex (2,3,5),true,(745571/1000000)⟩⟩, .regular ⟨.polynomial 92,[562, 5, 29],⟨areaIndex (2,4,5),true,(11479/15625)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(11479/15625)⟩, ⟨areaIndex (2,3,5),true,(745571/1000000)⟩, ⟨areaIndex (4,8,9),false,(90587/200000)⟩,
   ⟨areaIndex (0,4,9),true,(391729/500000)⟩, ⟨areaIndex (0,3,5),true,(282751/1000000)⟩, ⟨areaIndex (0,2,4),true,(773721/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(7373/25000)⟩, ⟨areaIndex (1,2,7),true,(276031/1000000)⟩, ⟨areaIndex (4,5,8),false,(128801/500000)⟩,
   ⟨areaIndex (0,8,9),true,(167101/500000)⟩, ⟨areaIndex (0,2,8),true,(166993/500000)⟩, ⟨areaIndex (3,4,8),false,(1549/8000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 3,[591, 60, 5, 572, 536],⟨areaIndex (0,2,9),true,(104943/1000000)⟩⟩, .regular ⟨.polynomial 4,[28, 566, 573, 2, 538],⟨areaIndex (2,5,9),true,(41323/250000)⟩⟩,
   .regular ⟨.polynomial 7,[590, 3, 6, 29, 537],⟨areaIndex (0,2,5),true,(4187/20000)⟩⟩, .regular ⟨.polynomial 59,[0, 555, 7, 1, 29],⟨areaIndex (0,5,9),true,(216237/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[48, 563, 54, 567, 27],⟨areaIndex (4,7,9),true,(34461/250000)⟩⟩, .regular ⟨.polynomial 93,[21, 548, 55, 551, 24],⟨areaIndex (5,7,9),true,(54837/250000)⟩⟩,
   .regular ⟨.polynomial 62,[587, 41, 584, 43, 17],⟨areaIndex (0,2,8),true,(7039/20000)⟩⟩, .regular ⟨.polynomial 84,[0, 560, 588, 66, 25],⟨areaIndex (0,5,8),true,(25697/250000)⟩⟩,
   .regular ⟨.polynomial 85,[586, 67, 0, 43, 30],⟨areaIndex (4,5,8),true,(64079/500000)⟩⟩, .regular ⟨.polynomial 86,[590, 0, 587, 562, 20],⟨areaIndex (0,5,8),true,(6639/62500)⟩⟩,
   .regular ⟨.polynomial 12,[591, 38, 588, 41, 21],⟨areaIndex (0,8,9),true,(355423/1000000)⟩⟩, .regular ⟨.polynomial 12,[592, 39, 589, 42, 32],⟨areaIndex (3,4,8),true,(159923/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(159923/1000000)⟩, ⟨areaIndex (0,8,9),true,(355423/1000000)⟩, ⟨areaIndex (0,5,8),true,(6639/62500)⟩,
   ⟨areaIndex (4,5,8),true,(64079/500000)⟩, ⟨areaIndex (0,5,8),true,(25697/250000)⟩, ⟨areaIndex (0,2,8),true,(7039/20000)⟩,
   ⟨areaIndex (5,7,9),true,(54837/250000)⟩, ⟨areaIndex (4,7,9),true,(34461/250000)⟩, ⟨areaIndex (0,5,9),true,(216237/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(4187/20000)⟩, ⟨areaIndex (2,5,9),true,(41323/250000)⟩, ⟨areaIndex (0,2,9),true,(104943/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 87,[33, 20, 590, 70, 40],⟨areaIndex (0,5,8),false,(64393/250000)⟩⟩, .regular ⟨.polynomial 94,[3, 556, 2, 559, 32],⟨areaIndex (5,8,9),true,(217999/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[2, 0, 567, 42, 46],⟨areaIndex (4,5,8),true,(133263/1000000)⟩⟩, .regular ⟨.polynomial 78,[568, 558, 46, 561, 35],⟨areaIndex (3,7,8),true,(140911/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[1, 559, 44, 562, 36],⟨areaIndex (4,7,8),true,(144691/1000000)⟩⟩, .regular ⟨.polynomial 79,[16, 572, 20, 582, 557],⟨areaIndex (2,4,9),true,(26241/250000)⟩⟩,
   .regular ⟨.polynomial 17,[24, 596, 564, 23, 69, 598, 61],⟨areaIndex (2,5,8),true,(9533/40000)⟩⟩, .regular ⟨.polynomial 18,[565, 22, 562, 599, 13, 597, 62],⟨areaIndex (5,8,9),true,(109729/500000)⟩⟩,
   .regular ⟨.polynomial 88,[20, 601, 21, 598, 44, 7, 42],⟨areaIndex (3,4,5),true,(30259/200000)⟩⟩, .regular ⟨.polynomial 23,[567, 3, 564, 21, 1, 584, 38],⟨areaIndex (5,7,9),true,(27639/125000)⟩⟩,
   .regular ⟨.polynomial 81,[10, 581, 53, 585, 577, 73, 24],⟨areaIndex (2,3,7),true,(136547/1000000)⟩⟩, .regular ⟨.polynomial 96,[69, 4, 27, 58, 48, 45, 41],⟨areaIndex (0,4,5),true,(58361/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(58361/500000)⟩, ⟨areaIndex (2,3,7),true,(136547/1000000)⟩, ⟨areaIndex (5,7,9),true,(27639/125000)⟩,
   ⟨areaIndex (3,4,5),true,(30259/200000)⟩, ⟨areaIndex (5,8,9),true,(109729/500000)⟩, ⟨areaIndex (2,5,8),true,(9533/40000)⟩,
   ⟨areaIndex (2,4,9),true,(26241/250000)⟩, ⟨areaIndex (4,7,8),true,(144691/1000000)⟩, ⟨areaIndex (3,7,8),true,(140911/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(133263/1000000)⟩, ⟨areaIndex (5,8,9),true,(217999/1000000)⟩, ⟨areaIndex (0,5,8),false,(64393/250000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 74,[29, 570, 59, 40, 602, 30, 46],⟨areaIndex (4,5,7),true,(365893/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 568, 21, 8, 28, 571, 554],⟨areaIndex (0,7,8),true,(34953/250000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 569, 24, 10, 591, 572, 557],⟨areaIndex (2,7,8),true,(125267/1000000)⟩⟩, .regular ⟨.polynomial 63,[73, 570, 605, 496, 608, 22, 38],⟨areaIndex (0,7,9),true,(152137/500000)⟩⟩,
   .regular ⟨.polynomial 70,[33, 571, 591, 17, 72, 40, 30],⟨areaIndex (0,2,7),true,(321237/1000000)⟩⟩, .regular ⟨.polynomial 75,[571, 75, 53],⟨areaIndex (0,2,3),false,(817247/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[611, 608, 18],⟨areaIndex (0,3,4),true,(345923/1000000)⟩⟩, .regular ⟨.polynomial 36,[609, 5, 14],⟨areaIndex (0,4,7),true,(377503/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[570, 4, 27],⟨areaIndex (0,4,7),false,(438019/1000000)⟩⟩, .regular ⟨.polynomial 65,[1, 5, 28],⟨areaIndex (0,4,9),true,(819621/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[612, 572, 23],⟨areaIndex (4,8,9),false,(215857/500000)⟩⟩, .regular ⟨.polynomial 37,[42, 604, 12],⟨areaIndex (1,2,3),true,(252789/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(252789/500000)⟩, ⟨areaIndex (4,8,9),false,(215857/500000)⟩, ⟨areaIndex (0,4,9),true,(819621/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(438019/1000000)⟩, ⟨areaIndex (0,4,7),true,(377503/1000000)⟩, ⟨areaIndex (0,3,4),true,(345923/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(817247/1000000)⟩, ⟨areaIndex (0,2,7),true,(321237/1000000)⟩, ⟨areaIndex (0,7,9),true,(152137/500000)⟩,
   ⟨areaIndex (2,7,8),true,(125267/1000000)⟩, ⟨areaIndex (0,7,8),true,(34953/250000)⟩, ⟨areaIndex (4,5,7),true,(365893/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 82,[13, 42, 70],⟨areaIndex (2,3,5),true,(751797/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 10, 21],⟨areaIndex (2,3,8),true,(16109/40000)⟩⟩,
   .regular ⟨.polynomial 91,[601, 44, 13],⟨areaIndex (2,4,5),true,(753813/1000000)⟩⟩, .regular ⟨.polynomial 40,[602, 12, 22],⟨areaIndex (2,4,8),true,(181479/500000)⟩⟩,
   .regular ⟨.polynomial 97,[28, 71, 5],⟨areaIndex (3,4,9),true,(5597/50000)⟩⟩, .regular ⟨.polynomial 66,[594, 25, 587],⟨areaIndex (3,5,7),true,(326911/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[573, 73, 22],⟨areaIndex (3,5,8),false,(3208/15625)⟩⟩, .regular ⟨.polynomial 67,[572, 38, 21],⟨areaIndex (4,5,7),false,(115901/250000)⟩⟩,
   .regular ⟨.polynomial 45,[27, 39, 587],⟨areaIndex (4,8,9),true,(75107/200000)⟩⟩, .regular ⟨.polynomial 46,[9],⟨areaIndex (1,2,5),true,(252789/500000)⟩⟩,
   .regular ⟨.polynomial 47,[25],⟨areaIndex (2,3,5),false,(169741/200000)⟩⟩, .regular ⟨.polynomial 47,[10],⟨areaIndex (3,4,5),false,(248203/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(248203/1000000)⟩, ⟨areaIndex (2,3,5),false,(169741/200000)⟩, ⟨areaIndex (1,2,5),true,(252789/500000)⟩,
   ⟨areaIndex (4,8,9),true,(75107/200000)⟩, ⟨areaIndex (4,5,7),false,(115901/250000)⟩, ⟨areaIndex (3,5,8),false,(3208/15625)⟩,
   ⟨areaIndex (3,5,7),true,(326911/1000000)⟩, ⟨areaIndex (3,4,9),true,(5597/50000)⟩, ⟨areaIndex (2,4,8),true,(181479/500000)⟩,
   ⟨areaIndex (2,4,5),true,(753813/1000000)⟩, ⟨areaIndex (2,3,8),true,(16109/40000)⟩, ⟨areaIndex (2,3,5),true,(751797/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 48,[9],⟨areaIndex (2,3,4),false,(246187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[591, 612, 17, 20, 591],⟨areaIndex (0,2,7),false,(205537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,5,9, true⟩,[592, 613, 18, 21, 46, 48, 579],⟨areaIndex (5,7,9),false,(72491/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[593, 11, 629, 44, 593],⟨areaIndex (0,2,8),false,(425619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[590, 47, 24, 20, 21, 11],⟨areaIndex (3,4,7),true,(102189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[591, 8, 42, 631, 591],⟨areaIndex (0,8,9),false,(205801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[592, 9, 43, 632, 24, 5, 619],⟨areaIndex (2,3,8),false,(490457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[593, 10, 44, 633, 597, 37],⟨areaIndex (2,4,8),false,(42133/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[9, 14, 62, 33, 9],⟨areaIndex (2,5,7),false,(385247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[10, 610, 38, 19, 8, 9],⟨areaIndex (3,4,8),false,(35657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,8, false⟩,[3, 42, 31, 35, 18, 46],⟨areaIndex (4,7,8),true,(1161/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 0, 32, 622, 10, 1],⟨areaIndex (3,4,7),false,(31601/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(31601/200000)⟩, ⟨areaIndex (4,7,8),true,(1161/8000)⟩, ⟨areaIndex (3,4,8),false,(35657/200000)⟩,
   ⟨areaIndex (2,5,7),false,(385247/1000000)⟩, ⟨areaIndex (2,4,8),false,(42133/100000)⟩, ⟨areaIndex (2,3,8),false,(490457/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(205801/500000)⟩, ⟨areaIndex (3,4,7),true,(102189/1000000)⟩, ⟨areaIndex (0,2,8),false,(425619/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(72491/250000)⟩, ⟨areaIndex (0,2,7),false,(205537/500000)⟩, ⟨areaIndex (2,3,4),false,(246187/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[4, 1, 33, 623, 13, 39, 17],⟨areaIndex (3,5,7),false,(12793/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[0, 607, 45, 614, 13, 1],⟨areaIndex (3,4,8),false,(171327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[18, 608, 3, 47, 28, 58, 34],⟨areaIndex (0,8,9),true,(362583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[19, 609, 4, 48, 19],⟨areaIndex (4,5,8),false,(225479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,3, false⟩,[29, 607, 59, 5, 33, 645, 604],⟨areaIndex (0,3,7),false,(26203/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,8, false⟩,[30, 608, 60, 6, 643, 11],⟨areaIndex (0,7,8),false,(171479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[31, 609, 61, 7, 27, 47, 64],⟨areaIndex (2,5,7),true,(31539/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,4,5, true⟩,[32, 610, 62, 8, 3, 596],⟨areaIndex (4,5,7),false,(454719/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[646, 42, 9],⟨areaIndex (0,4,7),true,(377937/1000000)⟩⟩, .regular ⟨.polynomial 1,[607, 647, 6],⟨areaIndex (4,8,9),false,(212277/500000)⟩⟩,
   .regular ⟨.polynomial 76,[47, 3, 28],⟨areaIndex (2,3,5),true,(24339/31250)⟩⟩, .regular ⟨.polynomial 98,[634, 44, 12],⟨areaIndex (2,4,8),true,(5678/15625)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(5678/15625)⟩, ⟨areaIndex (2,3,5),true,(24339/31250)⟩, ⟨areaIndex (4,8,9),false,(212277/500000)⟩,
   ⟨areaIndex (0,4,7),true,(377937/1000000)⟩, ⟨areaIndex (4,5,7),false,(454719/1000000)⟩, ⟨areaIndex (2,5,7),true,(31539/100000)⟩,
   ⟨areaIndex (0,7,8),false,(171479/1000000)⟩, ⟨areaIndex (0,3,7),false,(26203/100000)⟩, ⟨areaIndex (4,5,8),false,(225479/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(362583/1000000)⟩, ⟨areaIndex (3,4,8),false,(171327/1000000)⟩, ⟨areaIndex (3,5,7),false,(12793/31250)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 99,[2, 13, 615],⟨areaIndex (4,7,9),false,(186429/1000000)⟩⟩, .regular ⟨.polynomial 100,[42, 31, 8, 25, 13],⟨areaIndex (0,3,5),true,(3041/10000)⟩⟩,
   .regular ⟨.polynomial 101,[41, 12, 652, 21, 43],⟨areaIndex (4,7,8),false,(189467/1000000)⟩⟩, .regular ⟨.polynomial 102,[44, 70, 6, 34, 613],⟨areaIndex (3,4,7),true,(20449/200000)⟩⟩,
   .regular ⟨.polynomial 7,[664, 5, 2, 30, 611],⟨areaIndex (0,2,5),true,(28553/125000)⟩⟩, .regular ⟨.polynomial 103,[0, 35, 3, 10, 30],⟨areaIndex (0,5,7),true,(200993/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[9, 637, 50, 641, 5],⟨areaIndex (0,2,7),true,(2127/6250)⟩⟩, .regular ⟨.polynomial 73,[10, 638, 51, 642, 29],⟨areaIndex (4,7,9),true,(154341/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[1, 626, 2, 53, 23],⟨areaIndex (0,7,8),true,(147509/1000000)⟩⟩, .regular ⟨.polynomial 104,[2, 627, 3, 54, 15],⟨areaIndex (2,5,7),true,(82849/250000)⟩⟩,
   .regular ⟨.polynomial 105,[13, 625, 1, 2, 7],⟨areaIndex (0,7,9),true,(38209/125000)⟩⟩, .regular ⟨.polynomial 93,[5, 626, 0, 629, 17],⟨areaIndex (5,7,9),true,(8587/31250)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(8587/31250)⟩, ⟨areaIndex (0,7,9),true,(38209/125000)⟩, ⟨areaIndex (2,5,7),true,(82849/250000)⟩,
   ⟨areaIndex (0,7,8),true,(147509/1000000)⟩, ⟨areaIndex (4,7,9),true,(154341/1000000)⟩, ⟨areaIndex (0,2,7),true,(2127/6250)⟩,
   ⟨areaIndex (0,5,7),true,(200993/1000000)⟩, ⟨areaIndex (0,2,5),true,(28553/125000)⟩, ⟨areaIndex (3,4,7),true,(20449/200000)⟩,
   ⟨areaIndex (4,7,8),false,(189467/1000000)⟩, ⟨areaIndex (0,3,5),true,(3041/10000)⟩, ⟨areaIndex (4,7,9),false,(186429/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 106,[647, 42, 2, 8, 16],⟨areaIndex (2,3,7),true,(1131/8000)⟩⟩, .regular ⟨.polynomial 107,[0, 1, 644, 43, 28],⟨areaIndex (3,7,9),true,(35951/200000)⟩⟩,
   .regular ⟨.polynomial 108,[4, 629, 645, 632, 35],⟨areaIndex (2,7,8),true,(34029/250000)⟩⟩, .regular ⟨.polynomial 61,[45, 630, 1, 633, 36],⟨areaIndex (3,7,8),true,(81251/500000)⟩⟩,
   .regular ⟨.polynomial 62,[669, 16, 666, 50, 26],⟨areaIndex (0,2,8),true,(51983/125000)⟩⟩, .regular ⟨.polynomial 62,[37, 27, 670, 17, 667],⟨areaIndex (2,3,8),false,(84139/200000)⟩⟩,
   .regular ⟨.polynomial 109,[1, 2, 671, 3, 0],⟨areaIndex (0,7,8),true,(95363/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(95363/500000)⟩, ⟨areaIndex (2,3,8),false,(84139/200000)⟩, ⟨areaIndex (0,2,8),true,(51983/125000)⟩,
   ⟨areaIndex (3,7,8),true,(81251/500000)⟩, ⟨areaIndex (2,7,8),true,(34029/250000)⟩, ⟨areaIndex (3,7,9),true,(35951/200000)⟩,
   ⟨areaIndex (2,3,7),true,(1131/8000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 25)
    (index := areaIndex (0,7,8)) (low := (95363/500000))
    (high := (171479/1000000)) hb52
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmppStage0
