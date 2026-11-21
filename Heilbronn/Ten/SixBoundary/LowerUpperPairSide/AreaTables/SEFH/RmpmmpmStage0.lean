module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmpmStage0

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(23571760559/62500000000)⟩, ⟨areaIndex (4,5,9),false,(411279987123/500000000000)⟩, ⟨areaIndex (3,5,9),false,(808500309/1000000000)⟩,
   ⟨areaIndex (3,4,5),false,(393939/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(471302153/500000000)⟩,
   ⟨areaIndex (1,4,9),false,(832999510431/1000000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(7691235837/10000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(21273/62500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(272822625211/1000000000000)⟩, ⟨areaIndex (1,5,7),true,(12398533987/62500000000)⟩, ⟨areaIndex (1,4,5),true,(415672777243/1000000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(66092770233/500000000000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (7691235837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (272822625211/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (12398533987/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (66092770233/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((-1),[(5,7,8)]), ((-1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (3,4,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,3,5,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,3,4,7,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 4 2 3 5 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 2 4 5 7 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 4 0 1 3 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 4 1 3 5 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 4 5 7 8 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 7 3 4 5 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 7 3 4 5 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 3 5 0 2 4 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 3 5 0 4 7 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 3 5 4 7 8 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 4 9 0 3 5 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 5 8 1 2 3 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 7 8 2 4 5 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 7 9 0 3 4 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 7 9 1 2 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 3 4 5 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,2,4,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,3,4,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,3,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,4,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (2,4,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (3,4,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def terms44 : SignedPoly := [((1),[(0,2,8),(0,7,8)]), ((-1023/1000),[(0,2,8)]), ((1023/1000),[(0,2,7)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 9) (d := 7) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms45 : SignedPoly := [((-1),[(2,5,8),(5,7,8)]), ((1023/1000),[(2,5,8)]), ((-1023/1000),[(2,5,7)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 9) (d := 7) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   clause44_holds S hs,
   clause45_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 14],⟨areaIndex (0,7,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 15],⟨areaIndex (5,7,8),false,(22271/100000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 48, 30],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 31, 20],⟨areaIndex (2,5,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 26, 21],⟨areaIndex (3,4,8),false,(207939/1000000)⟩⟩, .regular ⟨.polynomial 5,[58, 53, 56, 54, 18],⟨areaIndex (0,2,5),true,(95161/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 33, 55, 47, 14],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 7,[47, 40, 46, 41, 16],⟨areaIndex (3,5,7),true,(162431/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[55, 35, 53, 37, 20],⟨areaIndex (4,7,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 9,[57, 24, 55, 25, 19],⟨areaIndex (4,5,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 5, 45, 0, 34],⟨areaIndex (2,4,8),false,(306701/500000)⟩⟩, .regular ⟨.polynomial 11,[6, 12, 34, 1, 35],⟨areaIndex (4,8,9),false,(115757/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(115757/200000)⟩, ⟨areaIndex (2,4,8),false,(306701/500000)⟩, ⟨areaIndex (4,5,8),true,(25703/250000)⟩,
   ⟨areaIndex (4,7,9),true,(25661/250000)⟩, ⟨areaIndex (3,5,7),true,(162431/1000000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩,
   ⟨areaIndex (0,2,5),true,(95161/1000000)⟩, ⟨areaIndex (3,4,8),false,(207939/1000000)⟩, ⟨areaIndex (2,5,8),false,(509577/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (5,7,8),false,(22271/100000)⟩, ⟨areaIndex (0,7,8),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[6, 34, 56, 46, 8],⟨areaIndex (0,3,5),true,(15997/125000)⟩⟩, .regular ⟨.polynomial 13,[53, 3, 51, 35, 16],⟨areaIndex (1,5,8),true,(256303/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[48, 4, 44, 36, 17],⟨areaIndex (2,5,8),true,(32201/100000)⟩⟩, .regular ⟨.polynomial 15,[7, 5, 37, 33, 18],⟨areaIndex (5,7,8),true,(108257/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[34, 30, 7, 0, 16],⟨areaIndex (4,7,8),true,(4913/50000)⟩⟩, .regular ⟨.polynomial 17,[63, 2, 61, 45, 14],⟨areaIndex (4,5,8),true,(54843/500000)⟩⟩,
   .regular ⟨.polynomial 18,[40, 33, 37, 0, 13],⟨areaIndex (5,8,9),true,(271951/1000000)⟩⟩, .regular ⟨.polynomial 19,[12, 42, 64, 50, 30],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[61, 36, 56, 0, 26],⟨areaIndex (2,5,9),true,(53993/500000)⟩⟩, .regular ⟨.polynomial 21,[37, 35, 12, 2, 9],⟨areaIndex (5,7,9),true,(159741/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[56, 68, 44, 71, 54, 70, 18],⟨areaIndex (0,3,4),true,(57637/200000)⟩⟩, .regular ⟨.polynomial 23,[41, 64, 1, 66, 14, 65, 24],⟨areaIndex (1,2,7),true,(5111/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(5111/50000)⟩, ⟨areaIndex (0,3,4),true,(57637/200000)⟩, ⟨areaIndex (5,7,9),true,(159741/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(53993/500000)⟩, ⟨areaIndex (2,4,9),true,(93141/1000000)⟩, ⟨areaIndex (5,8,9),true,(271951/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(54843/500000)⟩, ⟨areaIndex (4,7,8),true,(4913/50000)⟩, ⟨areaIndex (5,7,8),true,(108257/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(32201/100000)⟩, ⟨areaIndex (1,5,8),true,(256303/1000000)⟩, ⟨areaIndex (0,3,5),true,(15997/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[76, 53, 63, 73, 74, 59, 32],⟨areaIndex (0,3,7),true,(58953/500000)⟩⟩, .regular ⟨.polynomial 25,[65, 54, 62, 60, 64, 55, 33],⟨areaIndex (3,5,7),true,(46527/250000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 6, 40, 56, 7, 55, 15],⟨areaIndex (5,7,9),true,(162889/1000000)⟩⟩, .regular ⟨.polynomial 27,[51, 53, 9, 60, 49, 56, 22],⟨areaIndex (2,5,7),true,(26929/125000)⟩⟩,
   .regular ⟨.polynomial 28,[52, 53, 49, 57, 51, 0, 29],⟨areaIndex (2,3,7),true,(94383/1000000)⟩⟩, .regular ⟨.polynomial 29,[78, 51, 57, 16, 75, 63, 32],⟨areaIndex (0,2,8),true,(397551/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[79, 52, 58, 17, 76, 64, 27],⟨areaIndex (3,4,5),true,(61467/200000)⟩⟩, .regular ⟨.polynomial 30,[78, 53, 14, 18, 77, 5, 34],⟨areaIndex (0,7,8),true,(70861/500000)⟩⟩,
   .regular ⟨.polynomial 31,[46, 1, 47, 6, 23, 54, 34],⟨areaIndex (4,7,8),true,(111381/1000000)⟩⟩, .regular ⟨.polynomial 32,[20, 48, 55, 78, 77, 56, 34],⟨areaIndex (0,3,8),true,(132387/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 20, 73, 19, 10, 56, 32],⟨areaIndex (1,2,3),true,(28577/100000)⟩⟩, .regular ⟨.polynomial 34,[65, 49, 14, 2, 15, 19, 36],⟨areaIndex (2,7,8),true,(21069/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(21069/200000)⟩, ⟨areaIndex (1,2,3),true,(28577/100000)⟩, ⟨areaIndex (0,3,8),true,(132387/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(111381/1000000)⟩, ⟨areaIndex (0,7,8),true,(70861/500000)⟩, ⟨areaIndex (3,4,5),true,(61467/200000)⟩,
   ⟨areaIndex (0,2,8),true,(397551/1000000)⟩, ⟨areaIndex (2,3,7),true,(94383/1000000)⟩, ⟨areaIndex (2,5,7),true,(26929/125000)⟩,
   ⟨areaIndex (5,7,9),true,(162889/1000000)⟩, ⟨areaIndex (3,5,7),true,(46527/250000)⟩, ⟨areaIndex (0,3,7),true,(58953/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[13, 50, 82, 56, 2, 27, 31],⟨areaIndex (0,7,9),true,(235833/1000000)⟩⟩, .regular ⟨.polynomial 36,[2, 10, 77, 62, 79, 57, 42],⟨areaIndex (1,7,9),true,(6111/50000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 52, 20, 58, 60, 29, 38],⟨areaIndex (3,4,8),true,(64071/500000)⟩⟩, .regular ⟨.polynomial 38,[51, 9, 85],⟨areaIndex (2,4,8),false,(195513/500000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 86, 1],⟨areaIndex (0,3,4),true,(353529/1000000)⟩⟩, .regular ⟨.polynomial 40,[16, 4, 61],⟨areaIndex (0,3,9),true,(446739/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[88, 10, 9],⟨areaIndex (0,4,7),true,(346103/1000000)⟩⟩, .regular ⟨.polynomial 42,[72, 7, 10],⟨areaIndex (2,4,8),true,(154863/500000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 66, 26],⟨areaIndex (3,4,5),true,(82707/250000)⟩⟩, .support 44 ⟨areaIndex (0,2,8), areaIndex (0,7,8), areaIndex (0,2,7), (1023/1000)⟩ [15, 44] ⟨areaIndex (0,2,7),true,(288627/1000000)⟩,
   .support 45 ⟨areaIndex (2,5,8), areaIndex (5,7,8), areaIndex (2,5,7), (1023/1000)⟩ [31, 44] ⟨areaIndex (2,5,7),true,(251907/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[59, 76, 4, 1, 5, 78, 70],⟨areaIndex (3,7,9),true,(32579/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(32579/250000)⟩, ⟨areaIndex (2,5,7),true,(251907/1000000)⟩, ⟨areaIndex (0,2,7),true,(288627/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(82707/250000)⟩, ⟨areaIndex (2,4,8),true,(154863/500000)⟩, ⟨areaIndex (0,4,7),true,(346103/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(446739/1000000)⟩, ⟨areaIndex (0,3,4),true,(353529/1000000)⟩, ⟨areaIndex (2,4,8),false,(195513/500000)⟩,
   ⟨areaIndex (3,4,8),true,(64071/500000)⟩, ⟨areaIndex (1,7,9),true,(6111/50000)⟩, ⟨areaIndex (0,7,9),true,(235833/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[60, 4, 94, 18, 7, 83],⟨areaIndex (3,4,8),true,(68349/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,5, false⟩,[56, 1, 11, 88, 87, 4, 65],⟨areaIndex (4,5,7),true,(197257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[54, 0, 3, 79, 30, 66],⟨areaIndex (4,7,9),true,(114893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, true⟩,[55, 1, 4, 80, 30, 52],⟨areaIndex (5,7,9),false,(159679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[12, 19, 16, 81, 83, 75, 71],⟨areaIndex (3,7,9),true,(137237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[56, 35, 75, 4, 0, 2, 1],⟨areaIndex (7,8,9),false,(8971/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(8971/100000)⟩, ⟨areaIndex (3,7,9),true,(137237/1000000)⟩, ⟨areaIndex (5,7,9),false,(159679/500000)⟩,
   ⟨areaIndex (4,7,9),true,(114893/1000000)⟩, ⟨areaIndex (4,5,7),true,(197257/500000)⟩, ⟨areaIndex (3,4,8),true,(68349/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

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
  exact false_of_endpoints (l := 68) (u := 0)
    (index := areaIndex (7,8,9)) (low := (93/1000))
    (high := (8971/100000)) hb5
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmpmStage0
