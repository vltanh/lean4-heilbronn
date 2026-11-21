module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpmpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmpmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((12389/100000),(621319/1000000)), ((106151/1000000),(299233/1000000)), ((93/250),(881847/1000000)), ((416177/1000000),(907/1000)), ((106151/1000000),(299233/1000000)), ((603047/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((145031/500000),(733481/1000000)), ((183973/1000000),(329017/500000)), ((216207/500000),(907/1000)), ((171639/500000),(86201/100000)), ((278773/500000),(1)), ((119889/1000000),(591763/1000000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (4,7,9) true,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false, Bracket.fact (0,2,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,2,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(270764908907/500000000000)⟩, ⟨areaIndex (3,5,9),false,(414129611/500000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (2,4,9),false,(785319601787/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(123576427/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(869125043/1000000000)⟩, ⟨areaIndex (1,3,5),false,(990127957/1000000000)⟩, ⟨areaIndex (1,3,4),false,(893849/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(741748907/1000000000)⟩, ⟨areaIndex (0,3,5),false,(87611/100000)⟩,
   ⟨areaIndex (0,1,4),false,(299233/1000000)⟩, ⟨areaIndex (0,1,3),false,(706804182673/1000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(106151/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(11978101553/62500000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(106151/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(700767/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(206822965169/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(106151/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (270764908907/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (414129611/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (785319601787/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123576427/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869125043/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990127957/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (893849/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (741748907/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (87611/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (706804182673/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (106151/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (11978101553/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (106151/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (206822965169/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (106151/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (4,5,9) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,1,3,7,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 0 3 5 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 5 0 2 4 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 3 8 4 5 7 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 9 1 3 7 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 1 2 3 4

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 1 3 5 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,2,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,3,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,5,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,7,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (4,5,7,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (5,7,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((-1),[(2,4,9),(4,5,9)]), ((1023/1000),[(2,4,9)]), ((-1023/1000),[(2,5,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,1,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,2,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,5,8) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,4,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 0 3 1 4 7 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 0 3 1 5 7 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 4 7 1 2 3 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,3,4,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,3,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,3,5,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (3,4,7,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (3,5,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (3,5,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation56 : Relation := .fan (2,3,5) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def terms59 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms60 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms61 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation62 : Relation := .fan (0,2,3) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 4 8 0 2 3 5

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 7 9 0 2 4 5

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 7 9 1 2 3 5

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,4,7,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (0,3,9) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 0 3 1 7 8 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (0,3,7,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,1,3,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   clause59_holds S hs,
   clause60_holds S hs,
   clause61_holds S hs,
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 41, 27],⟨areaIndex (1,4,8),false,(707849/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 22, 15],⟨areaIndex (3,5,7),false,(32113/50000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 27, 16],⟨areaIndex (3,7,9),false,(22813/50000)⟩⟩, .regular ⟨.polynomial 2,[4, 27, 23],⟨areaIndex (5,8,9),false,(32113/50000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 20, 18],⟨areaIndex (4,5,7),false,(35553/100000)⟩⟩, .regular ⟨.polynomial 4,[64, 48, 63, 50, 18],⟨areaIndex (1,2,4),true,(26543/250000)⟩⟩,
   .regular ⟨.polynomial 5,[65, 48, 63, 51, 19],⟨areaIndex (1,2,5),true,(1618/15625)⟩⟩, .regular ⟨.polynomial 6,[50, 44, 48, 46, 6],⟨areaIndex (1,3,7),true,(3259/31250)⟩⟩,
   .regular ⟨.polynomial 7,[2, 42, 52, 44, 11],⟨areaIndex (1,2,3),true,(47379/500000)⟩⟩, .regular ⟨.polynomial 8,[2, 43, 53, 44, 18],⟨areaIndex (2,5,9),true,(26719/250000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 38, 2, 46, 18],⟨areaIndex (2,3,7),true,(27637/250000)⟩⟩, .regular ⟨.polynomial 10,[2, 34, 53, 45, 16],⟨areaIndex (1,3,9),true,(134973/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(134973/1000000)⟩, ⟨areaIndex (2,3,7),true,(27637/250000)⟩, ⟨areaIndex (2,5,9),true,(26719/250000)⟩,
   ⟨areaIndex (1,2,3),true,(47379/500000)⟩, ⟨areaIndex (1,3,7),true,(3259/31250)⟩, ⟨areaIndex (1,2,5),true,(1618/15625)⟩,
   ⟨areaIndex (1,2,4),true,(26543/250000)⟩, ⟨areaIndex (4,5,7),false,(35553/100000)⟩, ⟨areaIndex (5,8,9),false,(32113/50000)⟩,
   ⟨areaIndex (3,7,9),false,(22813/50000)⟩, ⟨areaIndex (3,5,7),false,(32113/50000)⟩, ⟨areaIndex (1,4,8),false,(707849/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[54, 34, 4, 36, 10],⟨areaIndex (1,3,8),true,(115593/1000000)⟩⟩, .regular ⟨.polynomial 12,[48, 35, 2, 37, 11],⟨areaIndex (2,3,8),true,(116499/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 42, 57, 46, 20],⟨areaIndex (1,4,7),true,(109067/1000000)⟩⟩, .regular ⟨.polynomial 14,[72, 50, 66, 8, 22],⟨areaIndex (0,2,5),true,(23591/250000)⟩⟩,
   .regular ⟨.polynomial 15,[58, 30, 54, 41, 17],⟨areaIndex (1,5,7),true,(71241/500000)⟩⟩, .regular ⟨.polynomial 16,[52, 31, 7, 42, 18],⟨areaIndex (2,5,7),true,(56963/500000)⟩⟩,
   .regular ⟨.polynomial 17,[46, 32, 43, 34, 15],⟨areaIndex (4,5,7),true,(113737/1000000)⟩⟩, .regular ⟨.polynomial 18,[45, 33, 42, 35, 19],⟨areaIndex (3,7,9),true,(83549/500000)⟩⟩,
   .regular ⟨.polynomial 19,[71, 51, 44, 75, 69, 53, 26],⟨areaIndex (0,5,8),true,(30763/250000)⟩⟩, .regular ⟨.polynomial 20,[76, 45, 52, 72, 74, 50, 26],⟨areaIndex (0,4,8),true,(127431/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[36, 49, 38, 46, 40, 44, 17],⟨areaIndex (3,8,9),true,(24327/200000)⟩⟩, .regular ⟨.polynomial 22,[45, 61, 60, 46, 10, 37, 19],⟨areaIndex (1,3,7),true,(144981/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(144981/1000000)⟩, ⟨areaIndex (3,8,9),true,(24327/200000)⟩, ⟨areaIndex (0,4,8),true,(127431/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(30763/250000)⟩, ⟨areaIndex (3,7,9),true,(83549/500000)⟩, ⟨areaIndex (4,5,7),true,(113737/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(56963/500000)⟩, ⟨areaIndex (1,5,7),true,(71241/500000)⟩, ⟨areaIndex (0,2,5),true,(23591/250000)⟩,
   ⟨areaIndex (1,4,7),true,(109067/1000000)⟩, ⟨areaIndex (2,3,8),true,(116499/1000000)⟩, ⟨areaIndex (1,3,8),true,(115593/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[15, 41, 60, 61, 18, 46, 32],⟨areaIndex (2,7,8),true,(11639/125000)⟩⟩, .regular ⟨.polynomial 24,[48, 62, 63, 47, 13, 40, 32],⟨areaIndex (7,8,9),true,(11983/125000)⟩⟩,
   .regular ⟨.polynomial 25,[80, 73, 1],⟨areaIndex (0,2,8),true,(34889/125000)⟩⟩, .regular ⟨.polynomial 26,[76, 5, 54],⟨areaIndex (0,3,4),true,(313431/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[77, 7, 52],⟨areaIndex (0,3,5),true,(77263/250000)⟩⟩, .regular ⟨.polynomial 28,[14, 66, 46],⟨areaIndex (1,4,8),true,(295067/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[35, 34, 53],⟨areaIndex (2,5,9),false,(76571/100000)⟩⟩, .regular ⟨.polynomial 30,[63, 6, 48],⟨areaIndex (2,4,8),true,(34889/125000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 7, 47],⟨areaIndex (2,5,8),true,(150019/500000)⟩⟩, .regular ⟨.polynomial 32,[34, 13, 47],⟨areaIndex (3,5,7),false,(284081/500000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 50, 48],⟨areaIndex (4,5,9),true,(299737/1000000)⟩⟩, .regular ⟨.polynomial 34,[50, 49, 9],⟨areaIndex (5,8,9),true,(35233/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(35233/125000)⟩, ⟨areaIndex (4,5,9),true,(299737/1000000)⟩, ⟨areaIndex (3,5,7),false,(284081/500000)⟩,
   ⟨areaIndex (2,5,8),true,(150019/500000)⟩, ⟨areaIndex (2,4,8),true,(34889/125000)⟩, ⟨areaIndex (2,5,9),false,(76571/100000)⟩,
   ⟨areaIndex (1,4,8),true,(295067/1000000)⟩, ⟨areaIndex (0,3,5),true,(77263/250000)⟩, ⟨areaIndex (0,3,4),true,(313431/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(34889/125000)⟩, ⟨areaIndex (7,8,9),true,(11983/125000)⟩, ⟨areaIndex (2,7,8),true,(11639/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 35 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [66, 36] ⟨areaIndex (2,5,9),true,(13131/100000)⟩, .regular ⟨.polynomial 36,[66],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 36,[73],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 37,[75],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[51, 64, 19, 89, 98, 48, 80],⟨areaIndex (1,4,8),false,(681547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[52, 65, 20, 90, 98, 48],⟨areaIndex (1,5,8),false,(15401/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[52, 16, 88, 89, 90, 61, 7],⟨areaIndex (4,5,7),true,(2973/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[51, 71, 28, 19, 87, 77, 73],⟨areaIndex (2,7,9),true,(3849/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[52, 71, 14, 31, 57, 56],⟨areaIndex (0,1,8),false,(290279/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[53, 72, 15, 32, 102, 16, 93],⟨areaIndex (0,5,8),true,(1027/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[5, 63, 83, 31, 37, 82, 32],⟨areaIndex (2,3,7),true,(90003/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[5, 62, 84, 30, 35, 70, 24],⟨areaIndex (3,7,9),true,(192371/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(192371/1000000)⟩, ⟨areaIndex (2,3,7),true,(90003/500000)⟩, ⟨areaIndex (0,5,8),true,(1027/6250)⟩,
   ⟨areaIndex (0,1,8),false,(290279/500000)⟩, ⟨areaIndex (2,7,9),true,(3849/31250)⟩, ⟨areaIndex (4,5,7),true,(2973/25000)⟩,
   ⟨areaIndex (1,5,8),false,(15401/20000)⟩, ⟨areaIndex (1,4,8),false,(681547/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,5,9),true,(13131/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[54, 76, 80, 1, 41, 90, 88],⟨areaIndex (1,5,7),true,(16727/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[55, 77, 81, 2, 9, 10],⟨areaIndex (4,5,7),false,(3791/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[12, 74, 17, 36, 12],⟨areaIndex (2,5,8),false,(697501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 66, 26, 33, 110, 108, 107],⟨areaIndex (0,1,7),true,(6169/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[18, 67, 74, 76, 75, 4],⟨areaIndex (3,8,9),true,(72543/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[54, 67, 5, 78, 88, 16],⟨areaIndex (2,5,7),true,(30539/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[55, 18, 1, 78, 55],⟨areaIndex (5,8,9),false,(295087/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,3,4, true⟩,[55, 69, 71, 12, 16, 57],⟨areaIndex (3,4,7),false,(254091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[1, 30, 70, 71, 40, 29, 108],⟨areaIndex (0,2,7),true,(122549/1000000)⟩⟩, .regular ⟨.polynomial 38,[79, 31],⟨areaIndex (3,5,9),true,(347857/500000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 105, 95],⟨areaIndex (0,1,8),true,(15469/50000)⟩⟩, .regular ⟨.polynomial 40,[2, 106, 34],⟨areaIndex (0,2,8),true,(308661/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(308661/1000000)⟩, ⟨areaIndex (0,1,8),true,(15469/50000)⟩, ⟨areaIndex (3,5,9),true,(347857/500000)⟩,
   ⟨areaIndex (0,2,7),true,(122549/1000000)⟩, ⟨areaIndex (3,4,7),false,(254091/500000)⟩, ⟨areaIndex (5,8,9),false,(295087/500000)⟩,
   ⟨areaIndex (2,5,7),true,(30539/250000)⟩, ⟨areaIndex (3,8,9),true,(72543/500000)⟩, ⟨areaIndex (0,1,7),true,(6169/50000)⟩,
   ⟨areaIndex (2,5,8),false,(697501/1000000)⟩, ⟨areaIndex (4,5,7),false,(3791/15625)⟩, ⟨areaIndex (1,5,7),true,(16727/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[109, 14, 84],⟨areaIndex (0,3,5),true,(4379/12500)⟩⟩, .regular ⟨.polynomial 42,[12, 98, 76],⟨areaIndex (1,5,8),true,(35327/100000)⟩⟩,
   .regular ⟨.polynomial 43,[94, 18, 78],⟨areaIndex (2,4,9),true,(19323/62500)⟩⟩, .regular ⟨.polynomial 3,[20, 79, 77],⟨areaIndex (4,5,9),true,(7623/25000)⟩⟩,
   .regular ⟨.polynomial 4,[123, 107, 122, 55, 77],⟨areaIndex (1,2,4),true,(26609/250000)⟩⟩, .regular ⟨.polynomial 5,[124, 107, 122, 56, 78],⟨areaIndex (1,2,5),true,(103783/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 100, 110, 101, 35],⟨areaIndex (1,2,3),true,(19379/200000)⟩⟩, .regular ⟨.polynomial 10,[0, 9, 109, 101, 29],⟨areaIndex (1,3,9),true,(145483/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[111, 90, 44, 95, 12],⟨areaIndex (1,3,8),true,(19347/125000)⟩⟩, .regular ⟨.polynomial 45,[105, 91, 22, 96, 13],⟨areaIndex (2,3,8),true,(159947/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 98, 113, 102, 76],⟨areaIndex (1,4,7),true,(3411/31250)⟩⟩, .regular ⟨.polynomial 14,[128, 106, 10, 5, 78],⟨areaIndex (0,2,5),true,(20381/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(20381/200000)⟩, ⟨areaIndex (1,4,7),true,(3411/31250)⟩, ⟨areaIndex (2,3,8),true,(159947/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(19347/125000)⟩, ⟨areaIndex (1,3,9),true,(145483/1000000)⟩, ⟨areaIndex (1,2,3),true,(19379/200000)⟩,
   ⟨areaIndex (1,2,5),true,(103783/1000000)⟩, ⟨areaIndex (1,2,4),true,(26609/250000)⟩, ⟨areaIndex (4,5,9),true,(7623/25000)⟩,
   ⟨areaIndex (2,4,9),true,(19323/62500)⟩, ⟨areaIndex (1,5,8),true,(35327/100000)⟩, ⟨areaIndex (0,3,5),true,(4379/12500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[100, 86, 97, 88, 22],⟨areaIndex (3,7,9),true,(106943/500000)⟩⟩, .regular ⟨.polynomial 46,[2, 122, 110, 45, 43, 123, 86],⟨areaIndex (4,7,8),true,(94427/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[25, 123, 111, 13, 12, 124, 87],⟨areaIndex (5,7,8),true,(57293/500000)⟩⟩, .regular ⟨.polynomial 20,[130, 99, 43, 14, 15, 104, 37],⟨areaIndex (0,4,8),true,(160659/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[90, 103, 92, 100, 12, 98, 26],⟨areaIndex (3,8,9),true,(94087/500000)⟩⟩, .regular ⟨.polynomial 48,[10, 34, 119, 109, 11, 105, 39],⟨areaIndex (1,4,7),true,(28947/250000)⟩⟩,
   .regular ⟨.polynomial 22,[100, 116, 115, 20, 9, 92, 23],⟨areaIndex (1,3,7),true,(164221/1000000)⟩⟩, .regular ⟨.polynomial 23,[12, 5, 115, 116, 14, 101, 87],⟨areaIndex (2,7,8),true,(23379/250000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 117, 118, 102, 12, 5, 87],⟨areaIndex (7,8,9),true,(12523/125000)⟩⟩, .regular ⟨.polynomial 25,[24, 128, 1],⟨areaIndex (0,2,8),true,(61813/200000)⟩⟩,
   .regular ⟨.polynomial 26,[131, 6, 109],⟨areaIndex (0,3,4),true,(346659/1000000)⟩⟩, .regular ⟨.polynomial 49,[91, 14, 110],⟨areaIndex (1,4,8),false,(646073/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(646073/1000000)⟩, ⟨areaIndex (0,3,4),true,(346659/1000000)⟩, ⟨areaIndex (0,2,8),true,(61813/200000)⟩,
   ⟨areaIndex (7,8,9),true,(12523/125000)⟩, ⟨areaIndex (2,7,8),true,(23379/250000)⟩, ⟨areaIndex (1,3,7),true,(164221/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(28947/250000)⟩, ⟨areaIndex (3,8,9),true,(94087/500000)⟩, ⟨areaIndex (0,4,8),true,(160659/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(57293/500000)⟩, ⟨areaIndex (4,7,8),true,(94427/1000000)⟩, ⟨areaIndex (3,7,9),true,(106943/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 50,[91, 15, 108],⟨areaIndex (1,5,8),false,(46397/62500)⟩⟩, .regular ⟨.polynomial 28,[7, 122, 11],⟨areaIndex (1,4,8),true,(60643/200000)⟩⟩,
   .regular ⟨.polynomial 51,[48, 16, 110],⟨areaIndex (2,5,8),false,(654053/1000000)⟩⟩, .regular ⟨.polynomial 29,[49, 91, 29],⟨areaIndex (2,5,9),false,(88199/125000)⟩⟩,
   .regular ⟨.polynomial 30,[120, 8, 14],⟨areaIndex (2,4,8),true,(280943/1000000)⟩⟩, .regular ⟨.polynomial 52,[116, 111, 15],⟨areaIndex (3,4,7),true,(280427/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[114, 112, 15],⟨areaIndex (3,5,7),true,(150293/500000)⟩⟩, .regular ⟨.polynomial 32,[92, 18, 105],⟨areaIndex (3,5,7),false,(260687/500000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 93, 106],⟨areaIndex (3,7,9),false,(217337/500000)⟩⟩, .regular ⟨.polynomial 54,[117, 94, 16],⟨areaIndex (5,8,9),false,(273543/500000)⟩⟩,
   .support 55 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 10] ⟨areaIndex (0,1,4),true,(113991/1000000)⟩, .support 35 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [32, 95] ⟨areaIndex (2,5,9),true,(36377/250000)⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(36377/250000)⟩, ⟨areaIndex (0,1,4),true,(113991/1000000)⟩, ⟨areaIndex (5,8,9),false,(273543/500000)⟩,
   ⟨areaIndex (3,7,9),false,(217337/500000)⟩, ⟨areaIndex (3,5,7),false,(260687/500000)⟩, ⟨areaIndex (3,5,7),true,(150293/500000)⟩,
   ⟨areaIndex (3,4,7),true,(280427/1000000)⟩, ⟨areaIndex (2,4,8),true,(280943/1000000)⟩, ⟨areaIndex (2,5,9),false,(88199/125000)⟩,
   ⟨areaIndex (2,5,8),false,(654053/1000000)⟩, ⟨areaIndex (1,4,8),true,(60643/200000)⟩, ⟨areaIndex (1,5,8),false,(46397/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[51, 133, 143, 44, 1, 12],⟨areaIndex (1,4,7),false,(420823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[52, 134, 144, 45, 154, 12],⟨areaIndex (1,5,7),false,(489619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[106, 8, 20, 19, 142, 132, 35],⟨areaIndex (2,7,9),true,(26543/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[107, 126, 13, 30, 112, 111],⟨areaIndex (0,1,8),false,(140673/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[108, 127, 14, 31, 157, 39, 148],⟨areaIndex (0,5,8),true,(180289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[17, 27, 138, 23, 34, 137, 31],⟨areaIndex (2,3,7),true,(97073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[17, 27, 139, 53, 34, 44, 25],⟨areaIndex (3,7,9),true,(224033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[109, 13, 135, 1, 37, 145, 143],⟨areaIndex (1,5,7),true,(167467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[110, 14, 136, 2, 64, 65],⟨areaIndex (4,5,7),false,(118823/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[18, 30, 25, 51, 164, 162, 46],⟨areaIndex (0,1,7),true,(33353/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[50, 32, 128, 133, 149, 27],⟨areaIndex (1,3,8),true,(158297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[51, 33, 129, 134, 143, 5],⟨areaIndex (2,3,8),true,(32507/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(32507/200000)⟩, ⟨areaIndex (1,3,8),true,(158297/1000000)⟩, ⟨areaIndex (0,1,7),true,(33353/250000)⟩,
   ⟨areaIndex (4,5,7),false,(118823/500000)⟩, ⟨areaIndex (1,5,7),true,(167467/1000000)⟩, ⟨areaIndex (3,7,9),true,(224033/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(97073/500000)⟩, ⟨areaIndex (0,5,8),true,(180289/1000000)⟩, ⟨areaIndex (0,1,8),false,(140673/250000)⟩,
   ⟨areaIndex (2,7,9),true,(26543/200000)⟩, ⟨areaIndex (1,5,7),false,(489619/1000000)⟩, ⟨areaIndex (1,4,7),false,(420823/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[16, 33, 130, 132, 116, 148, 11],⟨areaIndex (1,4,8),false,(631099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[17, 34, 131, 133, 116, 11],⟨areaIndex (1,5,8),false,(181059/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, false⟩,[111, 124, 7, 19, 139, 46],⟨areaIndex (4,5,7),true,(121101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[17, 30, 125, 36, 39, 29, 163],⟨areaIndex (0,2,7),true,(131359/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[134, 31],⟨areaIndex (3,5,9),true,(350017/500000)⟩⟩, .regular ⟨.polynomial 39,[7, 160, 150],⟨areaIndex (0,1,8),true,(79853/250000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 161, 34],⟨areaIndex (0,2,8),true,(2543/8000)⟩⟩, .regular ⟨.polynomial 41,[164, 14, 139],⟨areaIndex (0,3,5),true,(366289/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 153, 41],⟨areaIndex (1,5,8),true,(375053/1000000)⟩⟩, .regular ⟨.polynomial 56,[79, 9, 141],⟨areaIndex (2,5,8),false,(130293/200000)⟩⟩,
   .regular ⟨.polynomial 43,[150, 19, 134],⟨areaIndex (2,4,9),true,(63743/200000)⟩⟩, .regular ⟨.polynomial 3,[8, 135, 133],⟨areaIndex (4,5,9),true,(307101/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(307101/1000000)⟩, ⟨areaIndex (2,4,9),true,(63743/200000)⟩, ⟨areaIndex (2,5,8),false,(130293/200000)⟩,
   ⟨areaIndex (1,5,8),true,(375053/1000000)⟩, ⟨areaIndex (0,3,5),true,(366289/1000000)⟩, ⟨areaIndex (0,2,8),true,(2543/8000)⟩,
   ⟨areaIndex (0,1,8),true,(79853/250000)⟩, ⟨areaIndex (3,5,9),true,(350017/500000)⟩, ⟨areaIndex (0,2,7),true,(131359/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(121101/1000000)⟩, ⟨areaIndex (1,5,8),false,(181059/250000)⟩, ⟨areaIndex (1,4,8),false,(631099/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 4,[179, 163, 25, 53, 133],⟨areaIndex (1,2,4),true,(13479/125000)⟩⟩, .regular ⟨.polynomial 5,[180, 163, 178, 54, 134],⟨areaIndex (1,2,5),true,(1626/15625)⟩⟩,
   .regular ⟨.polynomial 8,[0, 156, 166, 157, 34],⟨areaIndex (1,2,3),true,(26297/250000)⟩⟩, .regular ⟨.polynomial 10,[0, 10, 165, 157, 85],⟨areaIndex (1,3,9),true,(30469/200000)⟩⟩,
   .regular ⟨.polynomial 14,[181, 159, 8, 2, 131],⟨areaIndex (0,2,5),true,(103683/1000000)⟩⟩, .regular ⟨.polynomial 57,[3, 12, 167, 29, 87],⟨areaIndex (1,5,9),true,(95827/500000)⟩⟩,
   .regular ⟨.polynomial 58,[24, 140, 27, 35, 33],⟨areaIndex (2,5,7),true,(133313/1000000)⟩⟩, .regular ⟨.polynomial 17,[37, 141, 36, 143, 22],⟨areaIndex (3,7,9),true,(56843/250000)⟩⟩,
   .regular ⟨.polynomial 17,[38, 142, 37, 144, 35],⟨areaIndex (4,5,7),true,(124309/1000000)⟩⟩, .regular ⟨.polynomial 46,[51, 178, 166, 46, 43, 179, 142],⟨areaIndex (4,7,8),true,(12593/125000)⟩⟩,
   .regular ⟨.polynomial 47,[26, 179, 167, 14, 13, 180, 143],⟨areaIndex (5,7,8),true,(119579/1000000)⟩⟩, .regular ⟨.polynomial 20,[186, 155, 42, 15, 16, 160, 93],⟨areaIndex (0,4,8),true,(83629/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(83629/500000)⟩, ⟨areaIndex (5,7,8),true,(119579/1000000)⟩, ⟨areaIndex (4,7,8),true,(12593/125000)⟩,
   ⟨areaIndex (4,5,7),true,(124309/1000000)⟩, ⟨areaIndex (3,7,9),true,(56843/250000)⟩, ⟨areaIndex (2,5,7),true,(133313/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(95827/500000)⟩, ⟨areaIndex (0,2,5),true,(103683/1000000)⟩, ⟨areaIndex (1,3,9),true,(30469/200000)⟩,
   ⟨areaIndex (1,2,3),true,(26297/250000)⟩, ⟨areaIndex (1,2,5),true,(1626/15625)⟩, ⟨areaIndex (1,2,4),true,(13479/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[146, 159, 148, 156, 12, 154, 27],⟨areaIndex (3,8,9),true,(192969/1000000)⟩⟩, .regular ⟨.polynomial 48,[10, 4, 175, 165, 11, 43, 95],⟨areaIndex (1,4,7),true,(117751/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[156, 8, 171, 21, 27, 148, 40],⟨areaIndex (1,3,7),true,(22311/125000)⟩⟩, .regular ⟨.polynomial 23,[12, 5, 171, 172, 14, 157, 143],⟨areaIndex (2,7,8),true,(95281/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[23, 173, 10, 158, 12, 5, 143],⟨areaIndex (7,8,9),true,(12769/125000)⟩⟩, .regular ⟨.polynomial 25,[25, 184, 1],⟨areaIndex (0,2,8),true,(7991/25000)⟩⟩,
   .regular ⟨.polynomial 26,[187, 6, 165],⟨areaIndex (0,3,4),true,(176629/500000)⟩⟩, .regular ⟨.polynomial 28,[5, 176, 9],⟨areaIndex (1,4,8),true,(62299/200000)⟩⟩,
   .regular ⟨.polynomial 29,[102, 144, 27],⟨areaIndex (2,5,9),false,(87659/125000)⟩⟩, .regular ⟨.polynomial 30,[173, 5, 11],⟨areaIndex (2,4,8),true,(11561/40000)⟩⟩,
   .regular ⟨.polynomial 52,[169, 164, 12],⟨areaIndex (3,4,7),true,(35843/125000)⟩⟩, .regular ⟨.polynomial 53,[167, 165, 12],⟨areaIndex (3,5,7),true,(305579/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(305579/1000000)⟩, ⟨areaIndex (3,4,7),true,(35843/125000)⟩, ⟨areaIndex (2,4,8),true,(11561/40000)⟩,
   ⟨areaIndex (2,5,9),false,(87659/125000)⟩, ⟨areaIndex (1,4,8),true,(62299/200000)⟩, ⟨areaIndex (0,3,4),true,(176629/500000)⟩,
   ⟨areaIndex (0,2,8),true,(7991/25000)⟩, ⟨areaIndex (7,8,9),true,(12769/125000)⟩, ⟨areaIndex (2,7,8),true,(95281/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(22311/125000)⟩, ⟨areaIndex (1,4,7),true,(117751/1000000)⟩, ⟨areaIndex (3,8,9),true,(192969/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 32,[145, 16, 158],⟨areaIndex (3,5,7),false,(31743/62500)⟩⟩, .regular ⟨.polynomial 32,[1, 146, 159],⟨areaIndex (3,7,9),false,(429681/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[170, 147, 13],⟨areaIndex (5,8,9),false,(542291/1000000)⟩⟩, .regular ⟨.polynomial 33,[18, 163, 161],⟨areaIndex (4,5,9),true,(310309/1000000)⟩⟩,
   .support 55 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [34, 39] ⟨areaIndex (0,1,4),true,(122363/1000000)⟩, .support 35 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [30, 149] ⟨areaIndex (2,5,9),true,(150001/1000000)⟩,
   .regular ⟨.polynomial 59,[27],⟨areaIndex (1,2,5),true,(26297/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[51, 188, 198, 45, 2, 42],⟨areaIndex (1,4,7),false,(50283/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[52, 189, 199, 46, 209, 42],⟨areaIndex (1,5,7),false,(469467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[161, 10, 19, 18, 197, 187, 34],⟨areaIndex (2,7,9),true,(138071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[162, 181, 14, 47, 167, 166],⟨areaIndex (0,1,8),false,(280543/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[163, 182, 15, 48, 212, 39, 203],⟨areaIndex (0,5,8),true,(188237/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(188237/1000000)⟩, ⟨areaIndex (0,1,8),false,(280543/500000)⟩, ⟨areaIndex (2,7,9),true,(138071/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(469467/1000000)⟩, ⟨areaIndex (1,4,7),false,(50283/125000)⟩, ⟨areaIndex (1,2,5),true,(26297/250000)⟩,
   ⟨areaIndex (2,5,9),true,(150001/1000000)⟩, ⟨areaIndex (0,1,4),true,(122363/1000000)⟩, ⟨areaIndex (4,5,9),true,(310309/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(542291/1000000)⟩, ⟨areaIndex (3,7,9),false,(429681/1000000)⟩, ⟨areaIndex (3,5,7),false,(31743/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[47, 26, 193, 22, 33, 192, 48],⟨areaIndex (2,3,7),true,(6333/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[47, 26, 194, 53, 33, 44, 24],⟨areaIndex (3,7,9),true,(232067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[164, 15, 190, 1, 7, 200, 198],⟨areaIndex (1,5,7),true,(168417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[165, 16, 191, 2, 119, 120],⟨areaIndex (4,5,7),false,(4693/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[122, 16, 33, 3, 122],⟨areaIndex (2,5,7),false,(79753/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[43, 30, 25, 34, 220, 218, 47],⟨areaIndex (0,1,7),true,(139331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[17, 31, 184, 186, 170, 202, 10],⟨areaIndex (1,4,8),false,(155181/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[18, 32, 185, 187, 170, 10],⟨areaIndex (1,5,8),false,(356743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[19, 33, 186, 188, 126, 3],⟨areaIndex (2,5,8),false,(129571/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[166, 179, 7, 21, 126, 167],⟨areaIndex (3,4,7),false,(507363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[167, 180, 8, 22, 167],⟨areaIndex (3,5,7),false,(503193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, false⟩,[168, 181, 9, 23, 196, 19],⟨areaIndex (4,5,7),true,(1952/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(1952/15625)⟩, ⟨areaIndex (3,5,7),false,(503193/1000000)⟩, ⟨areaIndex (3,4,7),false,(507363/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(129571/200000)⟩, ⟨areaIndex (1,5,8),false,(356743/500000)⟩, ⟨areaIndex (1,4,8),false,(155181/250000)⟩,
   ⟨areaIndex (0,1,7),true,(139331/1000000)⟩, ⟨areaIndex (2,5,7),false,(79753/200000)⟩, ⟨areaIndex (4,5,7),false,(4693/20000)⟩,
   ⟨areaIndex (1,5,7),true,(168417/1000000)⟩, ⟨areaIndex (3,7,9),true,(232067/1000000)⟩, ⟨areaIndex (2,3,7),true,(6333/31250)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[21, 31, 182, 37, 43, 30, 220],⟨areaIndex (0,2,7),true,(133879/1000000)⟩⟩, .regular ⟨.polynomial 60,[33, 191],⟨areaIndex (2,3,4),true,(695131/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[34, 192],⟨areaIndex (2,3,5),true,(695131/1000000)⟩⟩, .regular ⟨.polynomial 38,[193, 34],⟨areaIndex (3,5,9),true,(351001/500000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 219, 209],⟨areaIndex (0,1,8),true,(325331/1000000)⟩⟩, .regular ⟨.polynomial 62,[4, 223, 16],⟨areaIndex (0,2,3),true,(85907/200000)⟩⟩,
   .regular ⟨.polynomial 41,[223, 18, 198],⟨areaIndex (0,3,5),true,(374237/1000000)⟩⟩, .regular ⟨.polynomial 42,[16, 212, 44],⟨areaIndex (1,5,8),true,(95249/250000)⟩⟩,
   .regular ⟨.polynomial 43,[208, 22, 192],⟨areaIndex (2,4,9),true,(324071/1000000)⟩⟩, .regular ⟨.polynomial 3,[9, 193, 191],⟨areaIndex (4,5,9),true,(19433/62500)⟩⟩,
   .regular ⟨.polynomial 63,[237, 3, 235, 4, 191],⟨areaIndex (0,2,5),true,(52879/500000)⟩⟩, .regular ⟨.polynomial 4,[238, 222, 30, 56, 192],⟨areaIndex (1,2,4),true,(22083/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(22083/200000)⟩, ⟨areaIndex (0,2,5),true,(52879/500000)⟩, ⟨areaIndex (4,5,9),true,(19433/62500)⟩,
   ⟨areaIndex (2,4,9),true,(324071/1000000)⟩, ⟨areaIndex (1,5,8),true,(95249/250000)⟩, ⟨areaIndex (0,3,5),true,(374237/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(85907/200000)⟩, ⟨areaIndex (0,1,8),true,(325331/1000000)⟩, ⟨areaIndex (3,5,9),true,(351001/500000)⟩,
   ⟨areaIndex (2,3,5),true,(695131/1000000)⟩, ⟨areaIndex (2,3,4),true,(695131/1000000)⟩, ⟨areaIndex (0,2,7),true,(133879/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 8,[29, 214, 224, 9, 39],⟨areaIndex (1,2,3),true,(21227/200000)⟩⟩, .regular ⟨.polynomial 10,[0, 9, 223, 215, 143],⟨areaIndex (1,3,9),true,(76653/500000)⟩⟩,
   .regular ⟨.polynomial 11,[224, 204, 47, 206, 15],⟨areaIndex (1,3,8),true,(161253/1000000)⟩⟩, .regular ⟨.polynomial 12,[12, 205, 26, 207, 16],⟨areaIndex (2,3,8),true,(20741/125000)⟩⟩,
   .regular ⟨.polynomial 57,[33, 12, 226, 34, 146],⟨areaIndex (1,5,9),true,(49047/250000)⟩⟩, .regular ⟨.polynomial 58,[28, 199, 31, 41, 39],⟨areaIndex (2,5,7),true,(28411/200000)⟩⟩,
   .regular ⟨.polynomial 17,[43, 200, 42, 202, 26],⟨areaIndex (3,7,9),true,(117379/500000)⟩⟩, .regular ⟨.polynomial 17,[44, 201, 43, 203, 41],⟨areaIndex (4,5,7),true,(64101/500000)⟩⟩,
   .regular ⟨.polynomial 46,[54, 237, 225, 49, 48, 238, 201],⟨areaIndex (4,7,8),true,(1287/12500)⟩⟩, .regular ⟨.polynomial 47,[30, 238, 226, 14, 13, 239, 202],⟨areaIndex (5,7,8),true,(30383/250000)⟩⟩,
   .regular ⟨.polynomial 21,[204, 217, 206, 214, 12, 212, 30],⟨areaIndex (3,8,9),true,(196949/1000000)⟩⟩, .regular ⟨.polynomial 48,[10, 3, 233, 223, 40, 48, 153],⟨areaIndex (1,4,7),true,(14927/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(14927/125000)⟩, ⟨areaIndex (3,8,9),true,(196949/1000000)⟩, ⟨areaIndex (5,7,8),true,(30383/250000)⟩,
   ⟨areaIndex (4,7,8),true,(1287/12500)⟩, ⟨areaIndex (4,5,7),true,(64101/500000)⟩, ⟨areaIndex (3,7,9),true,(117379/500000)⟩,
   ⟨areaIndex (2,5,7),true,(28411/200000)⟩, ⟨areaIndex (1,5,9),true,(49047/250000)⟩, ⟨areaIndex (2,3,8),true,(20741/125000)⟩,
   ⟨areaIndex (1,3,8),true,(161253/1000000)⟩, ⟨areaIndex (1,3,9),true,(76653/500000)⟩, ⟨areaIndex (1,2,3),true,(21227/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 64,[18, 211, 17, 50, 13, 219, 154],⟨areaIndex (0,4,8),true,(174141/1000000)⟩⟩, .regular ⟨.polynomial 22,[215, 8, 230, 21, 10, 207, 46],⟨areaIndex (1,3,7),true,(22711/125000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 5, 24, 231, 14, 216, 202],⟨areaIndex (2,7,8),true,(96037/1000000)⟩⟩, .regular ⟨.polynomial 24,[23, 232, 10, 217, 13, 5, 202],⟨areaIndex (7,8,9),true,(103181/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[251, 210, 244, 42, 17, 212, 156],⟨areaIndex (0,7,9),true,(68481/500000)⟩⟩, .regular ⟨.polynomial 66,[16, 211, 239, 43, 46, 10, 159],⟨areaIndex (1,7,9),true,(71877/500000)⟩⟩,
   .regular ⟨.polynomial 25,[29, 245, 3],⟨areaIndex (0,2,8),true,(80729/250000)⟩⟩, .regular ⟨.polynomial 26,[248, 6, 226],⟨areaIndex (0,3,4),true,(360141/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 237, 11],⟨areaIndex (1,4,8),true,(19711/62500)⟩⟩, .regular ⟨.polynomial 67,[9, 3, 217],⟨areaIndex (1,4,9),true,(35617/100000)⟩⟩,
   .regular ⟨.polynomial 29,[164, 206, 30],⟨areaIndex (2,5,9),false,(87413/125000)⟩⟩, .regular ⟨.polynomial 30,[235, 8, 14],⟨areaIndex (2,4,8),true,(291997/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(291997/1000000)⟩, ⟨areaIndex (2,5,9),false,(87413/125000)⟩, ⟨areaIndex (1,4,9),true,(35617/100000)⟩,
   ⟨areaIndex (1,4,8),true,(19711/62500)⟩, ⟨areaIndex (0,3,4),true,(360141/1000000)⟩, ⟨areaIndex (0,2,8),true,(80729/250000)⟩,
   ⟨areaIndex (1,7,9),true,(71877/500000)⟩, ⟨areaIndex (0,7,9),true,(68481/500000)⟩, ⟨areaIndex (7,8,9),true,(103181/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(96037/1000000)⟩, ⟨areaIndex (1,3,7),true,(22711/125000)⟩, ⟨areaIndex (0,4,8),true,(174141/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 52,[231, 226, 15],⟨areaIndex (3,4,7),true,(903/3125)⟩⟩, .regular ⟨.polynomial 53,[229, 227, 15],⟨areaIndex (3,5,7),true,(76883/250000)⟩⟩,
   .regular ⟨.polynomial 32,[207, 19, 220],⟨areaIndex (3,5,7),false,(250251/500000)⟩⟩, .regular ⟨.polynomial 32,[1, 208, 221],⟨areaIndex (3,7,9),false,(26733/62500)⟩⟩,
   .regular ⟨.polynomial 54,[232, 209, 17],⟨areaIndex (5,8,9),false,(538311/1000000)⟩⟩, .regular ⟨.polynomial 33,[21, 225, 223],⟨areaIndex (4,5,9),true,(157101/500000)⟩⟩,
   .support 55 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [37, 47] ⟨areaIndex (0,1,4),true,(12793/100000)⟩, .support 35 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [34, 211] ⟨areaIndex (2,5,9),true,(76261/500000)⟩,
   .regular ⟨.polynomial 59,[31],⟨areaIndex (1,2,5),true,(21227/200000)⟩⟩, .regular ⟨.polynomial 36,[42],⟨areaIndex (3,4,5),false,(304869/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[44],⟨areaIndex (2,4,5),false,(304869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[60, 252, 262, 53, 4, 52],⟨areaIndex (1,4,7),false,(63/160)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(63/160)⟩, ⟨areaIndex (2,4,5),false,(304869/1000000)⟩, ⟨areaIndex (3,4,5),false,(304869/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(21227/200000)⟩, ⟨areaIndex (2,5,9),true,(76261/500000)⟩, ⟨areaIndex (0,1,4),true,(12793/100000)⟩,
   ⟨areaIndex (4,5,9),true,(157101/500000)⟩, ⟨areaIndex (5,8,9),false,(538311/1000000)⟩, ⟨areaIndex (3,7,9),false,(26733/62500)⟩,
   ⟨areaIndex (3,5,7),false,(250251/500000)⟩, ⟨areaIndex (3,5,7),true,(76883/250000)⟩, ⟨areaIndex (3,4,7),true,(903/3125)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[224, 11, 24, 22, 260, 250, 39],⟨areaIndex (2,7,9),true,(2187/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[225, 244, 16, 34, 230, 229],⟨areaIndex (0,1,8),false,(559739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[226, 245, 17, 35, 275, 43, 266],⟨areaIndex (0,5,8),true,(48057/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[56, 30, 256, 27, 38, 49, 35],⟨areaIndex (2,3,7),true,(51471/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[56, 30, 257, 61, 38, 48, 29],⟨areaIndex (3,7,9),true,(29391/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[227, 16, 253, 1, 8, 263, 261],⟨areaIndex (1,5,7),true,(84521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[228, 17, 254, 2, 7, 8],⟨areaIndex (4,5,7),false,(4653/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[185, 17, 37, 3, 185],⟨areaIndex (2,5,7),false,(24599/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[59, 34, 29, 38, 283, 281, 51],⟨areaIndex (0,1,7),true,(143943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[59, 36, 247, 252, 43, 23, 27],⟨areaIndex (1,8,9),true,(46157/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[19, 36, 248, 250, 234, 266, 10],⟨areaIndex (1,4,8),false,(615111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[20, 37, 249, 251, 189, 3],⟨areaIndex (2,5,8),false,(160767/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(160767/250000)⟩, ⟨areaIndex (1,4,8),false,(615111/1000000)⟩, ⟨areaIndex (1,8,9),true,(46157/250000)⟩,
   ⟨areaIndex (0,1,7),true,(143943/1000000)⟩, ⟨areaIndex (2,5,7),false,(24599/62500)⟩, ⟨areaIndex (4,5,7),false,(4653/20000)⟩,
   ⟨areaIndex (1,5,7),true,(84521/500000)⟩, ⟨areaIndex (3,7,9),true,(29391/125000)⟩, ⟨areaIndex (2,3,7),true,(51471/250000)⟩,
   ⟨areaIndex (0,5,8),true,(48057/250000)⟩, ⟨areaIndex (0,1,8),false,(559739/1000000)⟩, ⟨areaIndex (2,7,9),true,(2187/15625)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[229, 242, 7, 22, 14, 230],⟨areaIndex (3,4,7),false,(63201/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[230, 243, 8, 23, 230],⟨areaIndex (3,5,7),false,(125033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[21, 34, 244, 40, 51, 31, 282],⟨areaIndex (0,2,7),true,(67583/500000)⟩⟩, .regular ⟨.polynomial 60,[36, 253],⟨areaIndex (2,3,4),true,(695887/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[37, 254],⟨areaIndex (2,3,5),true,(695887/1000000)⟩⟩, .regular ⟨.polynomial 38,[255, 37],⟨areaIndex (3,5,9),true,(703031/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 281, 271],⟨areaIndex (0,1,8),true,(329943/1000000)⟩⟩, .regular ⟨.polynomial 62,[4, 285, 15],⟨areaIndex (0,2,3),true,(8681/20000)⟩⟩,
   .regular ⟨.polynomial 41,[285, 17, 260],⟨areaIndex (0,3,5),true,(94557/250000)⟩⟩, .regular ⟨.polynomial 68,[287, 40, 16],⟨areaIndex (0,3,9),true,(46509/100000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 275, 48],⟨areaIndex (1,5,8),true,(191787/500000)⟩⟩, .regular ⟨.polynomial 43,[271, 22, 255],⟨areaIndex (2,4,9),true,(20373/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(20373/62500)⟩, ⟨areaIndex (1,5,8),true,(191787/500000)⟩, ⟨areaIndex (0,3,9),true,(46509/100000)⟩,
   ⟨areaIndex (0,3,5),true,(94557/250000)⟩, ⟨areaIndex (0,2,3),true,(8681/20000)⟩, ⟨areaIndex (0,1,8),true,(329943/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(703031/1000000)⟩, ⟨areaIndex (2,3,5),true,(695887/1000000)⟩, ⟨areaIndex (2,3,4),true,(695887/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(67583/500000)⟩, ⟨areaIndex (3,5,7),false,(125033/250000)⟩, ⟨areaIndex (3,4,7),false,(63201/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 63,[299, 3, 297, 4, 253],⟨areaIndex (0,2,5),true,(53439/500000)⟩⟩, .regular ⟨.polynomial 4,[300, 284, 30, 60, 254],⟨areaIndex (1,2,4),true,(22283/200000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 276, 286, 9, 39],⟨areaIndex (1,2,3),true,(5333/50000)⟩⟩, .regular ⟨.polynomial 10,[0, 9, 285, 277, 205],⟨areaIndex (1,3,9),true,(153833/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[286, 266, 50, 268, 14],⟨areaIndex (1,3,8),true,(81417/500000)⟩⟩, .regular ⟨.polynomial 12,[12, 267, 25, 269, 15],⟨areaIndex (2,3,8),true,(33537/200000)⟩⟩,
   .regular ⟨.polynomial 57,[33, 12, 288, 34, 208],⟨areaIndex (1,5,9),true,(19897/100000)⟩⟩, .regular ⟨.polynomial 58,[27, 261, 30, 41, 39],⟨areaIndex (2,5,7),true,(727/5000)⟩⟩,
   .regular ⟨.polynomial 17,[43, 262, 42, 264, 25],⟨areaIndex (3,7,9),true,(119221/500000)⟩⟩, .regular ⟨.polynomial 17,[44, 263, 43, 265, 41],⟨areaIndex (4,5,7),true,(64847/500000)⟩⟩,
   .regular ⟨.polynomial 46,[58, 299, 287, 50, 49, 300, 263],⟨areaIndex (4,7,8),true,(20919/200000)⟩⟩, .regular ⟨.polynomial 47,[29, 300, 288, 14, 12, 301, 264],⟨areaIndex (5,7,8),true,(61239/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(61239/500000)⟩, ⟨areaIndex (4,7,8),true,(20919/200000)⟩, ⟨areaIndex (4,5,7),true,(64847/500000)⟩,
   ⟨areaIndex (3,7,9),true,(119221/500000)⟩, ⟨areaIndex (2,5,7),true,(727/5000)⟩, ⟨areaIndex (1,5,9),true,(19897/100000)⟩,
   ⟨areaIndex (2,3,8),true,(33537/200000)⟩, ⟨areaIndex (1,3,8),true,(81417/500000)⟩, ⟨areaIndex (1,3,9),true,(153833/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(5333/50000)⟩, ⟨areaIndex (1,2,4),true,(22283/200000)⟩, ⟨areaIndex (0,2,5),true,(53439/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 69,[289, 14, 26, 302, 54, 301, 265],⟨areaIndex (7,8,9),true,(104403/1000000)⟩⟩, .regular ⟨.polynomial 21,[267, 280, 269, 277, 43, 275, 30],⟨areaIndex (3,8,9),true,(199951/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 4, 296, 286, 41, 49, 216],⟨areaIndex (1,4,7),true,(3757/31250)⟩⟩, .regular ⟨.polynomial 64,[19, 274, 18, 51, 14, 282, 217],⟨areaIndex (0,4,8),true,(17723/100000)⟩⟩,
   .regular ⟨.polynomial 22,[278, 9, 293, 22, 11, 270, 47],⟨areaIndex (1,3,7),true,(183963/1000000)⟩⟩, .regular ⟨.polynomial 23,[14, 6, 25, 294, 15, 279, 265],⟨areaIndex (2,7,8),true,(24119/250000)⟩⟩,
   .regular ⟨.polynomial 65,[313, 272, 306, 41, 17, 274, 43],⟨areaIndex (0,7,9),true,(138391/1000000)⟩⟩, .regular ⟨.polynomial 66,[16, 273, 301, 42, 46, 10, 221],⟨areaIndex (1,7,9),true,(9121/62500)⟩⟩,
   .regular ⟨.polynomial 25,[29, 307, 2],⟨areaIndex (0,2,8),true,(162321/500000)⟩⟩, .regular ⟨.polynomial 26,[310, 5, 288],⟨areaIndex (0,3,4),true,(36323/100000)⟩⟩,
   .regular ⟨.polynomial 70,[312, 3, 13],⟨areaIndex (0,3,9),true,(469833/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 300, 12],⟨areaIndex (1,4,8),true,(317819/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(317819/1000000)⟩, ⟨areaIndex (0,3,9),true,(469833/1000000)⟩, ⟨areaIndex (0,3,4),true,(36323/100000)⟩,
   ⟨areaIndex (0,2,8),true,(162321/500000)⟩, ⟨areaIndex (1,7,9),true,(9121/62500)⟩, ⟨areaIndex (0,7,9),true,(138391/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(24119/250000)⟩, ⟨areaIndex (1,3,7),true,(183963/1000000)⟩, ⟨areaIndex (0,4,8),true,(17723/100000)⟩,
   ⟨areaIndex (1,4,7),true,(3757/31250)⟩, ⟨areaIndex (3,8,9),true,(199951/1000000)⟩, ⟨areaIndex (7,8,9),true,(104403/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 67,[9, 4, 280],⟨areaIndex (1,4,9),true,(8979/25000)⟩⟩, .regular ⟨.polynomial 29,[227, 269, 31],⟨areaIndex (2,5,9),false,(27931/40000)⟩⟩,
   .regular ⟨.polynomial 30,[298, 8, 15],⟨areaIndex (2,4,8),true,(294071/1000000)⟩⟩, .regular ⟨.polynomial 52,[294, 289, 16],⟨areaIndex (3,4,7),true,(58119/200000)⟩⟩,
   .regular ⟨.polynomial 53,[292, 290, 16],⟨areaIndex (3,5,7),true,(154239/500000)⟩⟩, .regular ⟨.polynomial 32,[270, 20, 283],⟨areaIndex (3,5,7),false,(248409/500000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 271, 284],⟨areaIndex (3,7,9),false,(213391/500000)⟩⟩, .regular ⟨.polynomial 54,[295, 272, 17],⟨areaIndex (5,8,9),false,(535309/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 288, 286],⟨areaIndex (4,5,9),true,(157847/500000)⟩⟩, .support 55 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [38, 46] ⟨areaIndex (0,1,4),true,(65777/500000)⟩,
   .support 35 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [34, 274] ⟨areaIndex (2,5,9),true,(30683/200000)⟩, .regular ⟨.polynomial 59,[32],⟨areaIndex (1,2,5),true,(5333/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(5333/50000)⟩, ⟨areaIndex (2,5,9),true,(30683/200000)⟩, ⟨areaIndex (0,1,4),true,(65777/500000)⟩,
   ⟨areaIndex (4,5,9),true,(157847/500000)⟩, ⟨areaIndex (5,8,9),false,(535309/1000000)⟩, ⟨areaIndex (3,7,9),false,(213391/500000)⟩,
   ⟨areaIndex (3,5,7),false,(248409/500000)⟩, ⟨areaIndex (3,5,7),true,(154239/500000)⟩, ⟨areaIndex (3,4,7),true,(58119/200000)⟩,
   ⟨areaIndex (2,4,8),true,(294071/1000000)⟩, ⟨areaIndex (2,5,9),false,(27931/40000)⟩, ⟨areaIndex (1,4,9),true,(8979/25000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 36,[43],⟨areaIndex (3,4,5),false,(304113/1000000)⟩⟩, .regular ⟨.polynomial 37,[45],⟨areaIndex (2,4,5),false,(304113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[60, 315, 325, 53, 4, 51],⟨areaIndex (1,4,7),false,(194427/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[287, 11, 24, 22, 323, 313, 39],⟨areaIndex (2,7,9),true,(140947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[288, 307, 16, 35, 293, 292],⟨areaIndex (0,1,8),false,(279509/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[289, 308, 17, 36, 338, 44, 329],⟨areaIndex (0,5,8),true,(12151/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[55, 31, 319, 27, 39, 50, 36],⟨areaIndex (2,3,7),true,(207673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[289, 15, 315, 0, 7, 325, 323],⟨areaIndex (1,5,7),true,(169223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[290, 16, 316, 1, 6, 7],⟨areaIndex (4,5,7),false,(231447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[247, 16, 37, 2, 247],⟨areaIndex (2,5,7),false,(390849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[58, 34, 28, 38, 345, 343, 51],⟨areaIndex (0,1,7),true,(146573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[58, 36, 309, 314, 43, 22, 27],⟨areaIndex (1,8,9),true,(186789/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(186789/1000000)⟩, ⟨areaIndex (0,1,7),true,(146573/1000000)⟩, ⟨areaIndex (2,5,7),false,(390849/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(231447/1000000)⟩, ⟨areaIndex (1,5,7),true,(169223/1000000)⟩, ⟨areaIndex (2,3,7),true,(207673/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(12151/62500)⟩, ⟨areaIndex (0,1,8),false,(279509/500000)⟩, ⟨areaIndex (2,7,9),true,(140947/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(194427/500000)⟩, ⟨areaIndex (2,4,5),false,(304113/1000000)⟩, ⟨areaIndex (3,4,5),false,(304113/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[18, 36, 310, 312, 330, 31],⟨areaIndex (1,3,8),true,(164347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[19, 37, 311, 313, 297, 329, 10],⟨areaIndex (1,4,8),false,(19129/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[20, 38, 312, 314, 252, 4],⟨areaIndex (2,5,8),false,(640599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[292, 305, 42, 22, 14, 293],⟨areaIndex (3,4,7),false,(251917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[20, 39, 306, 40, 51, 31, 344],⟨areaIndex (0,2,7),true,(2719/20000)⟩⟩, .regular ⟨.polynomial 60,[35, 315],⟨areaIndex (2,3,4),true,(348163/500000)⟩⟩,
   .regular ⟨.polynomial 61,[36, 316],⟨areaIndex (2,3,5),true,(348163/500000)⟩⟩, .regular ⟨.polynomial 38,[317, 42],⟨areaIndex (3,5,9),true,(704253/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 343, 333],⟨areaIndex (0,1,8),true,(332573/1000000)⟩⟩, .regular ⟨.polynomial 62,[4, 347, 14],⟨areaIndex (0,2,3),true,(436623/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[347, 16, 322],⟨areaIndex (0,3,5),true,(5944/15625)⟩⟩, .regular ⟨.polynomial 42,[15, 336, 47],⟨areaIndex (1,5,8),true,(384701/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(384701/1000000)⟩, ⟨areaIndex (0,3,5),true,(5944/15625)⟩, ⟨areaIndex (0,2,3),true,(436623/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(332573/1000000)⟩, ⟨areaIndex (3,5,9),true,(704253/1000000)⟩, ⟨areaIndex (2,3,5),true,(348163/500000)⟩,
   ⟨areaIndex (2,3,4),true,(348163/500000)⟩, ⟨areaIndex (0,2,7),true,(2719/20000)⟩, ⟨areaIndex (3,4,7),false,(251917/500000)⟩,
   ⟨areaIndex (2,5,8),false,(640599/1000000)⟩, ⟨areaIndex (1,4,8),false,(19129/31250)⟩, ⟨areaIndex (1,3,8),true,(164347/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 43,[332, 20, 316],⟨areaIndex (2,4,9),true,(326947/1000000)⟩⟩, .regular ⟨.polynomial 63,[360, 2, 358, 3, 314],⟨areaIndex (0,2,5),true,(6719/62500)⟩⟩,
   .regular ⟨.polynomial 4,[361, 345, 28, 59, 315],⟨areaIndex (1,2,4),true,(112057/1000000)⟩⟩, .regular ⟨.polynomial 8,[27, 337, 347, 8, 37],⟨areaIndex (1,2,3),true,(21389/200000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 8, 346, 338, 266],⟨areaIndex (1,3,9),true,(77099/500000)⟩⟩, .regular ⟨.polynomial 12,[10, 327, 22, 329, 35],⟨areaIndex (2,3,8),true,(8461/50000)⟩⟩,
   .regular ⟨.polynomial 57,[30, 10, 348, 31, 268],⟨areaIndex (1,5,9),true,(50051/250000)⟩⟩, .regular ⟨.polynomial 58,[24, 321, 27, 38, 36],⟨areaIndex (2,5,7),true,(14713/100000)⟩⟩,
   .regular ⟨.polynomial 17,[40, 322, 39, 324, 23],⟨areaIndex (3,7,9),true,(240719/1000000)⟩⟩, .regular ⟨.polynomial 17,[41, 323, 40, 325, 38],⟨areaIndex (4,5,7),true,(130543/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[55, 359, 347, 48, 46, 360, 323],⟨areaIndex (4,7,8),true,(10543/100000)⟩⟩, .regular ⟨.polynomial 47,[27, 360, 348, 12, 11, 361, 324],⟨areaIndex (5,7,8),true,(61469/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(61469/500000)⟩, ⟨areaIndex (4,7,8),true,(10543/100000)⟩, ⟨areaIndex (4,5,7),true,(130543/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(240719/1000000)⟩, ⟨areaIndex (2,5,7),true,(14713/100000)⟩, ⟨areaIndex (1,5,9),true,(50051/250000)⟩,
   ⟨areaIndex (2,3,8),true,(8461/50000)⟩, ⟨areaIndex (1,3,9),true,(77099/500000)⟩, ⟨areaIndex (1,2,3),true,(21389/200000)⟩,
   ⟨areaIndex (1,2,4),true,(112057/1000000)⟩, ⟨areaIndex (0,2,5),true,(6719/62500)⟩, ⟨areaIndex (2,4,9),true,(326947/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 69,[349, 49, 24, 362, 52, 361, 325],⟨areaIndex (7,8,9),true,(105599/1000000)⟩⟩, .regular ⟨.polynomial 21,[327, 340, 329, 337, 40, 335, 28],⟨areaIndex (3,8,9),true,(20159/100000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 4, 356, 346, 38, 46, 276],⟨areaIndex (1,4,7),true,(4829/40000)⟩⟩, .regular ⟨.polynomial 64,[17, 334, 16, 48, 13, 342, 277],⟨areaIndex (0,4,8),true,(44783/250000)⟩⟩,
   .regular ⟨.polynomial 22,[338, 9, 353, 20, 27, 330, 44],⟨areaIndex (1,3,7),true,(46421/250000)⟩⟩, .regular ⟨.polynomial 23,[13, 6, 23, 354, 14, 339, 325],⟨areaIndex (2,7,8),true,(96721/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[373, 332, 366, 38, 16, 334, 40],⟨areaIndex (0,7,9),true,(69613/500000)⟩⟩, .regular ⟨.polynomial 66,[15, 333, 361, 39, 43, 10, 281],⟨areaIndex (1,7,9),true,(1839/12500)⟩⟩,
   .regular ⟨.polynomial 25,[27, 367, 2],⟨areaIndex (0,2,8),true,(325671/1000000)⟩⟩, .regular ⟨.polynomial 26,[370, 5, 348],⟨areaIndex (0,3,4),true,(91283/250000)⟩⟩,
   .regular ⟨.polynomial 70,[372, 3, 13],⟨areaIndex (0,3,9),true,(94589/200000)⟩⟩, .regular ⟨.polynomial 28,[8, 360, 12],⟨areaIndex (1,4,8),true,(63831/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(63831/200000)⟩, ⟨areaIndex (0,3,9),true,(94589/200000)⟩, ⟨areaIndex (0,3,4),true,(91283/250000)⟩,
   ⟨areaIndex (0,2,8),true,(325671/1000000)⟩, ⟨areaIndex (1,7,9),true,(1839/12500)⟩, ⟨areaIndex (0,7,9),true,(69613/500000)⟩,
   ⟨areaIndex (2,7,8),true,(96721/1000000)⟩, ⟨areaIndex (1,3,7),true,(46421/250000)⟩, ⟨areaIndex (0,4,8),true,(44783/250000)⟩,
   ⟨areaIndex (1,4,7),true,(4829/40000)⟩, ⟨areaIndex (3,8,9),true,(20159/100000)⟩, ⟨areaIndex (7,8,9),true,(105599/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 67,[9, 4, 340],⟨areaIndex (1,4,9),true,(72169/200000)⟩⟩, .regular ⟨.polynomial 29,[287, 329, 29],⟨areaIndex (2,5,9),false,(697053/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[358, 8, 15],⟨areaIndex (2,4,8),true,(295151/1000000)⟩⟩, .regular ⟨.polynomial 52,[354, 349, 16],⟨areaIndex (3,4,7),true,(29143/100000)⟩⟩,
   .regular ⟨.polynomial 53,[352, 350, 16],⟨areaIndex (3,5,7),true,(154469/500000)⟩⟩, .regular ⟨.polynomial 32,[330, 20, 343],⟨areaIndex (3,5,7),false,(494541/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 331, 344],⟨areaIndex (3,7,9),false,(213161/500000)⟩⟩, .regular ⟨.polynomial 54,[355, 332, 17],⟨areaIndex (5,8,9),false,(53367/100000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 348, 346],⟨areaIndex (4,5,9),true,(316543/1000000)⟩⟩, .support 55 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [36, 43] ⟨areaIndex (0,1,4),true,(33393/250000)⟩,
   .support 35 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [33, 334] ⟨areaIndex (2,5,9),true,(38469/250000)⟩, .regular ⟨.polynomial 59,[31],⟨areaIndex (1,2,5),true,(21389/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(21389/200000)⟩, ⟨areaIndex (2,5,9),true,(38469/250000)⟩, ⟨areaIndex (0,1,4),true,(33393/250000)⟩,
   ⟨areaIndex (4,5,9),true,(316543/1000000)⟩, ⟨areaIndex (5,8,9),false,(53367/100000)⟩, ⟨areaIndex (3,7,9),false,(213161/500000)⟩,
   ⟨areaIndex (3,5,7),false,(494541/1000000)⟩, ⟨areaIndex (3,5,7),true,(154469/500000)⟩, ⟨areaIndex (3,4,7),true,(29143/100000)⟩,
   ⟨areaIndex (2,4,8),true,(295151/1000000)⟩, ⟨areaIndex (2,5,9),false,(697053/1000000)⟩, ⟨areaIndex (1,4,9),true,(72169/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 36,[41],⟨areaIndex (3,4,5),false,(151837/500000)⟩⟩, .regular ⟨.polynomial 37,[43],⟨areaIndex (2,4,5),false,(151837/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[57, 375, 385, 51, 4, 48],⟨areaIndex (1,4,7),false,(96559/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[347, 11, 24, 22, 383, 373, 38],⟨areaIndex (2,7,9),true,(141599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[348, 367, 16, 51, 353, 352],⟨areaIndex (0,1,8),false,(69791/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[349, 368, 17, 52, 398, 42, 389],⟨areaIndex (0,5,8),true,(195623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[52, 31, 379, 27, 38, 48, 36],⟨areaIndex (2,3,7),true,(208771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[349, 15, 375, 0, 7, 385, 383],⟨areaIndex (1,5,7),true,(169319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[350, 16, 376, 1, 6, 7],⟨areaIndex (4,5,7),false,(23073/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[307, 16, 37, 2, 307],⟨areaIndex (2,5,7),false,(389291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[55, 34, 28, 38, 405, 403, 49],⟨areaIndex (0,1,7),true,(18503/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[55, 36, 369, 374, 42, 22, 27],⟨areaIndex (1,8,9),true,(188051/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(188051/1000000)⟩, ⟨areaIndex (0,1,7),true,(18503/125000)⟩, ⟨areaIndex (2,5,7),false,(389291/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(23073/100000)⟩, ⟨areaIndex (1,5,7),true,(169319/1000000)⟩, ⟨areaIndex (2,3,7),true,(208771/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(195623/1000000)⟩, ⟨areaIndex (0,1,8),false,(69791/125000)⟩, ⟨areaIndex (2,7,9),true,(141599/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(96559/250000)⟩, ⟨areaIndex (2,4,5),false,(151837/500000)⟩, ⟨areaIndex (3,4,5),false,(151837/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[18, 36, 370, 372, 390, 31],⟨areaIndex (1,3,8),true,(165427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[19, 37, 371, 373, 357, 389, 10],⟨areaIndex (1,4,8),false,(305169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[20, 38, 372, 374, 312, 4],⟨areaIndex (2,5,8),false,(639079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[352, 365, 42, 22, 14, 353],⟨areaIndex (3,4,7),false,(251317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[20, 39, 366, 40, 50, 31, 404],⟨areaIndex (0,2,7),true,(4263/31250)⟩⟩, .regular ⟨.polynomial 60,[35, 375],⟨areaIndex (2,3,4),true,(696571/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[36, 376],⟨areaIndex (2,3,5),true,(696571/1000000)⟩⟩, .regular ⟨.polynomial 38,[377, 42],⟨areaIndex (3,5,9),true,(705449/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 403, 393],⟨areaIndex (0,1,8),true,(41753/125000)⟩⟩, .regular ⟨.polynomial 62,[4, 407, 14],⟨areaIndex (0,2,3),true,(438187/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[407, 16, 382],⟨areaIndex (0,3,5),true,(381623/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 396, 47],⟨areaIndex (1,5,8),true,(385257/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(385257/1000000)⟩, ⟨areaIndex (0,3,5),true,(381623/1000000)⟩, ⟨areaIndex (0,2,3),true,(438187/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(41753/125000)⟩, ⟨areaIndex (3,5,9),true,(705449/1000000)⟩, ⟨areaIndex (2,3,5),true,(696571/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(696571/1000000)⟩, ⟨areaIndex (0,2,7),true,(4263/31250)⟩, ⟨areaIndex (3,4,7),false,(251317/500000)⟩,
   ⟨areaIndex (2,5,8),false,(639079/1000000)⟩, ⟨areaIndex (1,4,8),false,(305169/500000)⟩, ⟨areaIndex (1,3,8),true,(165427/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 43,[392, 20, 376],⟨areaIndex (2,4,9),true,(327599/1000000)⟩⟩, .regular ⟨.polynomial 63,[420, 2, 418, 3, 374],⟨areaIndex (0,2,5),true,(107869/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[421, 405, 28, 58, 375],⟨areaIndex (1,2,4),true,(3513/31250)⟩⟩, .regular ⟨.polynomial 8,[27, 397, 407, 8, 37],⟨areaIndex (1,2,3),true,(26801/250000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 8, 406, 398, 326],⟨areaIndex (1,3,9),true,(154541/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 387, 22, 389, 35],⟨areaIndex (2,3,8),true,(42563/250000)⟩⟩,
   .regular ⟨.polynomial 57,[30, 10, 408, 31, 328],⟨areaIndex (1,5,9),true,(200919/1000000)⟩⟩, .regular ⟨.polynomial 58,[24, 381, 27, 38, 36],⟨areaIndex (2,5,7),true,(148153/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[40, 382, 39, 384, 23],⟨areaIndex (3,7,9),true,(241989/1000000)⟩⟩, .regular ⟨.polynomial 17,[41, 383, 40, 385, 38],⟨areaIndex (4,5,7),true,(130967/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[55, 419, 407, 48, 46, 420, 383],⟨areaIndex (4,7,8),true,(52961/500000)⟩⟩, .regular ⟨.polynomial 47,[27, 420, 408, 12, 11, 421, 384],⟨areaIndex (5,7,8),true,(123183/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(123183/1000000)⟩, ⟨areaIndex (4,7,8),true,(52961/500000)⟩, ⟨areaIndex (4,5,7),true,(130967/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(241989/1000000)⟩, ⟨areaIndex (2,5,7),true,(148153/1000000)⟩, ⟨areaIndex (1,5,9),true,(200919/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(42563/250000)⟩, ⟨areaIndex (1,3,9),true,(154541/1000000)⟩, ⟨areaIndex (1,2,3),true,(26801/250000)⟩,
   ⟨areaIndex (1,2,4),true,(3513/31250)⟩, ⟨areaIndex (0,2,5),true,(107869/1000000)⟩, ⟨areaIndex (2,4,9),true,(327599/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 69,[409, 49, 24, 422, 52, 421, 385],⟨areaIndex (7,8,9),true,(10633/100000)⟩⟩, .regular ⟨.polynomial 21,[387, 400, 389, 397, 40, 395, 28],⟨areaIndex (3,8,9),true,(202559/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 4, 416, 406, 38, 46, 336],⟨areaIndex (1,4,7),true,(60501/500000)⟩⟩, .regular ⟨.polynomial 64,[17, 394, 16, 48, 13, 402, 337],⟨areaIndex (0,4,8),true,(7207/40000)⟩⟩,
   .regular ⟨.polynomial 22,[398, 9, 413, 20, 27, 390, 44],⟨areaIndex (1,3,7),true,(23347/125000)⟩⟩, .regular ⟨.polynomial 23,[13, 6, 23, 414, 14, 399, 385],⟨areaIndex (2,7,8),true,(48437/500000)⟩⟩,
   .regular ⟨.polynomial 65,[433, 392, 426, 38, 16, 394, 40],⟨areaIndex (0,7,9),true,(69869/500000)⟩⟩, .regular ⟨.polynomial 66,[15, 393, 421, 39, 43, 10, 341],⟨areaIndex (1,7,9),true,(147871/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[27, 427, 2],⟨areaIndex (0,2,8),true,(32629/100000)⟩⟩, .regular ⟨.polynomial 26,[430, 5, 408],⟨areaIndex (0,3,4),true,(14647/40000)⟩⟩,
   .regular ⟨.polynomial 70,[432, 3, 13],⟨areaIndex (0,3,9),true,(474727/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 420, 12],⟨areaIndex (1,4,8),true,(79981/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(79981/250000)⟩, ⟨areaIndex (0,3,9),true,(474727/1000000)⟩, ⟨areaIndex (0,3,4),true,(14647/40000)⟩,
   ⟨areaIndex (0,2,8),true,(32629/100000)⟩, ⟨areaIndex (1,7,9),true,(147871/1000000)⟩, ⟨areaIndex (0,7,9),true,(69869/500000)⟩,
   ⟨areaIndex (2,7,8),true,(48437/500000)⟩, ⟨areaIndex (1,3,7),true,(23347/125000)⟩, ⟨areaIndex (0,4,8),true,(7207/40000)⟩,
   ⟨areaIndex (1,4,7),true,(60501/500000)⟩, ⟨areaIndex (3,8,9),true,(202559/1000000)⟩, ⟨areaIndex (7,8,9),true,(10633/100000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 67,[9, 4, 400],⟨areaIndex (1,4,9),true,(361873/1000000)⟩⟩, .regular ⟨.polynomial 29,[347, 389, 29],⟨areaIndex (2,5,9),false,(695857/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[418, 8, 15],⟨areaIndex (2,4,8),true,(73949/250000)⟩⟩, .regular ⟨.polynomial 52,[414, 409, 16],⟨areaIndex (3,4,7),true,(145961/500000)⟩⟩,
   .regular ⟨.polynomial 53,[412, 410, 16],⟨areaIndex (3,5,7),true,(309183/1000000)⟩⟩, .regular ⟨.polynomial 32,[390, 20, 403],⟨areaIndex (3,5,7),false,(493271/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 391, 404],⟨areaIndex (3,7,9),false,(426077/1000000)⟩⟩, .regular ⟨.polynomial 54,[415, 392, 17],⟨areaIndex (5,8,9),false,(532701/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 408, 406],⟨areaIndex (4,5,9),true,(316967/1000000)⟩⟩, .support 55 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [36, 43] ⟨areaIndex (0,1,4),true,(134739/1000000)⟩,
   .support 35 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [33, 394] ⟨areaIndex (2,5,9),true,(77091/500000)⟩, .regular ⟨.polynomial 59,[31],⟨areaIndex (1,2,5),true,(26801/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(26801/250000)⟩, ⟨areaIndex (2,5,9),true,(77091/500000)⟩, ⟨areaIndex (0,1,4),true,(134739/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(316967/1000000)⟩, ⟨areaIndex (5,8,9),false,(532701/1000000)⟩, ⟨areaIndex (3,7,9),false,(426077/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(493271/1000000)⟩, ⟨areaIndex (3,5,7),true,(309183/1000000)⟩, ⟨areaIndex (3,4,7),true,(145961/500000)⟩,
   ⟨areaIndex (2,4,8),true,(73949/250000)⟩, ⟨areaIndex (2,5,9),false,(695857/1000000)⟩, ⟨areaIndex (1,4,9),true,(361873/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 36,[41],⟨areaIndex (3,4,5),false,(303429/1000000)⟩⟩, .regular ⟨.polynomial 37,[43],⟨areaIndex (2,4,5),false,(303429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[57, 435, 445, 51, 4, 48],⟨areaIndex (1,4,7),false,(384569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[407, 11, 24, 22, 443, 433, 38],⟨areaIndex (2,7,9),true,(142021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[408, 427, 16, 51, 413, 412],⟨areaIndex (0,1,8),false,(111567/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[409, 428, 17, 52, 458, 42, 449],⟨areaIndex (0,5,8),true,(196303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[52, 31, 439, 27, 38, 48, 36],⟨areaIndex (2,3,7),true,(52377/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[409, 15, 435, 0, 7, 445, 443],⟨areaIndex (1,5,7),true,(84703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[410, 16, 436, 1, 6, 7],⟨areaIndex (4,5,7),false,(115143/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[367, 16, 37, 2, 367],⟨areaIndex (2,5,7),false,(388309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[55, 34, 28, 38, 465, 463, 49],⟨areaIndex (0,1,7),true,(74437/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[55, 36, 429, 434, 42, 22, 27],⟨areaIndex (1,8,9),true,(23609/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(23609/125000)⟩, ⟨areaIndex (0,1,7),true,(74437/500000)⟩, ⟨areaIndex (2,5,7),false,(388309/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(115143/500000)⟩, ⟨areaIndex (1,5,7),true,(84703/500000)⟩, ⟨areaIndex (2,3,7),true,(52377/250000)⟩,
   ⟨areaIndex (0,5,8),true,(196303/1000000)⟩, ⟨areaIndex (0,1,8),false,(111567/200000)⟩, ⟨areaIndex (2,7,9),true,(142021/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(384569/1000000)⟩, ⟨areaIndex (2,4,5),false,(303429/1000000)⟩, ⟨areaIndex (3,4,5),false,(303429/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[18, 36, 430, 432, 450, 31],⟨areaIndex (1,3,8),true,(166059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[19, 37, 431, 433, 417, 449, 10],⟨areaIndex (1,4,8),false,(304647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[20, 38, 432, 434, 372, 4],⟨areaIndex (2,5,8),false,(127641/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[412, 425, 42, 22, 14, 413],⟨areaIndex (3,4,7),false,(125491/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[20, 39, 426, 40, 50, 31, 464],⟨areaIndex (0,2,7),true,(17087/125000)⟩⟩, .regular ⟨.polynomial 60,[35, 435],⟨areaIndex (2,3,4),true,(174181/250000)⟩⟩,
   .regular ⟨.polynomial 61,[36, 436],⟨areaIndex (2,3,5),true,(174181/250000)⟩⟩, .regular ⟨.polynomial 38,[437, 42],⟨areaIndex (3,5,9),true,(35309/50000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 463, 453],⟨areaIndex (0,1,8),true,(167437/500000)⟩⟩, .regular ⟨.polynomial 62,[4, 467, 14],⟨areaIndex (0,2,3),true,(109801/250000)⟩⟩,
   .regular ⟨.polynomial 41,[467, 16, 442],⟨areaIndex (0,3,5),true,(382303/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 456, 47],⟨areaIndex (1,5,8),true,(385589/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(385589/1000000)⟩, ⟨areaIndex (0,3,5),true,(382303/1000000)⟩, ⟨areaIndex (0,2,3),true,(109801/250000)⟩,
   ⟨areaIndex (0,1,8),true,(167437/500000)⟩, ⟨areaIndex (3,5,9),true,(35309/50000)⟩, ⟨areaIndex (2,3,5),true,(174181/250000)⟩,
   ⟨areaIndex (2,3,4),true,(174181/250000)⟩, ⟨areaIndex (0,2,7),true,(17087/125000)⟩, ⟨areaIndex (3,4,7),false,(125491/250000)⟩,
   ⟨areaIndex (2,5,8),false,(127641/200000)⟩, ⟨areaIndex (1,4,8),false,(304647/500000)⟩, ⟨areaIndex (1,3,8),true,(166059/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 43,[452, 20, 436],⟨areaIndex (2,4,9),true,(328021/1000000)⟩⟩, .regular ⟨.polynomial 63,[480, 2, 478, 3, 434],⟨areaIndex (0,2,5),true,(27023/250000)⟩⟩,
   .regular ⟨.polynomial 4,[481, 465, 28, 58, 435],⟨areaIndex (1,2,4),true,(56321/500000)⟩⟩, .regular ⟨.polynomial 8,[27, 457, 467, 8, 37],⟨areaIndex (1,2,3),true,(107443/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 8, 466, 458, 386],⟨areaIndex (1,3,9),true,(154813/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 447, 22, 449, 35],⟨areaIndex (2,3,8),true,(85429/500000)⟩⟩,
   .regular ⟨.polynomial 57,[30, 10, 468, 31, 388],⟨areaIndex (1,5,9),true,(201441/1000000)⟩⟩, .regular ⟨.polynomial 58,[24, 441, 27, 38, 36],⟨areaIndex (2,5,7),true,(148787/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[40, 442, 39, 444, 23],⟨areaIndex (3,7,9),true,(242753/1000000)⟩⟩, .regular ⟨.polynomial 17,[41, 443, 40, 445, 38],⟨areaIndex (4,5,7),true,(131203/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[55, 479, 467, 48, 46, 480, 443],⟨areaIndex (4,7,8),true,(26549/250000)⟩⟩, .regular ⟨.polynomial 47,[27, 480, 468, 12, 11, 481, 444],⟨areaIndex (5,7,8),true,(123327/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(123327/1000000)⟩, ⟨areaIndex (4,7,8),true,(26549/250000)⟩, ⟨areaIndex (4,5,7),true,(131203/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(242753/1000000)⟩, ⟨areaIndex (2,5,7),true,(148787/1000000)⟩, ⟨areaIndex (1,5,9),true,(201441/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(85429/500000)⟩, ⟨areaIndex (1,3,9),true,(154813/1000000)⟩, ⟨areaIndex (1,2,3),true,(107443/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(56321/500000)⟩, ⟨areaIndex (0,2,5),true,(27023/250000)⟩, ⟨areaIndex (2,4,9),true,(328021/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 69,[469, 49, 24, 482, 52, 481, 445],⟨areaIndex (7,8,9),true,(106771/1000000)⟩⟩, .regular ⟨.polynomial 21,[447, 460, 449, 457, 40, 455, 28],⟨areaIndex (3,8,9),true,(203121/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 4, 476, 466, 38, 46, 396],⟨areaIndex (1,4,7),true,(60603/500000)⟩⟩, .regular ⟨.polynomial 64,[17, 454, 16, 48, 13, 462, 397],⟨areaIndex (0,4,8),true,(45199/250000)⟩⟩,
   .regular ⟨.polynomial 22,[458, 9, 473, 20, 27, 450, 44],⟨areaIndex (1,3,7),true,(37489/200000)⟩⟩, .regular ⟨.polynomial 23,[13, 6, 23, 474, 14, 459, 445],⟨areaIndex (2,7,8),true,(3879/40000)⟩⟩,
   .regular ⟨.polynomial 65,[493, 452, 486, 38, 16, 454, 40],⟨areaIndex (0,7,9),true,(140049/1000000)⟩⟩, .regular ⟨.polynomial 66,[15, 453, 481, 39, 43, 10, 401],⟨areaIndex (1,7,9),true,(74189/500000)⟩⟩,
   .regular ⟨.polynomial 25,[27, 487, 2],⟨areaIndex (0,2,8),true,(326671/1000000)⟩⟩, .regular ⟨.polynomial 26,[490, 5, 468],⟨areaIndex (0,3,4),true,(91699/250000)⟩⟩,
   .regular ⟨.polynomial 70,[492, 3, 13],⟨areaIndex (0,3,9),true,(237901/500000)⟩⟩, .regular ⟨.polynomial 28,[8, 480, 12],⟨areaIndex (1,4,8),true,(160201/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(160201/500000)⟩, ⟨areaIndex (0,3,9),true,(237901/500000)⟩, ⟨areaIndex (0,3,4),true,(91699/250000)⟩,
   ⟨areaIndex (0,2,8),true,(326671/1000000)⟩, ⟨areaIndex (1,7,9),true,(74189/500000)⟩, ⟨areaIndex (0,7,9),true,(140049/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(3879/40000)⟩, ⟨areaIndex (1,3,7),true,(37489/200000)⟩, ⟨areaIndex (0,4,8),true,(45199/250000)⟩,
   ⟨areaIndex (1,4,7),true,(60603/500000)⟩, ⟨areaIndex (3,8,9),true,(203121/1000000)⟩, ⟨areaIndex (7,8,9),true,(106771/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 67,[9, 4, 460],⟨areaIndex (1,4,9),true,(45323/125000)⟩⟩, .regular ⟨.polynomial 29,[407, 449, 29],⟨areaIndex (2,5,9),false,(347563/500000)⟩⟩,
   .regular ⟨.polynomial 30,[478, 8, 15],⟨areaIndex (2,4,8),true,(296171/1000000)⟩⟩, .regular ⟨.polynomial 52,[474, 469, 16],⟨areaIndex (3,4,7),true,(73049/250000)⟩⟩,
   .regular ⟨.polynomial 53,[472, 470, 16],⟨areaIndex (3,5,7),true,(309327/1000000)⟩⟩, .regular ⟨.polynomial 32,[450, 20, 463],⟨areaIndex (3,5,7),false,(492507/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 451, 464],⟨areaIndex (3,7,9),false,(425933/1000000)⟩⟩, .regular ⟨.polynomial 54,[475, 452, 17],⟨areaIndex (5,8,9),false,(532139/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 468, 466],⟨areaIndex (4,5,9),true,(317203/1000000)⟩⟩, .support 55 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [36, 43] ⟨areaIndex (0,1,4),true,(2116/15625)⟩,
   .support 35 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [33, 454] ⟨areaIndex (2,5,9),true,(154381/1000000)⟩, .regular ⟨.polynomial 59,[31],⟨areaIndex (1,2,5),true,(107443/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(107443/1000000)⟩, ⟨areaIndex (2,5,9),true,(154381/1000000)⟩, ⟨areaIndex (0,1,4),true,(2116/15625)⟩,
   ⟨areaIndex (4,5,9),true,(317203/1000000)⟩, ⟨areaIndex (5,8,9),false,(532139/1000000)⟩, ⟨areaIndex (3,7,9),false,(425933/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(492507/1000000)⟩, ⟨areaIndex (3,5,7),true,(309327/1000000)⟩, ⟨areaIndex (3,4,7),true,(73049/250000)⟩,
   ⟨areaIndex (2,4,8),true,(296171/1000000)⟩, ⟨areaIndex (2,5,9),false,(347563/500000)⟩, ⟨areaIndex (1,4,9),true,(45323/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 36,[41],⟨areaIndex (3,4,5),false,(75819/250000)⟩⟩, .regular ⟨.polynomial 37,[43],⟨areaIndex (2,4,5),false,(75819/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[57, 495, 505, 51, 4, 48],⟨areaIndex (1,4,7),false,(383559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[467, 11, 24, 22, 503, 493, 38],⟨areaIndex (2,7,9),true,(28457/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[468, 487, 16, 51, 517, 41, 508],⟨areaIndex (0,5,8),true,(196701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[51, 30, 498, 26, 37, 47, 35],⟨areaIndex (2,3,7),true,(210003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[468, 14, 494, 0, 6, 504, 502],⟨areaIndex (1,5,7),true,(169487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[469, 15, 495, 1, 5, 6],⟨areaIndex (4,5,7),false,(229997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[426, 15, 36, 2, 426],⟨areaIndex (2,5,7),false,(38767/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[54, 33, 27, 37, 524, 522, 48],⟨areaIndex (0,1,7),true,(37347/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[54, 35, 488, 493, 41, 21, 26],⟨areaIndex (1,8,9),true,(7577/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[17, 35, 489, 491, 509, 30],⟨areaIndex (1,3,8),true,(166443/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(166443/1000000)⟩, ⟨areaIndex (1,8,9),true,(7577/40000)⟩, ⟨areaIndex (0,1,7),true,(37347/250000)⟩,
   ⟨areaIndex (2,5,7),false,(38767/100000)⟩, ⟨areaIndex (4,5,7),false,(229997/1000000)⟩, ⟨areaIndex (1,5,7),true,(169487/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(210003/1000000)⟩, ⟨areaIndex (0,5,8),true,(196701/1000000)⟩, ⟨areaIndex (2,7,9),true,(28457/200000)⟩,
   ⟨areaIndex (1,4,7),false,(383559/1000000)⟩, ⟨areaIndex (2,4,5),false,(75819/250000)⟩, ⟨areaIndex (3,4,5),false,(75819/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[18, 36, 490, 492, 476, 508, 9],⟨areaIndex (1,4,8),false,(304331/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[19, 37, 491, 493, 431, 4],⟨areaIndex (2,5,8),false,(637667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[18, 37, 484, 38, 48, 29, 522],⟨areaIndex (0,2,7),true,(27373/200000)⟩⟩, .regular ⟨.polynomial 60,[33, 493],⟨areaIndex (2,3,4),true,(27873/40000)⟩⟩,
   .regular ⟨.polynomial 61,[34, 494],⟨areaIndex (2,3,5),true,(27873/40000)⟩⟩, .regular ⟨.polynomial 38,[495, 40],⟨areaIndex (3,5,9),true,(706621/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 521, 511],⟨areaIndex (0,1,8),true,(83847/250000)⟩⟩, .regular ⟨.polynomial 62,[4, 525, 13],⟨areaIndex (0,2,3),true,(109967/250000)⟩⟩,
   .regular ⟨.polynomial 41,[525, 15, 500],⟨areaIndex (0,3,5),true,(382701/1000000)⟩⟩, .regular ⟨.polynomial 42,[14, 514, 45],⟨areaIndex (1,5,8),true,(192907/500000)⟩⟩,
   .regular ⟨.polynomial 43,[510, 18, 494],⟨areaIndex (2,4,9),true,(65657/200000)⟩⟩, .regular ⟨.polynomial 63,[538, 2, 536, 3, 492],⟨areaIndex (0,2,5),true,(13529/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(13529/125000)⟩, ⟨areaIndex (2,4,9),true,(65657/200000)⟩, ⟨areaIndex (1,5,8),true,(192907/500000)⟩,
   ⟨areaIndex (0,3,5),true,(382701/1000000)⟩, ⟨areaIndex (0,2,3),true,(109967/250000)⟩, ⟨areaIndex (0,1,8),true,(83847/250000)⟩,
   ⟨areaIndex (3,5,9),true,(706621/1000000)⟩, ⟨areaIndex (2,3,5),true,(27873/40000)⟩, ⟨areaIndex (2,3,4),true,(27873/40000)⟩,
   ⟨areaIndex (0,2,7),true,(27373/200000)⟩, ⟨areaIndex (2,5,8),false,(637667/1000000)⟩, ⟨areaIndex (1,4,8),false,(304331/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 4,[539, 523, 26, 56, 493],⟨areaIndex (1,2,4),true,(112791/1000000)⟩⟩, .regular ⟨.polynomial 8,[25, 515, 525, 8, 35],⟨areaIndex (1,2,3),true,(107601/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 504, 20, 506, 32],⟨areaIndex (2,3,8),true,(42809/250000)⟩⟩, .regular ⟨.polynomial 57,[27, 9, 525, 28, 445],⟨areaIndex (1,5,9),true,(25229/125000)⟩⟩,
   .regular ⟨.polynomial 58,[22, 498, 24, 35, 33],⟨areaIndex (2,5,7),true,(29837/200000)⟩⟩, .regular ⟨.polynomial 17,[37, 499, 36, 501, 21],⟨areaIndex (3,7,9),true,(243227/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[38, 500, 37, 502, 35],⟨areaIndex (4,5,7),true,(131339/1000000)⟩⟩, .regular ⟨.polynomial 46,[52, 536, 524, 45, 43, 537, 500],⟨areaIndex (4,7,8),true,(1662/15625)⟩⟩,
   .regular ⟨.polynomial 47,[25, 537, 525, 11, 10, 538, 501],⟨areaIndex (5,7,8),true,(6171/50000)⟩⟩, .regular ⟨.polynomial 69,[526, 46, 22, 539, 49, 538, 502],⟨areaIndex (7,8,9),true,(26763/250000)⟩⟩,
   .regular ⟨.polynomial 21,[504, 517, 506, 514, 37, 512, 26],⟨areaIndex (3,8,9),true,(203471/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 4, 533, 523, 35, 43, 453],⟨areaIndex (1,4,7),true,(60677/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(60677/500000)⟩, ⟨areaIndex (3,8,9),true,(203471/1000000)⟩, ⟨areaIndex (7,8,9),true,(26763/250000)⟩,
   ⟨areaIndex (5,7,8),true,(6171/50000)⟩, ⟨areaIndex (4,7,8),true,(1662/15625)⟩, ⟨areaIndex (4,5,7),true,(131339/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(243227/1000000)⟩, ⟨areaIndex (2,5,7),true,(29837/200000)⟩, ⟨areaIndex (1,5,9),true,(25229/125000)⟩,
   ⟨areaIndex (2,3,8),true,(42809/250000)⟩, ⟨areaIndex (1,2,3),true,(107601/1000000)⟩, ⟨areaIndex (1,2,4),true,(112791/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 64,[16, 511, 15, 45, 12, 519, 454],⟨areaIndex (0,4,8),true,(90583/500000)⟩⟩, .regular ⟨.polynomial 22,[515, 9, 530, 19, 25, 507, 41],⟨areaIndex (1,3,7),true,(37571/200000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 6, 22, 531, 13, 516, 502],⟨areaIndex (2,7,8),true,(1213/12500)⟩⟩, .regular ⟨.polynomial 25,[24, 542, 0],⟨areaIndex (0,2,8),true,(65381/200000)⟩⟩,
   .regular ⟨.polynomial 26,[545, 3, 523],⟨areaIndex (0,3,4),true,(183583/500000)⟩⟩, .regular ⟨.polynomial 28,[5, 534, 9],⟨areaIndex (1,4,8),true,(160361/500000)⟩⟩,
   .regular ⟨.polynomial 29,[460, 502, 24],⟨areaIndex (2,5,9),false,(138937/200000)⟩⟩, .regular ⟨.polynomial 52,[526, 521, 11],⟨areaIndex (3,4,7),true,(18273/62500)⟩⟩,
   .regular ⟨.polynomial 53,[524, 522, 11],⟨areaIndex (3,5,7),true,(15471/50000)⟩⟩, .regular ⟨.polynomial 32,[502, 15, 515],⟨areaIndex (3,5,7),false,(492033/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 503, 516],⟨areaIndex (3,7,9),false,(5323/12500)⟩⟩, .regular ⟨.polynomial 54,[527, 504, 12],⟨areaIndex (5,8,9),false,(531789/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(531789/1000000)⟩, ⟨areaIndex (3,7,9),false,(5323/12500)⟩, ⟨areaIndex (3,5,7),false,(492033/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(15471/50000)⟩, ⟨areaIndex (3,4,7),true,(18273/62500)⟩, ⟨areaIndex (2,5,9),false,(138937/200000)⟩,
   ⟨areaIndex (1,4,8),true,(160361/500000)⟩, ⟨areaIndex (0,3,4),true,(183583/500000)⟩, ⟨areaIndex (0,2,8),true,(65381/200000)⟩,
   ⟨areaIndex (2,7,8),true,(1213/12500)⟩, ⟨areaIndex (1,3,7),true,(37571/200000)⟩, ⟨areaIndex (0,4,8),true,(90583/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 33,[17, 520, 518],⟨areaIndex (4,5,9),true,(317339/1000000)⟩⟩, .support 55 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [30, 36] ⟨areaIndex (0,1,4),true,(135839/1000000)⟩,
   .support 35 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [27, 506] ⟨areaIndex (2,5,9),true,(30901/200000)⟩, .regular ⟨.polynomial 59,[25],⟨areaIndex (1,2,5),true,(107601/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[35],⟨areaIndex (3,4,5),false,(12127/40000)⟩⟩, .regular ⟨.polynomial 37,[37],⟨areaIndex (2,4,5),false,(12127/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[518, 10, 18, 16, 554, 544, 31],⟨areaIndex (2,7,9),true,(8903/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[519, 538, 13, 43, 568, 34, 559],⟨areaIndex (0,5,8),true,(196947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[43, 24, 549, 20, 30, 40, 29],⟨areaIndex (2,3,7),true,(105159/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[519, 13, 545, 0, 5, 555, 553],⟨areaIndex (1,5,7),true,(169541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[520, 14, 546, 1, 4, 5],⟨areaIndex (4,5,7),false,(229811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[45, 26, 20, 30, 574, 572, 40],⟨areaIndex (0,1,7),true,(149707/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(149707/1000000)⟩, ⟨areaIndex (4,5,7),false,(229811/1000000)⟩, ⟨areaIndex (1,5,7),true,(169541/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(105159/500000)⟩, ⟨areaIndex (0,5,8),true,(196947/1000000)⟩, ⟨areaIndex (2,7,9),true,(8903/62500)⟩,
   ⟨areaIndex (2,4,5),false,(12127/40000)⟩, ⟨areaIndex (3,4,5),false,(12127/40000)⟩, ⟨areaIndex (1,2,5),true,(107601/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(30901/200000)⟩, ⟨areaIndex (0,1,4),true,(135839/1000000)⟩, ⟨areaIndex (4,5,9),true,(317339/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[14, 27, 538, 540, 558, 22],⟨areaIndex (1,3,8),true,(4167/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[518, 531, 31, 16, 8, 519],⟨areaIndex (3,4,7),false,(250653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[14, 28, 532, 29, 38, 22, 570],⟨areaIndex (0,2,7),true,(136971/1000000)⟩⟩, .regular ⟨.polynomial 60,[24, 541],⟨areaIndex (2,3,4),true,(69689/100000)⟩⟩,
   .regular ⟨.polynomial 61,[25, 542],⟨areaIndex (2,3,5),true,(69689/100000)⟩⟩, .regular ⟨.polynomial 38,[543, 31],⟨areaIndex (3,5,9),true,(353451/500000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 569, 559],⟨areaIndex (0,1,8),true,(335707/1000000)⟩⟩, .regular ⟨.polynomial 62,[4, 573, 10],⟨areaIndex (0,2,3),true,(440289/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[573, 12, 548],⟨areaIndex (0,3,5),true,(382947/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 562, 36],⟨areaIndex (1,5,8),true,(385961/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[558, 15, 542],⟨areaIndex (2,4,9),true,(5132/15625)⟩⟩, .regular ⟨.polynomial 63,[586, 2, 584, 3, 540],⟨areaIndex (0,2,5),true,(108319/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(108319/1000000)⟩, ⟨areaIndex (2,4,9),true,(5132/15625)⟩, ⟨areaIndex (1,5,8),true,(385961/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(382947/1000000)⟩, ⟨areaIndex (0,2,3),true,(440289/1000000)⟩, ⟨areaIndex (0,1,8),true,(335707/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(353451/500000)⟩, ⟨areaIndex (2,3,5),true,(69689/100000)⟩, ⟨areaIndex (2,3,4),true,(69689/100000)⟩,
   ⟨areaIndex (0,2,7),true,(136971/1000000)⟩, ⟨areaIndex (3,4,7),false,(250653/500000)⟩, ⟨areaIndex (1,3,8),true,(4167/25000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 4,[587, 571, 22, 46, 541],⟨areaIndex (1,2,4),true,(22577/200000)⟩⟩, .regular ⟨.polynomial 8,[21, 563, 573, 8, 30],⟨areaIndex (1,2,3),true,(1077/10000)⟩⟩,
   .regular ⟨.polynomial 57,[22, 8, 572, 23, 492],⟨areaIndex (1,5,9),true,(202083/1000000)⟩⟩, .regular ⟨.polynomial 17,[31, 545, 30, 547, 16],⟨areaIndex (3,7,9),true,(243531/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[32, 546, 31, 548, 29],⟨areaIndex (4,5,7),true,(5257/40000)⟩⟩, .regular ⟨.polynomial 46,[41, 582, 570, 36, 35, 583, 546],⟨areaIndex (4,7,8),true,(53239/500000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 583, 571, 9, 8, 584, 547],⟨areaIndex (5,7,8),true,(123479/1000000)⟩⟩, .regular ⟨.polynomial 21,[549, 562, 551, 559, 30, 557, 20],⟨areaIndex (3,8,9),true,(203691/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 3, 578, 568, 28, 36, 498],⟨areaIndex (1,4,7),true,(2429/20000)⟩⟩, .regular ⟨.polynomial 22,[559, 6, 574, 15, 20, 551, 33],⟨areaIndex (1,3,7),true,(188113/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 4, 18, 575, 9, 560, 546],⟨areaIndex (2,7,8),true,(48541/500000)⟩⟩, .regular ⟨.polynomial 65,[594, 553, 587, 28, 11, 555, 29],⟨areaIndex (0,7,9),true,(140367/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(140367/1000000)⟩, ⟨areaIndex (2,7,8),true,(48541/500000)⟩, ⟨areaIndex (1,3,7),true,(188113/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(2429/20000)⟩, ⟨areaIndex (3,8,9),true,(203691/1000000)⟩, ⟨areaIndex (5,7,8),true,(123479/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(53239/500000)⟩, ⟨areaIndex (4,5,7),true,(5257/40000)⟩, ⟨areaIndex (3,7,9),true,(243531/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(202083/1000000)⟩, ⟨areaIndex (1,2,3),true,(1077/10000)⟩, ⟨areaIndex (1,2,4),true,(22577/200000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 71,[24, 590, 2],⟨areaIndex (0,1,3),true,(21541/50000)⟩⟩, .regular ⟨.polynomial 70,[591, 1, 9],⟨areaIndex (0,3,9),true,(238449/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 579, 8],⟨areaIndex (1,4,8),true,(10029/31250)⟩⟩, .regular ⟨.polynomial 30,[575, 4, 9],⟨areaIndex (2,4,8),true,(3707/12500)⟩⟩,
   .regular ⟨.polynomial 52,[571, 566, 10],⟨areaIndex (3,4,7),true,(146239/500000)⟩⟩, .regular ⟨.polynomial 52,[27, 567, 11],⟨areaIndex (3,4,8),false,(75457/250000)⟩⟩,
   .regular ⟨.polynomial 53,[570, 568, 11],⟨areaIndex (3,5,7),true,(309479/1000000)⟩⟩, .regular ⟨.polynomial 33,[14, 563, 561],⟨areaIndex (4,5,9),true,(12697/40000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(12697/40000)⟩, ⟨areaIndex (3,5,7),true,(309479/1000000)⟩, ⟨areaIndex (3,4,8),false,(75457/250000)⟩,
   ⟨areaIndex (3,4,7),true,(146239/500000)⟩, ⟨areaIndex (2,4,8),true,(3707/12500)⟩, ⟨areaIndex (1,4,8),true,(10029/31250)⟩,
   ⟨areaIndex (0,3,9),true,(238449/500000)⟩, ⟨areaIndex (0,1,3),true,(21541/50000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(21541/50000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(335707/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(382947/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(238449/500000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(140367/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(188113/1000000)⟩, ⟨areaIndex (1,4,8),true,(10029/31250)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(69689/100000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(3707/12500)⟩, ⟨areaIndex (2,4,9),true,(5132/15625)⟩, ⟨areaIndex (3,4,7),true,(146239/500000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(75457/250000)⟩, ⟨areaIndex (3,5,7),true,(309479/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(353451/500000)⟩, ⟨areaIndex (3,7,9),true,(243531/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(203691/1000000)⟩, ⟨areaIndex (4,5,9),true,(12697/40000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state45.contains) = true := by decide +kernel
  intro e he
  exact hb46 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmpmpmmStage0
