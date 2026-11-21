module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmpmppm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmppmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((126073/1000000),(295331/500000)), ((6651/62500),(113743/250000)), ((431091/1000000),(844037/1000000)), ((18967/40000),(907/1000)), ((6651/62500),(113743/250000)), ((334101/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((6709/15625),(844019/1000000)), ((89147/500000),(163103/250000)), ((24927/125000),(315647/500000)), ((58241/200000),(156461/200000)), ((406721/500000),(1)), ((155387/500000),(74353/100000))]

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
  [⟨areaIndex (2,5,9),false,(88943809123/100000000000)⟩, ⟨areaIndex (2,4,5),false,(58406298887/100000000000)⟩, ⟨areaIndex (2,3,5),false,(959908537/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(6079421803/6250000000)⟩, ⟨areaIndex (1,4,9),false,(55849/62500)⟩, ⟨areaIndex (1,4,5),false,(113743/250000)⟩,
   ⟨areaIndex (1,3,5),false,(61881457/62500000)⟩, ⟨areaIndex (1,3,4),false,(55849/62500)⟩, ⟨areaIndex (1,2,9),false,(54844334213/100000000000)⟩,
   ⟨areaIndex (1,2,4),false,(737621/1000000)⟩, ⟨areaIndex (1,2,3),false,(669022247/1000000000)⟩, ⟨areaIndex (0,5,9),false,(873927/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(53391991149/62500000000)⟩, ⟨areaIndex (0,3,5),false,(873927/1000000)⟩, ⟨areaIndex (0,3,4),false,(26152605549/31250000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(737626723299/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(41263291231/62500000000)⟩,
   ⟨areaIndex (0,1,5),false,(99403078761/250000000000)⟩, ⟨areaIndex (0,1,4),false,(113743/250000)⟩, ⟨areaIndex (0,1,3),false,(91823366567/125000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(6651/62500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (88943809123/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (58406298887/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (959908537/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (6079421803/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (55849/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (113743/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (61881457/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (55849/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (54844334213/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (737621/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (669022247/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (873927/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (53391991149/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (873927/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (26152605549/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (737626723299/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (41263291231/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (99403078761/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (113743/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (91823366567/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (6651/62500) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 1 2 5 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 7 1 3 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 9 1 3 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 0 4 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 0 5 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 3 5 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 5 1 3 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 9 1 3 5 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 3 7 1 2 5 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 7 1 3 4 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,1,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,5,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,7,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,5,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,3,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,4,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (0,5,7) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (0,5,9) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,2,4) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,3,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨7,0,2,5,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 0 7 2 3 5 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 8 1 2 3 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 8 2 3 5 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 1 4 5 7 8 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 4 1 3 7 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (1,3,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,4,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (0,1,3) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,1,9) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (0,3,5) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (1,8,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (2,8,9) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 2 7 0 1 5 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 2 8 0 1 5 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 4 8 0 1 3 5

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,4,7,8)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (2,3,4,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (2,3,4) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 7 8 2 3 4 5

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (2,5,7,8)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,5,8,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 54, 32],⟨areaIndex (1,4,7),false,(11056/15625)⟩⟩, .regular ⟨.polynomial 1,[8, 54, 50],⟨areaIndex (3,4,8),false,(32599/62500)⟩⟩,
   .regular ⟨.polynomial 2,[5, 46, 24],⟨areaIndex (1,5,7),false,(196677/250000)⟩⟩, .regular ⟨.polynomial 3,[76, 49, 75, 60, 20],⟨areaIndex (1,2,5),true,(110859/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 53, 57, 55, 11],⟨areaIndex (1,5,8),true,(52727/500000)⟩⟩, .regular ⟨.polynomial 5,[59, 53, 57, 55, 12],⟨areaIndex (1,7,9),true,(20253/200000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 41, 47, 43, 8],⟨areaIndex (2,7,9),true,(23567/250000)⟩⟩, .regular ⟨.polynomial 7,[47, 37, 42, 40, 9],⟨areaIndex (4,5,9),true,(23567/250000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 46, 57, 50, 6],⟨areaIndex (1,2,8),true,(99493/1000000)⟩⟩, .regular ⟨.polynomial 9,[71, 3, 69, 55, 26],⟨areaIndex (5,7,9),true,(140553/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 81, 0, 83, 3, 82, 10],⟨areaIndex (0,1,7),true,(11207/100000)⟩⟩, .regular ⟨.polynomial 11,[67, 71, 42, 0, 63, 78, 15],⟨areaIndex (0,3,7),true,(3529/31250)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(3529/31250)⟩, ⟨areaIndex (0,1,7),true,(11207/100000)⟩, ⟨areaIndex (5,7,9),true,(140553/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(99493/1000000)⟩, ⟨areaIndex (4,5,9),true,(23567/250000)⟩, ⟨areaIndex (2,7,9),true,(23567/250000)⟩,
   ⟨areaIndex (1,7,9),true,(20253/200000)⟩, ⟨areaIndex (1,5,8),true,(52727/500000)⟩, ⟨areaIndex (1,2,5),true,(110859/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(196677/250000)⟩, ⟨areaIndex (3,4,8),false,(32599/62500)⟩, ⟨areaIndex (1,4,7),false,(11056/15625)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[67, 72, 59, 81, 66, 74, 29],⟨areaIndex (3,5,7),true,(176361/1000000)⟩⟩, .regular ⟨.polynomial 13,[80, 65, 73, 69, 78, 67, 33],⟨areaIndex (4,7,9),true,(31701/200000)⟩⟩,
   .regular ⟨.polynomial 14,[78, 66, 74, 69, 76, 68, 34],⟨areaIndex (5,7,9),true,(31701/200000)⟩⟩, .regular ⟨.polynomial 15,[2, 64, 38, 71, 44, 66, 14],⟨areaIndex (3,5,8),true,(6419/50000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 51, 44, 12, 68, 53, 18],⟨areaIndex (1,7,9),true,(6563/62500)⟩⟩, .regular ⟨.polynomial 17,[4, 74, 64, 58, 71, 52, 23],⟨areaIndex (2,7,9),true,(107959/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 46, 53, 72, 75, 5, 21],⟨areaIndex (2,3,7),true,(93813/1000000)⟩⟩, .regular ⟨.polynomial 19,[75, 42, 68, 6, 72, 45, 16],⟨areaIndex (3,4,8),true,(13587/100000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 8, 74],⟨areaIndex (0,1,3),true,(158999/500000)⟩⟩, .regular ⟨.polynomial 21,[91, 87, 1],⟨areaIndex (0,3,4),true,(32187/100000)⟩⟩,
   .regular ⟨.polynomial 22,[92, 85, 6],⟨areaIndex (0,3,5),true,(15719/50000)⟩⟩, .regular ⟨.polynomial 23,[14, 72, 61],⟨areaIndex (1,2,4),true,(285493/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(285493/1000000)⟩, ⟨areaIndex (0,3,5),true,(15719/50000)⟩, ⟨areaIndex (0,3,4),true,(32187/100000)⟩,
   ⟨areaIndex (0,1,3),true,(158999/500000)⟩, ⟨areaIndex (3,4,8),true,(13587/100000)⟩, ⟨areaIndex (2,3,7),true,(93813/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(107959/1000000)⟩, ⟨areaIndex (1,7,9),true,(6563/62500)⟩, ⟨areaIndex (3,5,8),true,(6419/50000)⟩,
   ⟨areaIndex (5,7,9),true,(31701/200000)⟩, ⟨areaIndex (4,7,9),true,(31701/200000)⟩, ⟨areaIndex (3,5,7),true,(176361/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[19, 69, 47],⟨areaIndex (1,5,7),true,(145727/500000)⟩⟩, .regular ⟨.polynomial 25,[70, 8, 46],⟨areaIndex (1,8,9),true,(4547/15625)⟩⟩,
   .regular ⟨.polynomial 26,[7, 60, 55],⟨areaIndex (2,3,8),true,(279813/1000000)⟩⟩, .regular ⟨.polynomial 27,[27, 9, 12],⟨areaIndex (2,5,7),false,(24919/40000)⟩⟩,
   .support 28 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [4, 29] ⟨areaIndex (1,2,5),true,(1914/15625)⟩, .support 29 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [93, 1] ⟨areaIndex (0,2,5),true,(109097/1000000)⟩,
   .regular ⟨.polynomial 30,[63],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 31,[71],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, false⟩,[49, 15, 92, 21, 51, 44],⟨areaIndex (0,4,7),false,(82769/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[50, 16, 93, 22, 105, 36],⟨areaIndex (1,5,7),false,(333093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[51, 17, 94, 23, 4, 5, 34],⟨areaIndex (2,5,7),false,(23523/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[52, 18, 95, 24, 13, 91, 66],⟨areaIndex (3,4,7),true,(214061/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(214061/1000000)⟩, ⟨areaIndex (2,5,7),false,(23523/40000)⟩, ⟨areaIndex (1,5,7),false,(333093/500000)⟩,
   ⟨areaIndex (0,4,7),false,(82769/125000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(109097/1000000)⟩, ⟨areaIndex (1,2,5),true,(1914/15625)⟩, ⟨areaIndex (2,5,7),false,(24919/40000)⟩,
   ⟨areaIndex (2,3,8),true,(279813/1000000)⟩, ⟨areaIndex (1,8,9),true,(4547/15625)⟩, ⟨areaIndex (1,5,7),true,(145727/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[53, 19, 96, 25, 13, 91, 66],⟨areaIndex (3,5,7),true,(212869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[54, 20, 97, 26, 107, 90, 64],⟨areaIndex (3,7,8),true,(149/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[52, 18, 104, 108, 98, 66, 24],⟨areaIndex (7,8,9),true,(100279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[6, 63, 100, 105, 112, 15, 97],⟨areaIndex (1,2,8),true,(24007/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[47, 4, 90, 94, 47],⟨areaIndex (1,4,7),false,(586523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[47, 4, 16, 95, 98, 82, 76],⟨areaIndex (2,7,9),true,(149451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 66, 87, 91, 114, 110, 106],⟨areaIndex (0,5,8),true,(30623/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[2, 67, 88, 92, 91, 29],⟨areaIndex (4,8,9),true,(67587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,5, true⟩,[48, 0, 18, 93, 95, 90],⟨areaIndex (1,5,8),true,(26721/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[11, 68, 90, 0, 101, 78, 9],⟨areaIndex (3,4,8),true,(196323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[12, 69, 91, 1, 101, 9],⟨areaIndex (3,5,8),true,(26207/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[13, 70, 92, 2, 95, 39, 33],⟨areaIndex (4,8,9),true,(188297/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(188297/1000000)⟩, ⟨areaIndex (3,5,8),true,(26207/200000)⟩, ⟨areaIndex (3,4,8),true,(196323/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(26721/250000)⟩, ⟨areaIndex (4,8,9),true,(67587/500000)⟩, ⟨areaIndex (0,5,8),true,(30623/250000)⟩,
   ⟨areaIndex (2,7,9),true,(149451/1000000)⟩, ⟨areaIndex (1,4,7),false,(586523/1000000)⟩, ⟨areaIndex (1,2,8),true,(24007/200000)⟩,
   ⟨areaIndex (7,8,9),true,(100279/1000000)⟩, ⟨areaIndex (3,7,8),true,(149/1250)⟩, ⟨areaIndex (3,5,7),true,(212869/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[17, 11, 85, 29, 121, 27, 120],⟨areaIndex (0,1,7),true,(162211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[18, 2, 85, 22, 122, 28, 121],⟨areaIndex (0,1,8),true,(11607/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 73, 84, 86, 85, 35],⟨areaIndex (5,8,9),true,(134817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[51, 36, 9, 88, 51],⟨areaIndex (5,7,9),false,(115247/250000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 76],⟨areaIndex (1,3,4),true,(14381/20000)⟩⟩, .regular ⟨.polynomial 33,[15, 76],⟨areaIndex (1,3,5),true,(14381/20000)⟩⟩,
   .regular ⟨.polynomial 34,[78, 15],⟨areaIndex (1,4,9),true,(700129/1000000)⟩⟩, .regular ⟨.polynomial 35,[17, 78],⟨areaIndex (2,3,5),true,(14381/20000)⟩⟩,
   .regular ⟨.polynomial 36,[79, 17],⟨areaIndex (2,5,9),true,(700129/1000000)⟩⟩, .regular ⟨.polynomial 37,[127, 123, 11],⟨areaIndex (0,3,4),true,(382323/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[124, 117, 10],⟨areaIndex (0,4,9),true,(374297/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 120, 82],⟨areaIndex (0,5,7),true,(77123/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(77123/250000)⟩, ⟨areaIndex (0,4,9),true,(374297/1000000)⟩, ⟨areaIndex (0,3,4),true,(382323/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(700129/1000000)⟩, ⟨areaIndex (2,3,5),true,(14381/20000)⟩, ⟨areaIndex (1,4,9),true,(700129/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(14381/20000)⟩, ⟨areaIndex (1,3,4),true,(14381/20000)⟩, ⟨areaIndex (5,7,9),false,(115247/250000)⟩,
   ⟨areaIndex (5,8,9),true,(134817/1000000)⟩, ⟨areaIndex (0,1,8),true,(11607/100000)⟩, ⟨areaIndex (0,1,7),true,(162211/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[17, 119, 9],⟨areaIndex (0,5,9),true,(350309/1000000)⟩⟩, .regular ⟨.polynomial 41,[21, 110, 99],⟨areaIndex (1,2,4),true,(61207/200000)⟩⟩,
   .regular ⟨.polynomial 42,[116, 107, 24],⟨areaIndex (1,3,8),true,(763/2500)⟩⟩, .regular ⟨.polynomial 43,[1, 115, 120, 10, 67],⟨areaIndex (1,2,3),true,(53343/500000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 113, 1, 115, 71],⟨areaIndex (1,5,8),true,(111181/1000000)⟩⟩, .regular ⟨.polynomial 44,[1, 96, 12, 106, 33],⟨areaIndex (1,3,9),true,(106509/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 97, 107, 99, 34],⟨areaIndex (3,5,9),true,(13093/125000)⟩⟩, .regular ⟨.polynomial 7,[107, 0, 10, 100, 36],⟨areaIndex (4,5,9),true,(13001/125000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 26, 128, 105, 16],⟨areaIndex (0,2,7),true,(156297/1000000)⟩⟩, .regular ⟨.polynomial 47,[13, 129, 2, 0, 110, 9, 69],⟨areaIndex (0,3,7),true,(62923/500000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 27, 14, 20, 41, 140, 76],⟨areaIndex (0,2,8),true,(108999/1000000)⟩⟩, .regular ⟨.polynomial 49,[4, 0, 14, 141, 112, 28, 40],⟨areaIndex (0,8,9),true,(19387/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(19387/200000)⟩, ⟨areaIndex (0,2,8),true,(108999/1000000)⟩, ⟨areaIndex (0,3,7),true,(62923/500000)⟩,
   ⟨areaIndex (0,2,7),true,(156297/1000000)⟩, ⟨areaIndex (4,5,9),true,(13001/125000)⟩, ⟨areaIndex (3,5,9),true,(13093/125000)⟩,
   ⟨areaIndex (1,3,9),true,(106509/1000000)⟩, ⟨areaIndex (1,5,8),true,(111181/1000000)⟩, ⟨areaIndex (1,2,3),true,(53343/500000)⟩,
   ⟨areaIndex (1,3,8),true,(763/2500)⟩, ⟨areaIndex (1,2,4),true,(61207/200000)⟩, ⟨areaIndex (0,5,9),true,(350309/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 13,[139, 6, 132, 19, 13, 126, 92],⟨areaIndex (4,7,9),true,(22359/125000)⟩⟩, .regular ⟨.polynomial 14,[13, 7, 133, 19, 12, 127, 93],⟨areaIndex (5,7,9),true,(180111/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[37, 123, 97, 21, 36, 125, 33],⟨areaIndex (3,5,8),true,(169393/1000000)⟩⟩, .regular ⟨.polynomial 50,[98, 20, 36, 126, 1, 124, 34],⟨areaIndex (5,8,9),true,(78883/500000)⟩⟩,
   .regular ⟨.polynomial 51,[130, 114, 38, 14, 13, 115, 44],⟨areaIndex (1,7,8),true,(50979/500000)⟩⟩, .regular ⟨.polynomial 16,[131, 20, 105, 48, 11, 114, 46],⟨areaIndex (1,7,9),true,(117111/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[49, 106, 21, 132, 135, 41, 81],⟨areaIndex (2,3,7),true,(49501/500000)⟩⟩, .regular ⟨.polynomial 20,[30, 9, 133],⟨areaIndex (0,1,3),true,(381057/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[150, 37, 5],⟨areaIndex (0,3,5),true,(76977/200000)⟩⟩, .regular ⟨.polynomial 52,[135, 4, 43],⟨areaIndex (1,3,8),true,(157079/500000)⟩⟩,
   .regular ⟨.polynomial 53,[131, 5, 106],⟨areaIndex (1,4,7),true,(143979/500000)⟩⟩, .regular ⟨.polynomial 24,[18, 6, 106],⟨areaIndex (1,5,7),true,(306139/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(306139/1000000)⟩, ⟨areaIndex (1,4,7),true,(143979/500000)⟩, ⟨areaIndex (1,3,8),true,(157079/500000)⟩,
   ⟨areaIndex (0,3,5),true,(76977/200000)⟩, ⟨areaIndex (0,1,3),true,(381057/1000000)⟩, ⟨areaIndex (2,3,7),true,(49501/500000)⟩,
   ⟨areaIndex (1,7,9),true,(117111/1000000)⟩, ⟨areaIndex (1,7,8),true,(50979/500000)⟩, ⟨areaIndex (5,8,9),true,(78883/500000)⟩,
   ⟨areaIndex (3,5,8),true,(169393/1000000)⟩, ⟨areaIndex (5,7,9),true,(180111/1000000)⟩, ⟨areaIndex (4,7,9),true,(22359/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[5, 118, 46],⟨areaIndex (2,3,8),true,(155601/500000)⟩⟩, .regular ⟨.polynomial 27,[85, 43, 11],⟨areaIndex (2,5,7),false,(559877/1000000)⟩⟩,
   .support 28 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [24, 87] ⟨areaIndex (1,2,5),true,(131309/1000000)⟩, .support 29 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [27, 1] ⟨areaIndex (0,2,5),true,(139657/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, false⟩,[105, 10, 148, 39, 107, 100],⟨areaIndex (0,4,7),false,(161623/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[106, 11, 149, 40, 161, 92],⟨areaIndex (1,5,7),false,(12933/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[107, 12, 150, 41, 32, 37, 121],⟨areaIndex (3,4,7),true,(58127/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[108, 13, 151, 42, 161, 9, 118],⟨areaIndex (3,7,8),true,(124153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[107, 50, 152, 23, 4, 92],⟨areaIndex (2,5,7),false,(137159/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[108, 51, 153, 24, 12, 37, 26],⟨areaIndex (3,5,7),true,(7731/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[108, 48, 160, 164, 154, 122, 21],⟨areaIndex (7,8,9),true,(51271/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[6, 119, 156, 161, 168, 33, 153],⟨areaIndex (1,2,8),true,(24729/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(24729/200000)⟩, ⟨areaIndex (7,8,9),true,(51271/500000)⟩, ⟨areaIndex (3,5,7),true,(7731/31250)⟩,
   ⟨areaIndex (2,5,7),false,(137159/250000)⟩, ⟨areaIndex (3,7,8),true,(124153/1000000)⟩, ⟨areaIndex (3,4,7),true,(58127/250000)⟩,
   ⟨areaIndex (1,5,7),false,(12933/20000)⟩, ⟨areaIndex (0,4,7),false,(161623/250000)⟩, ⟨areaIndex (0,2,5),true,(139657/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(131309/1000000)⟩, ⟨areaIndex (2,5,7),false,(559877/1000000)⟩, ⟨areaIndex (2,3,8),true,(155601/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[103, 5, 13, 150, 103],⟨areaIndex (1,4,7),false,(142019/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[104, 51, 146, 15, 43, 148],⟨areaIndex (1,5,8),true,(14031/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[105, 52, 147, 16, 102, 129],⟨areaIndex (4,8,9),false,(476747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[105, 5, 15, 153, 156, 140, 42],⟨areaIndex (2,7,9),true,(150027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[3, 124, 23, 149, 172, 168, 40],⟨areaIndex (0,5,8),true,(64139/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[11, 124, 24, 3, 48, 134, 10],⟨areaIndex (3,4,8),true,(207253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[12, 125, 25, 4, 36, 35, 130],⟨areaIndex (3,8,9),true,(48397/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[13, 126, 26, 5, 48, 35, 30],⟨areaIndex (4,8,9),true,(12671/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[73, 10, 141, 25, 177, 24, 176],⟨areaIndex (0,1,7),true,(22701/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[74, 30, 141, 20, 178, 25, 177],⟨areaIndex (0,1,8),true,(15317/125000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 130],⟨areaIndex (1,3,4),true,(724003/1000000)⟩⟩, .regular ⟨.polynomial 33,[15, 130],⟨areaIndex (1,3,5),true,(724003/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(724003/1000000)⟩, ⟨areaIndex (1,3,4),true,(724003/1000000)⟩, ⟨areaIndex (0,1,8),true,(15317/125000)⟩,
   ⟨areaIndex (0,1,7),true,(22701/125000)⟩, ⟨areaIndex (4,8,9),true,(12671/62500)⟩, ⟨areaIndex (3,8,9),true,(48397/500000)⟩,
   ⟨areaIndex (3,4,8),true,(207253/1000000)⟩, ⟨areaIndex (0,5,8),true,(64139/500000)⟩, ⟨areaIndex (2,7,9),true,(150027/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(476747/1000000)⟩, ⟨areaIndex (1,5,8),true,(14031/125000)⟩, ⟨areaIndex (1,4,7),false,(142019/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[132, 13],⟨areaIndex (1,4,9),true,(87799/125000)⟩⟩, .regular ⟨.polynomial 35,[17, 132],⟨areaIndex (2,3,5),true,(724003/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[133, 15],⟨areaIndex (2,5,9),true,(87799/125000)⟩⟩, .regular ⟨.polynomial 54,[6, 41, 165],⟨areaIndex (0,1,3),true,(200227/500000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 172, 34],⟨areaIndex (0,1,9),true,(391719/1000000)⟩⟩, .regular ⟨.polynomial 56,[183, 12, 38],⟨areaIndex (0,3,5),true,(390671/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[180, 42, 10],⟨areaIndex (0,4,9),true,(392671/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 176, 138],⟨areaIndex (0,5,7),true,(157139/500000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 44, 40],⟨areaIndex (0,5,9),true,(382979/1000000)⟩⟩, .regular ⟨.polynomial 41,[21, 166, 155],⟨areaIndex (1,2,4),true,(61929/200000)⟩⟩,
   .regular ⟨.polynomial 42,[172, 41, 26],⟨areaIndex (1,3,8),true,(319111/1000000)⟩⟩, .regular ⟨.polynomial 57,[42, 41, 24],⟨areaIndex (1,8,9),true,(321611/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(321611/1000000)⟩, ⟨areaIndex (1,3,8),true,(319111/1000000)⟩, ⟨areaIndex (1,2,4),true,(61929/200000)⟩,
   ⟨areaIndex (0,5,9),true,(382979/1000000)⟩, ⟨areaIndex (0,5,7),true,(157139/500000)⟩, ⟨areaIndex (0,4,9),true,(392671/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(390671/1000000)⟩, ⟨areaIndex (0,1,9),true,(391719/1000000)⟩, ⟨areaIndex (0,1,3),true,(200227/500000)⟩,
   ⟨areaIndex (2,5,9),true,(87799/125000)⟩, ⟨areaIndex (2,3,5),true,(724003/1000000)⟩, ⟨areaIndex (1,4,9),true,(87799/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 58,[154, 20, 25],⟨areaIndex (2,8,9),true,(345569/1000000)⟩⟩, .regular ⟨.polynomial 43,[3, 55, 178, 14, 125],⟨areaIndex (1,2,3),true,(56129/500000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 171, 3, 173, 129],⟨areaIndex (1,5,8),true,(113353/1000000)⟩⟩, .regular ⟨.polynomial 44,[1, 154, 16, 164, 91],⟨areaIndex (1,3,9),true,(107867/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 155, 165, 157, 92],⟨areaIndex (3,5,9),true,(105383/1000000)⟩⟩, .regular ⟨.polynomial 7,[165, 0, 14, 158, 94],⟨areaIndex (4,5,9),true,(26109/250000)⟩⟩,
   .regular ⟨.polynomial 59,[175, 5, 6, 164, 27],⟨areaIndex (1,2,8),true,(32537/250000)⟩⟩, .regular ⟨.polynomial 11,[20, 187, 158, 22, 3, 194, 131],⟨areaIndex (0,3,7),true,(12793/100000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 27, 18, 22, 41, 198, 134],⟨areaIndex (0,2,8),true,(116481/1000000)⟩⟩, .regular ⟨.polynomial 49,[4, 0, 18, 199, 170, 28, 98],⟨areaIndex (0,8,9),true,(98707/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[197, 6, 190, 23, 15, 184, 150],⟨areaIndex (4,7,9),true,(182341/1000000)⟩⟩, .regular ⟨.polynomial 14,[15, 7, 191, 23, 14, 185, 151],⟨areaIndex (5,7,9),true,(93147/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(93147/500000)⟩, ⟨areaIndex (4,7,9),true,(182341/1000000)⟩, ⟨areaIndex (0,8,9),true,(98707/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(116481/1000000)⟩, ⟨areaIndex (0,3,7),true,(12793/100000)⟩, ⟨areaIndex (1,2,8),true,(32537/250000)⟩,
   ⟨areaIndex (4,5,9),true,(26109/250000)⟩, ⟨areaIndex (3,5,9),true,(105383/1000000)⟩, ⟨areaIndex (1,3,9),true,(107867/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(113353/1000000)⟩, ⟨areaIndex (1,2,3),true,(56129/500000)⟩, ⟨areaIndex (2,8,9),true,(345569/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 15,[38, 181, 155, 25, 40, 183, 35],⟨areaIndex (3,5,8),true,(45571/250000)⟩⟩, .regular ⟨.polynomial 50,[156, 24, 38, 184, 1, 182, 36],⟨areaIndex (5,8,9),true,(20587/125000)⟩⟩,
   .regular ⟨.polynomial 51,[188, 172, 42, 16, 15, 173, 102],⟨areaIndex (1,7,8),true,(26619/250000)⟩⟩, .regular ⟨.polynomial 16,[189, 24, 163, 48, 11, 172, 104],⟨areaIndex (1,7,9),true,(14833/125000)⟩⟩,
   .regular ⟨.polynomial 60,[208, 36, 19, 194, 23, 173, 139],⟨areaIndex (0,2,7),true,(40829/250000)⟩⟩, .regular ⟨.polynomial 61,[209, 16, 20, 10, 24, 173, 140],⟨areaIndex (0,2,8),true,(60867/500000)⟩⟩,
   .regular ⟨.polynomial 18,[51, 166, 27, 192, 195, 44, 141],⟨areaIndex (2,3,7),true,(51681/500000)⟩⟩, .regular ⟨.polynomial 62,[27, 164, 25, 188, 211, 37, 145],⟨areaIndex (0,4,8),true,(93777/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[35, 12, 194],⟨areaIndex (0,1,3),true,(201269/500000)⟩⟩, .regular ⟨.polynomial 21,[211, 1, 39],⟨areaIndex (0,3,4),true,(39403/100000)⟩⟩,
   .regular ⟨.polynomial 22,[212, 41, 9],⟨areaIndex (0,3,5),true,(201781/500000)⟩⟩, .regular ⟨.polynomial 63,[3, 204, 167],⟨areaIndex (0,4,7),true,(279777/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(279777/1000000)⟩, ⟨areaIndex (0,3,5),true,(201781/500000)⟩, ⟨areaIndex (0,3,4),true,(39403/100000)⟩,
   ⟨areaIndex (0,1,3),true,(201269/500000)⟩, ⟨areaIndex (0,4,8),true,(93777/1000000)⟩, ⟨areaIndex (2,3,7),true,(51681/500000)⟩,
   ⟨areaIndex (0,2,8),true,(60867/500000)⟩, ⟨areaIndex (0,2,7),true,(40829/250000)⟩, ⟨areaIndex (1,7,9),true,(14833/125000)⟩,
   ⟨areaIndex (1,7,8),true,(26619/250000)⟩, ⟨areaIndex (5,8,9),true,(20587/125000)⟩, ⟨areaIndex (3,5,8),true,(45571/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[17, 193, 182],⟨areaIndex (1,2,4),true,(79037/250000)⟩⟩, .regular ⟨.polynomial 52,[199, 10, 53],⟨areaIndex (1,3,8),true,(323629/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[195, 11, 170],⟨areaIndex (1,4,7),true,(73119/250000)⟩⟩, .regular ⟨.polynomial 24,[24, 12, 170],⟨areaIndex (1,5,7),true,(312829/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 187, 57],⟨areaIndex (2,3,4),true,(42887/100000)⟩⟩, .support 28 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [4, 150] ⟨areaIndex (1,2,5),true,(135649/1000000)⟩,
   .support 29 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [34, 57] ⟨areaIndex (0,2,5),true,(14573/100000)⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (2,4,5),false,(57113/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[169, 16, 212, 47, 224, 155],⟨areaIndex (1,5,7),false,(644143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[170, 17, 213, 48, 11, 46, 184],⟨areaIndex (3,4,7),true,(235991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[171, 18, 214, 49, 224, 8, 51],⟨areaIndex (3,7,8),true,(12653/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[170, 55, 215, 18, 4, 155],⟨areaIndex (2,5,7),false,(546469/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(546469/1000000)⟩, ⟨areaIndex (3,7,8),true,(12653/100000)⟩, ⟨areaIndex (3,4,7),true,(235991/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(644143/1000000)⟩, ⟨areaIndex (2,4,5),false,(57113/100000)⟩, ⟨areaIndex (0,2,5),true,(14573/100000)⟩,
   ⟨areaIndex (1,2,5),true,(135649/1000000)⟩, ⟨areaIndex (2,3,4),true,(42887/100000)⟩, ⟨areaIndex (1,5,7),true,(312829/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(73119/250000)⟩, ⟨areaIndex (1,3,8),true,(323629/1000000)⟩, ⟨areaIndex (1,2,4),true,(79037/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[171, 56, 216, 19, 13, 46, 31],⟨areaIndex (3,5,7),true,(252741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[171, 55, 17, 227, 217, 185, 26],⟨areaIndex (7,8,9),true,(6433/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[165, 4, 11, 212, 165],⟨areaIndex (1,4,7),false,(564593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[166, 57, 208, 13, 51, 210],⟨areaIndex (1,5,8),true,(113891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[167, 58, 209, 14, 164, 191],⟨areaIndex (4,8,9),false,(116819/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[167, 4, 13, 215, 218, 202, 50],⟨areaIndex (2,7,9),true,(150239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[3, 186, 27, 211, 234, 230, 46],⟨areaIndex (0,5,8),true,(129449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[10, 186, 28, 3, 56, 196, 9],⟨areaIndex (3,4,8),true,(41877/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[11, 187, 29, 4, 40, 39, 192],⟨areaIndex (3,8,9),true,(97193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[12, 188, 30, 5, 56, 39, 34],⟨areaIndex (4,8,9),true,(102271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[135, 9, 203, 27, 239, 25, 238],⟨areaIndex (0,1,7),true,(23527/125000)⟩⟩, .regular ⟨.polynomial 32,[12, 191],⟨areaIndex (1,3,4),true,(36319/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(36319/50000)⟩, ⟨areaIndex (0,1,7),true,(23527/125000)⟩, ⟨areaIndex (4,8,9),true,(102271/500000)⟩,
   ⟨areaIndex (3,8,9),true,(97193/1000000)⟩, ⟨areaIndex (3,4,8),true,(41877/200000)⟩, ⟨areaIndex (0,5,8),true,(129449/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(150239/1000000)⟩, ⟨areaIndex (4,8,9),false,(116819/250000)⟩, ⟨areaIndex (1,5,8),true,(113891/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(564593/1000000)⟩, ⟨areaIndex (7,8,9),true,(6433/62500)⟩, ⟨areaIndex (3,5,7),true,(252741/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[13, 191],⟨areaIndex (1,3,5),true,(36319/50000)⟩⟩, .regular ⟨.polynomial 34,[193, 11],⟨areaIndex (1,4,9),true,(351389/500000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 193],⟨areaIndex (2,3,5),true,(36319/50000)⟩⟩, .regular ⟨.polynomial 36,[194, 13],⟨areaIndex (2,5,9),true,(351389/500000)⟩⟩,
   .regular ⟨.polynomial 54,[5, 44, 226],⟨areaIndex (0,1,3),true,(204573/500000)⟩⟩, .regular ⟨.polynomial 55,[6, 233, 37],⟨areaIndex (0,1,9),true,(9997/25000)⟩⟩,
   .regular ⟨.polynomial 56,[244, 11, 41],⟨areaIndex (0,3,5),true,(404733/1000000)⟩⟩, .regular ⟨.polynomial 38,[35, 45, 9],⟨areaIndex (0,4,9),true,(198513/500000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 237, 199],⟨areaIndex (0,5,7),true,(315449/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 47, 43],⟨areaIndex (0,5,9),true,(98213/250000)⟩⟩,
   .regular ⟨.polynomial 42,[232, 43, 23],⟨areaIndex (1,3,8),true,(163003/500000)⟩⟩, .regular ⟨.polynomial 57,[44, 43, 21],⟨areaIndex (1,8,9),true,(82017/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(82017/250000)⟩, ⟨areaIndex (1,3,8),true,(163003/500000)⟩, ⟨areaIndex (0,5,9),true,(98213/250000)⟩,
   ⟨areaIndex (0,5,7),true,(315449/1000000)⟩, ⟨areaIndex (0,4,9),true,(198513/500000)⟩, ⟨areaIndex (0,3,5),true,(404733/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(9997/25000)⟩, ⟨areaIndex (0,1,3),true,(204573/500000)⟩, ⟨areaIndex (2,5,9),true,(351389/500000)⟩,
   ⟨areaIndex (2,3,5),true,(36319/50000)⟩, ⟨areaIndex (1,4,9),true,(351389/500000)⟩, ⟨areaIndex (1,3,5),true,(36319/50000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 58,[214, 18, 22],⟨areaIndex (2,8,9),true,(346167/1000000)⟩⟩, .regular ⟨.polynomial 43,[36, 57, 238, 13, 185],⟨areaIndex (1,2,3),true,(113761/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 231, 3, 233, 189],⟨areaIndex (1,5,8),true,(114421/1000000)⟩⟩, .regular ⟨.polynomial 44,[1, 214, 15, 224, 151],⟨areaIndex (1,3,9),true,(108367/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 215, 225, 217, 152],⟨areaIndex (3,5,9),true,(105689/1000000)⟩⟩, .regular ⟨.polynomial 7,[225, 0, 13, 218, 154],⟨areaIndex (4,5,9),true,(10457/100000)⟩⟩,
   .regular ⟨.polynomial 59,[235, 5, 6, 224, 25],⟨areaIndex (1,2,8),true,(13419/100000)⟩⟩, .regular ⟨.polynomial 11,[19, 247, 218, 20, 3, 43, 191],⟨areaIndex (0,3,7),true,(32279/250000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 50, 16, 258, 229, 25, 157],⟨areaIndex (0,8,9),true,(49759/500000)⟩⟩, .regular ⟨.polynomial 13,[45, 5, 249, 21, 13, 243, 209],⟨areaIndex (4,7,9),true,(91749/500000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 6, 250, 21, 12, 244, 210],⟨areaIndex (5,7,9),true,(23529/125000)⟩⟩, .regular ⟨.polynomial 15,[34, 240, 214, 23, 36, 242, 32],⟨areaIndex (3,5,8),true,(185129/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(185129/1000000)⟩, ⟨areaIndex (5,7,9),true,(23529/125000)⟩, ⟨areaIndex (4,7,9),true,(91749/500000)⟩,
   ⟨areaIndex (0,8,9),true,(49759/500000)⟩, ⟨areaIndex (0,3,7),true,(32279/250000)⟩, ⟨areaIndex (1,2,8),true,(13419/100000)⟩,
   ⟨areaIndex (4,5,9),true,(10457/100000)⟩, ⟨areaIndex (3,5,9),true,(105689/1000000)⟩, ⟨areaIndex (1,3,9),true,(108367/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(114421/1000000)⟩, ⟨areaIndex (1,2,3),true,(113761/1000000)⟩, ⟨areaIndex (2,8,9),true,(346167/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 50,[215, 22, 34, 243, 1, 241, 33],⟨areaIndex (5,8,9),true,(166167/1000000)⟩⟩, .regular ⟨.polynomial 51,[247, 231, 38, 48, 14, 232, 161],⟨areaIndex (1,7,8),true,(13691/125000)⟩⟩,
   .regular ⟨.polynomial 16,[248, 22, 222, 44, 10, 231, 163],⟨areaIndex (1,7,9),true,(119303/1000000)⟩⟩, .regular ⟨.polynomial 60,[267, 33, 17, 253, 21, 232, 198],⟨areaIndex (0,2,7),true,(166621/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[268, 15, 18, 9, 22, 232, 199],⟨areaIndex (0,2,8),true,(5021/40000)⟩⟩, .regular ⟨.polynomial 18,[47, 225, 25, 251, 254, 40, 200],⟨areaIndex (2,3,7),true,(4173/40000)⟩⟩,
   .regular ⟨.polynomial 62,[25, 223, 23, 247, 270, 34, 204],⟨areaIndex (0,4,8),true,(48057/500000)⟩⟩, .regular ⟨.polynomial 20,[32, 11, 253],⟨areaIndex (0,1,3),true,(102583/250000)⟩⟩,
   .regular ⟨.polynomial 21,[270, 1, 36],⟨areaIndex (0,3,4),true,(398499/1000000)⟩⟩, .regular ⟨.polynomial 22,[271, 38, 9],⟨areaIndex (0,3,5),true,(203789/500000)⟩⟩,
   .regular ⟨.polynomial 63,[3, 263, 226],⟨areaIndex (0,4,7),true,(141057/500000)⟩⟩, .regular ⟨.polynomial 23,[16, 252, 241],⟨areaIndex (1,2,4),true,(32019/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(32019/100000)⟩, ⟨areaIndex (0,4,7),true,(141057/500000)⟩, ⟨areaIndex (0,3,5),true,(203789/500000)⟩,
   ⟨areaIndex (0,3,4),true,(398499/1000000)⟩, ⟨areaIndex (0,1,3),true,(102583/250000)⟩, ⟨areaIndex (0,4,8),true,(48057/500000)⟩,
   ⟨areaIndex (2,3,7),true,(4173/40000)⟩, ⟨areaIndex (0,2,8),true,(5021/40000)⟩, ⟨areaIndex (0,2,7),true,(166621/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(119303/1000000)⟩, ⟨areaIndex (1,7,8),true,(13691/125000)⟩, ⟨areaIndex (5,8,9),true,(166167/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 52,[258, 10, 49],⟨areaIndex (1,3,8),true,(164529/500000)⟩⟩, .regular ⟨.polynomial 53,[254, 11, 229],⟨areaIndex (1,4,7),true,(36941/125000)⟩⟩,
   .regular ⟨.polynomial 24,[23, 12, 229],⟨areaIndex (1,5,7),true,(316949/1000000)⟩⟩, .regular ⟨.polynomial 64,[9, 246, 53],⟨areaIndex (2,3,4),true,(108329/250000)⟩⟩,
   .support 28 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [4, 56] ⟨areaIndex (1,2,5),true,(141431/1000000)⟩, .support 29 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [32, 53] ⟨areaIndex (0,2,5),true,(146941/1000000)⟩,
   .regular ⟨.polynomial 31,[2],⟨areaIndex (2,4,5),false,(141671/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[228, 16, 271, 44, 10, 43, 242],⟨areaIndex (3,4,7),true,(9497/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[229, 17, 272, 45, 282, 7, 47],⟨areaIndex (3,7,8),true,(127447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[228, 51, 273, 17, 3, 213],⟨areaIndex (2,5,7),false,(545891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[229, 52, 274, 18, 12, 43, 29],⟨areaIndex (3,5,7),true,(127109/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[228, 23, 52, 285, 275, 243, 24],⟨areaIndex (7,8,9),true,(51567/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(51567/500000)⟩, ⟨areaIndex (3,5,7),true,(127109/500000)⟩, ⟨areaIndex (2,5,7),false,(545891/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(127447/1000000)⟩, ⟨areaIndex (3,4,7),true,(9497/40000)⟩, ⟨areaIndex (2,4,5),false,(141671/250000)⟩,
   ⟨areaIndex (0,2,5),true,(146941/1000000)⟩, ⟨areaIndex (1,2,5),true,(141431/1000000)⟩, ⟨areaIndex (2,3,4),true,(108329/250000)⟩,
   ⟨areaIndex (1,5,7),true,(316949/1000000)⟩, ⟨areaIndex (1,4,7),true,(36941/125000)⟩, ⟨areaIndex (1,3,8),true,(164529/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[223, 4, 10, 270, 223],⟨areaIndex (1,4,7),false,(563159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[224, 53, 266, 12, 48, 268],⟨areaIndex (1,5,8),true,(22957/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[225, 54, 267, 13, 222, 249],⟨areaIndex (4,8,9),false,(461847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[225, 4, 12, 273, 225],⟨areaIndex (1,5,7),false,(321443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[226, 5, 13, 274, 277, 261, 48],⟨areaIndex (2,7,9),true,(37569/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 245, 27, 270, 293, 289, 44],⟨areaIndex (0,5,8),true,(25947/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 245, 28, 4, 54, 255, 10],⟨areaIndex (3,4,8),true,(210411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[3, 246, 29, 5, 39, 38, 251],⟨areaIndex (3,8,9),true,(12173/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[4, 247, 30, 6, 54, 38, 34],⟨areaIndex (4,8,9),true,(205199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[194, 10, 262, 27, 298, 25, 297],⟨areaIndex (0,1,7),true,(190613/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 250],⟨areaIndex (1,3,4),true,(727297/1000000)⟩⟩, .regular ⟨.polynomial 33,[14, 250],⟨areaIndex (1,3,5),true,(727297/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(727297/1000000)⟩, ⟨areaIndex (1,3,4),true,(727297/1000000)⟩, ⟨areaIndex (0,1,7),true,(190613/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(205199/1000000)⟩, ⟨areaIndex (3,8,9),true,(12173/125000)⟩, ⟨areaIndex (3,4,8),true,(210411/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(25947/200000)⟩, ⟨areaIndex (2,7,9),true,(37569/250000)⟩, ⟨areaIndex (1,5,7),false,(321443/500000)⟩,
   ⟨areaIndex (4,8,9),false,(461847/1000000)⟩, ⟨areaIndex (1,5,8),true,(22957/200000)⟩, ⟨areaIndex (1,4,7),false,(563159/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 34,[252, 12],⟨areaIndex (1,4,9),true,(87873/125000)⟩⟩, .regular ⟨.polynomial 35,[16, 252],⟨areaIndex (2,3,5),true,(727297/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[253, 14],⟨areaIndex (2,5,9),true,(87873/125000)⟩⟩, .regular ⟨.polynomial 54,[5, 43, 285],⟨areaIndex (0,1,3),true,(412729/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 292, 37],⟨areaIndex (0,1,9),true,(100729/250000)⟩⟩, .regular ⟨.polynomial 56,[303, 11, 41],⟨areaIndex (0,3,5),true,(50983/125000)⟩⟩,
   .regular ⟨.polynomial 38,[35, 45, 9],⟨areaIndex (0,4,9),true,(400831/1000000)⟩⟩, .regular ⟨.polynomial 39,[13, 296, 258],⟨areaIndex (0,5,7),true,(63147/200000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 47, 43],⟨areaIndex (0,5,9),true,(19771/50000)⟩⟩, .regular ⟨.polynomial 42,[291, 43, 24],⟨areaIndex (1,3,8),true,(13199/40000)⟩⟩,
   .regular ⟨.polynomial 57,[44, 43, 22],⟨areaIndex (1,8,9),true,(66393/200000)⟩⟩, .regular ⟨.polynomial 65,[41, 278, 27],⟨areaIndex (2,3,4),true,(1739/4000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(1739/4000)⟩, ⟨areaIndex (1,8,9),true,(66393/200000)⟩, ⟨areaIndex (1,3,8),true,(13199/40000)⟩,
   ⟨areaIndex (0,5,9),true,(19771/50000)⟩, ⟨areaIndex (0,5,7),true,(63147/200000)⟩, ⟨areaIndex (0,4,9),true,(400831/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(50983/125000)⟩, ⟨areaIndex (0,1,9),true,(100729/250000)⟩, ⟨areaIndex (0,1,3),true,(412729/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(87873/125000)⟩, ⟨areaIndex (2,3,5),true,(727297/1000000)⟩, ⟨areaIndex (1,4,9),true,(87873/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 58,[274, 19, 24],⟨areaIndex (2,8,9),true,(34641/100000)⟩⟩, .regular ⟨.polynomial 43,[37, 57, 298, 14, 245],⟨areaIndex (1,2,3),true,(114523/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 291, 4, 293, 249],⟨areaIndex (1,5,8),true,(11499/100000)⟩⟩, .regular ⟨.polynomial 44,[1, 274, 16, 284, 211],⟨areaIndex (1,3,9),true,(13573/125000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 275, 285, 277, 212],⟨areaIndex (3,5,9),true,(6613/62500)⟩⟩, .regular ⟨.polynomial 7,[285, 0, 14, 278, 214],⟨areaIndex (4,5,9),true,(26157/250000)⟩⟩,
   .regular ⟨.polynomial 59,[295, 5, 7, 284, 27],⟨areaIndex (1,2,8),true,(136601/1000000)⟩⟩, .regular ⟨.polynomial 11,[20, 307, 278, 21, 3, 44, 251],⟨areaIndex (0,3,7),true,(32453/250000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 51, 17, 318, 289, 26, 217],⟨areaIndex (0,8,9),true,(50013/500000)⟩⟩, .regular ⟨.polynomial 13,[46, 5, 309, 22, 14, 303, 269],⟨areaIndex (4,7,9),true,(46131/250000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 6, 310, 22, 13, 304, 270],⟨areaIndex (5,7,9),true,(23601/125000)⟩⟩, .regular ⟨.polynomial 15,[36, 300, 274, 24, 38, 302, 34],⟨areaIndex (3,5,8),true,(186169/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(186169/1000000)⟩, ⟨areaIndex (5,7,9),true,(23601/125000)⟩, ⟨areaIndex (4,7,9),true,(46131/250000)⟩,
   ⟨areaIndex (0,8,9),true,(50013/500000)⟩, ⟨areaIndex (0,3,7),true,(32453/250000)⟩, ⟨areaIndex (1,2,8),true,(136601/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(26157/250000)⟩, ⟨areaIndex (3,5,9),true,(6613/62500)⟩, ⟨areaIndex (1,3,9),true,(13573/125000)⟩,
   ⟨areaIndex (1,5,8),true,(11499/100000)⟩, ⟨areaIndex (1,2,3),true,(114523/1000000)⟩, ⟨areaIndex (2,8,9),true,(34641/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 50,[275, 23, 36, 303, 1, 301, 35],⟨areaIndex (5,8,9),true,(83379/500000)⟩⟩, .regular ⟨.polynomial 51,[307, 291, 40, 49, 15, 292, 221],⟨areaIndex (1,7,8),true,(27789/250000)⟩⟩,
   .regular ⟨.polynomial 16,[308, 23, 282, 45, 10, 291, 223],⟨areaIndex (1,7,9),true,(7499/62500)⟩⟩, .regular ⟨.polynomial 60,[327, 34, 18, 313, 22, 292, 258],⟨areaIndex (0,2,7),true,(167741/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[328, 15, 19, 9, 23, 292, 259],⟨areaIndex (0,2,8),true,(31793/250000)⟩⟩, .regular ⟨.polynomial 18,[48, 285, 26, 311, 314, 42, 260],⟨areaIndex (2,3,7),true,(105039/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[26, 283, 24, 307, 330, 35, 264],⟨areaIndex (0,4,8),true,(96841/1000000)⟩⟩, .regular ⟨.polynomial 66,[19, 282, 292, 293, 299, 46, 228],⟨areaIndex (4,7,8),true,(23329/250000)⟩⟩,
   .regular ⟨.polynomial 20,[34, 12, 314],⟨areaIndex (0,1,3),true,(16537/40000)⟩⟩, .regular ⟨.polynomial 21,[331, 2, 38],⟨areaIndex (0,3,4),true,(100063/250000)⟩⟩,
   .regular ⟨.polynomial 22,[332, 40, 10],⟨areaIndex (0,3,5),true,(51113/125000)⟩⟩, .regular ⟨.polynomial 63,[4, 324, 3],⟨areaIndex (0,4,7),true,(283157/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(283157/1000000)⟩, ⟨areaIndex (0,3,5),true,(51113/125000)⟩, ⟨areaIndex (0,3,4),true,(100063/250000)⟩,
   ⟨areaIndex (0,1,3),true,(16537/40000)⟩, ⟨areaIndex (4,7,8),true,(23329/250000)⟩, ⟨areaIndex (0,4,8),true,(96841/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(105039/1000000)⟩, ⟨areaIndex (0,2,8),true,(31793/250000)⟩, ⟨areaIndex (0,2,7),true,(167741/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(7499/62500)⟩, ⟨areaIndex (1,7,8),true,(27789/250000)⟩, ⟨areaIndex (5,8,9),true,(83379/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 23,[17, 313, 302],⟨areaIndex (1,2,4),true,(322601/1000000)⟩⟩, .regular ⟨.polynomial 52,[319, 11, 52],⟨areaIndex (1,3,8),true,(331603/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[315, 12, 6],⟨areaIndex (1,4,7),true,(4648/15625)⟩⟩, .regular ⟨.polynomial 24,[24, 13, 290],⟨areaIndex (1,5,7),true,(159573/500000)⟩⟩,
   .regular ⟨.polynomial 64,[10, 307, 56],⟨areaIndex (2,3,4),true,(54433/125000)⟩⟩, .support 28 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [4, 58] ⟨areaIndex (1,2,5),true,(71949/500000)⟩,
   .support 29 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [34, 56] ⟨areaIndex (0,2,5),true,(147253/1000000)⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (2,4,5),false,(70567/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[289, 17, 332, 46, 344, 275],⟨areaIndex (1,5,7),false,(160503/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[290, 18, 333, 47, 11, 46, 304],⟨areaIndex (3,4,7),true,(238187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[291, 19, 334, 48, 344, 8, 50],⟨areaIndex (3,7,8),true,(31969/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[290, 54, 335, 19, 4, 275],⟨areaIndex (2,5,7),false,(68221/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(68221/125000)⟩, ⟨areaIndex (3,7,8),true,(31969/250000)⟩, ⟨areaIndex (3,4,7),true,(238187/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(160503/250000)⟩, ⟨areaIndex (2,4,5),false,(70567/125000)⟩, ⟨areaIndex (0,2,5),true,(147253/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(71949/500000)⟩, ⟨areaIndex (2,3,4),true,(54433/125000)⟩, ⟨areaIndex (1,5,7),true,(159573/500000)⟩,
   ⟨areaIndex (1,4,7),true,(4648/15625)⟩, ⟨areaIndex (1,3,8),true,(331603/1000000)⟩, ⟨areaIndex (1,2,4),true,(322601/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[291, 55, 336, 20, 13, 46, 31],⟨areaIndex (3,5,7),true,(127361/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[290, 25, 55, 347, 337, 305, 26],⟨areaIndex (7,8,9),true,(20639/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[285, 4, 11, 332, 285],⟨areaIndex (1,4,7),false,(562397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[286, 56, 328, 13, 51, 330],⟨areaIndex (1,5,8),true,(115183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[287, 57, 329, 14, 284, 311],⟨areaIndex (4,8,9),false,(229651/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[287, 4, 13, 335, 338, 322, 50],⟨areaIndex (2,7,9),true,(30059/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[3, 22, 28, 331, 354, 350, 46],⟨areaIndex (0,5,8),true,(16229/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[10, 306, 29, 3, 56, 316, 9],⟨areaIndex (3,4,8),true,(21093/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[11, 307, 30, 4, 40, 39, 312],⟨areaIndex (3,8,9),true,(48737/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[12, 308, 31, 5, 56, 39, 35],⟨areaIndex (4,8,9),true,(102819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[255, 9, 323, 28, 359, 25, 358],⟨areaIndex (0,1,7),true,(38313/200000)⟩⟩, .regular ⟨.polynomial 32,[12, 27],⟨areaIndex (1,3,4),true,(364021/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(364021/500000)⟩, ⟨areaIndex (0,1,7),true,(38313/200000)⟩, ⟨areaIndex (4,8,9),true,(102819/500000)⟩,
   ⟨areaIndex (3,8,9),true,(48737/500000)⟩, ⟨areaIndex (3,4,8),true,(21093/100000)⟩, ⟨areaIndex (0,5,8),true,(16229/125000)⟩,
   ⟨areaIndex (2,7,9),true,(30059/200000)⟩, ⟨areaIndex (4,8,9),false,(229651/500000)⟩, ⟨areaIndex (1,5,8),true,(115183/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(562397/1000000)⟩, ⟨areaIndex (7,8,9),true,(20639/200000)⟩, ⟨areaIndex (3,5,7),true,(127361/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 33,[13, 311],⟨areaIndex (1,3,5),true,(363863/500000)⟩⟩, .regular ⟨.polynomial 34,[29, 11],⟨areaIndex (1,4,9),true,(703361/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 313],⟨areaIndex (2,3,5),true,(363863/500000)⟩⟩, .regular ⟨.polynomial 36,[314, 13],⟨areaIndex (2,5,9),true,(140609/200000)⟩⟩,
   .regular ⟨.polynomial 54,[5, 44, 346],⟨areaIndex (0,1,3),true,(414377/1000000)⟩⟩, .regular ⟨.polynomial 55,[6, 353, 38],⟨areaIndex (0,1,9),true,(404549/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[364, 11, 42],⟨areaIndex (0,3,5),true,(409001/1000000)⟩⟩, .regular ⟨.polynomial 38,[36, 46, 9],⟨areaIndex (0,4,9),true,(80501/200000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 357, 319],⟨areaIndex (0,5,7),true,(39479/125000)⟩⟩, .regular ⟨.polynomial 40,[14, 48, 44],⟨areaIndex (0,5,9),true,(49577/125000)⟩⟩,
   .regular ⟨.polynomial 42,[352, 44, 23],⟨areaIndex (1,3,8),true,(5188/15625)⟩⟩, .regular ⟨.polynomial 57,[45, 44, 21],⟨areaIndex (1,8,9),true,(66867/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(66867/200000)⟩, ⟨areaIndex (1,3,8),true,(5188/15625)⟩, ⟨areaIndex (0,5,9),true,(49577/125000)⟩,
   ⟨areaIndex (0,5,7),true,(39479/125000)⟩, ⟨areaIndex (0,4,9),true,(80501/200000)⟩, ⟨areaIndex (0,3,5),true,(409001/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(404549/1000000)⟩, ⟨areaIndex (0,1,3),true,(414377/1000000)⟩, ⟨areaIndex (2,5,9),true,(140609/200000)⟩,
   ⟨areaIndex (2,3,5),true,(363863/500000)⟩, ⟨areaIndex (1,4,9),true,(703361/1000000)⟩, ⟨areaIndex (1,3,5),true,(363863/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 65,[42, 339, 26],⟨areaIndex (2,3,4),true,(218113/500000)⟩⟩, .regular ⟨.polynomial 58,[335, 19, 23],⟨areaIndex (2,8,9),true,(34649/100000)⟩⟩,
   .regular ⟨.polynomial 43,[37, 58, 359, 14, 306],⟨areaIndex (1,2,3),true,(28743/250000)⟩⟩, .regular ⟨.polynomial 4,[14, 352, 4, 354, 310],⟨areaIndex (1,5,8),true,(115279/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 335, 16, 345, 272],⟨areaIndex (1,3,9),true,(54369/500000)⟩⟩, .regular ⟨.polynomial 45,[14, 336, 346, 338, 273],⟨areaIndex (3,5,9),true,(105863/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[346, 0, 14, 339, 275],⟨areaIndex (4,5,9),true,(104651/1000000)⟩⟩, .regular ⟨.polynomial 59,[356, 5, 7, 345, 26],⟨areaIndex (1,2,8),true,(68927/500000)⟩⟩,
   .regular ⟨.polynomial 11,[20, 368, 339, 21, 3, 44, 312],⟨areaIndex (0,3,7),true,(26033/200000)⟩⟩, .regular ⟨.polynomial 49,[3, 52, 17, 379, 350, 26, 278],⟨areaIndex (0,8,9),true,(50121/500000)⟩⟩,
   .regular ⟨.polynomial 13,[46, 5, 370, 22, 14, 364, 330],⟨areaIndex (4,7,9),true,(185043/1000000)⟩⟩, .regular ⟨.polynomial 14,[14, 6, 371, 22, 13, 365, 331],⟨areaIndex (5,7,9),true,(37819/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(37819/200000)⟩, ⟨areaIndex (4,7,9),true,(185043/1000000)⟩, ⟨areaIndex (0,8,9),true,(50121/500000)⟩,
   ⟨areaIndex (0,3,7),true,(26033/200000)⟩, ⟨areaIndex (1,2,8),true,(68927/500000)⟩, ⟨areaIndex (4,5,9),true,(104651/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(105863/1000000)⟩, ⟨areaIndex (1,3,9),true,(54369/500000)⟩, ⟨areaIndex (1,5,8),true,(115279/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(28743/250000)⟩, ⟨areaIndex (2,8,9),true,(34649/100000)⟩, ⟨areaIndex (2,3,4),true,(218113/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 15,[35, 361, 335, 24, 37, 363, 33],⟨areaIndex (3,5,8),true,(186709/1000000)⟩⟩, .regular ⟨.polynomial 50,[336, 23, 35, 364, 1, 362, 34],⟨areaIndex (5,8,9),true,(83553/500000)⟩⟩,
   .regular ⟨.polynomial 51,[368, 352, 39, 49, 15, 353, 282],⟨areaIndex (1,7,8),true,(2801/25000)⟩⟩, .regular ⟨.polynomial 16,[369, 23, 343, 45, 10, 352, 284],⟨areaIndex (1,7,9),true,(12029/100000)⟩⟩,
   .regular ⟨.polynomial 60,[388, 34, 18, 374, 22, 353, 319],⟨areaIndex (0,2,7),true,(6733/40000)⟩⟩, .regular ⟨.polynomial 61,[389, 15, 19, 9, 23, 353, 320],⟨areaIndex (0,2,8),true,(25603/200000)⟩⟩,
   .regular ⟨.polynomial 18,[48, 346, 26, 372, 375, 41, 321],⟨areaIndex (2,3,7),true,(105329/1000000)⟩⟩, .regular ⟨.polynomial 62,[26, 344, 24, 368, 391, 35, 325],⟨areaIndex (0,4,8),true,(1518/15625)⟩⟩,
   .regular ⟨.polynomial 66,[19, 343, 353, 354, 360, 45, 289],⟨areaIndex (4,7,8),true,(117/1250)⟩⟩, .regular ⟨.polynomial 20,[34, 12, 375],⟨areaIndex (0,1,3),true,(41473/100000)⟩⟩,
   .regular ⟨.polynomial 21,[392, 2, 38],⟨areaIndex (0,3,4),true,(200541/500000)⟩⟩, .regular ⟨.polynomial 22,[393, 40, 10],⟨areaIndex (0,3,5),true,(409541/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(409541/1000000)⟩, ⟨areaIndex (0,3,4),true,(200541/500000)⟩, ⟨areaIndex (0,1,3),true,(41473/100000)⟩,
   ⟨areaIndex (4,7,8),true,(117/1250)⟩, ⟨areaIndex (0,4,8),true,(1518/15625)⟩, ⟨areaIndex (2,3,7),true,(105329/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(25603/200000)⟩, ⟨areaIndex (0,2,7),true,(6733/40000)⟩, ⟨areaIndex (1,7,9),true,(12029/100000)⟩,
   ⟨areaIndex (1,7,8),true,(2801/25000)⟩, ⟨areaIndex (5,8,9),true,(83553/500000)⟩, ⟨areaIndex (3,5,8),true,(186709/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 63,[4, 385, 3],⟨areaIndex (0,4,7),true,(35469/125000)⟩⟩, .regular ⟨.polynomial 23,[17, 374, 363],⟨areaIndex (1,2,4),true,(161927/500000)⟩⟩,
   .regular ⟨.polynomial 52,[380, 11, 51],⟨areaIndex (1,3,8),true,(83229/250000)⟩⟩, .regular ⟨.polynomial 53,[376, 12, 6],⟨areaIndex (1,4,7),true,(3733/12500)⟩⟩,
   .regular ⟨.polynomial 24,[24, 13, 351],⟨areaIndex (1,5,7),true,(320319/1000000)⟩⟩, .regular ⟨.polynomial 64,[10, 368, 55],⟨areaIndex (2,3,4),true,(109129/250000)⟩⟩,
   .support 28 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [4, 58] ⟨areaIndex (1,2,5),true,(145137/1000000)⟩, .support 29 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [34, 55] ⟨areaIndex (0,2,5),true,(18417/125000)⟩,
   .regular ⟨.polynomial 31,[2],⟨areaIndex (2,4,5),false,(140871/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[350, 17, 393, 46, 405, 336],⟨areaIndex (1,5,7),false,(320759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[351, 18, 394, 47, 11, 46, 365],⟨areaIndex (3,4,7),true,(119293/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[352, 19, 395, 48, 405, 8, 50],⟨areaIndex (3,7,8),true,(128093/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(128093/1000000)⟩, ⟨areaIndex (3,4,7),true,(119293/500000)⟩, ⟨areaIndex (1,5,7),false,(320759/500000)⟩,
   ⟨areaIndex (2,4,5),false,(140871/250000)⟩, ⟨areaIndex (0,2,5),true,(18417/125000)⟩, ⟨areaIndex (1,2,5),true,(145137/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(109129/250000)⟩, ⟨areaIndex (1,5,7),true,(320319/1000000)⟩, ⟨areaIndex (1,4,7),true,(3733/12500)⟩,
   ⟨areaIndex (1,3,8),true,(83229/250000)⟩, ⟨areaIndex (1,2,4),true,(161927/500000)⟩, ⟨areaIndex (0,4,7),true,(35469/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[351, 54, 396, 19, 4, 336],⟨areaIndex (2,5,7),false,(545721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[352, 55, 397, 20, 13, 46, 31],⟨areaIndex (3,5,7),true,(254961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[352, 54, 18, 408, 398, 366, 27],⟨areaIndex (7,8,9),true,(25807/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[346, 4, 11, 393, 346],⟨areaIndex (1,4,7),false,(280999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[347, 56, 389, 13, 51, 391],⟨areaIndex (1,5,8),true,(14423/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[348, 57, 390, 14, 345, 372],⟨areaIndex (4,8,9),false,(457989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[348, 4, 13, 396, 399, 383, 50],⟨areaIndex (2,7,9),true,(150301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[3, 22, 28, 392, 415, 411, 46],⟨areaIndex (0,5,8),true,(64937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[10, 367, 29, 3, 56, 377, 9],⟨areaIndex (3,4,8),true,(105623/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[11, 368, 30, 4, 40, 39, 373],⟨areaIndex (3,8,9),true,(12191/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[12, 369, 31, 5, 56, 39, 35],⟨areaIndex (4,8,9),true,(12869/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[316, 9, 384, 28, 420, 25, 419],⟨areaIndex (0,1,7),true,(95983/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(95983/500000)⟩, ⟨areaIndex (4,8,9),true,(12869/62500)⟩, ⟨areaIndex (3,8,9),true,(12191/125000)⟩,
   ⟨areaIndex (3,4,8),true,(105623/500000)⟩, ⟨areaIndex (0,5,8),true,(64937/500000)⟩, ⟨areaIndex (2,7,9),true,(150301/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(457989/1000000)⟩, ⟨areaIndex (1,5,8),true,(14423/125000)⟩, ⟨areaIndex (1,4,7),false,(280999/500000)⟩,
   ⟨areaIndex (7,8,9),true,(25807/250000)⟩, ⟨areaIndex (3,5,7),true,(254961/1000000)⟩, ⟨areaIndex (2,5,7),false,(545721/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 32,[12, 27],⟨areaIndex (1,3,4),true,(728543/1000000)⟩⟩, .regular ⟨.polynomial 33,[13, 372],⟨areaIndex (1,3,5),true,(727943/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[29, 11],⟨areaIndex (1,4,9),true,(351839/500000)⟩⟩, .regular ⟨.polynomial 35,[15, 374],⟨areaIndex (2,3,5),true,(727943/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[375, 13],⟨areaIndex (2,5,9),true,(351539/500000)⟩⟩, .regular ⟨.polynomial 54,[5, 44, 407],⟨areaIndex (0,1,3),true,(415131/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 414, 38],⟨areaIndex (0,1,9),true,(50657/125000)⟩⟩, .regular ⟨.polynomial 56,[425, 11, 42],⟨areaIndex (0,3,5),true,(409583/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[36, 46, 9],⟨areaIndex (0,4,9),true,(201649/500000)⟩⟩, .regular ⟨.polynomial 39,[13, 418, 380],⟨areaIndex (0,5,7),true,(157937/500000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 48, 44],⟨areaIndex (0,5,9),true,(198611/500000)⟩⟩, .regular ⟨.polynomial 42,[413, 44, 23],⟨areaIndex (1,3,8),true,(333133/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(333133/1000000)⟩, ⟨areaIndex (0,5,9),true,(198611/500000)⟩, ⟨areaIndex (0,5,7),true,(157937/500000)⟩,
   ⟨areaIndex (0,4,9),true,(201649/500000)⟩, ⟨areaIndex (0,3,5),true,(409583/1000000)⟩, ⟨areaIndex (0,1,9),true,(50657/125000)⟩,
   ⟨areaIndex (0,1,3),true,(415131/1000000)⟩, ⟨areaIndex (2,5,9),true,(351539/500000)⟩, ⟨areaIndex (2,3,5),true,(727943/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(351839/500000)⟩, ⟨areaIndex (1,3,5),true,(727943/1000000)⟩, ⟨areaIndex (1,3,4),true,(728543/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 57,[45, 44, 21],⟨areaIndex (1,8,9),true,(167779/500000)⟩⟩, .regular ⟨.polynomial 65,[42, 400, 26],⟨areaIndex (2,3,4),true,(87383/200000)⟩⟩,
   .regular ⟨.polynomial 58,[396, 19, 23],⟨areaIndex (2,8,9),true,(346529/1000000)⟩⟩, .regular ⟨.polynomial 43,[37, 58, 420, 14, 367],⟨areaIndex (1,2,3),true,(3601/31250)⟩⟩,
   .regular ⟨.polynomial 4,[14, 413, 4, 415, 371],⟨areaIndex (1,5,8),true,(115433/1000000)⟩⟩, .regular ⟨.polynomial 44,[1, 396, 16, 406, 333],⟨areaIndex (1,3,9),true,(27209/250000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 397, 407, 399, 334],⟨areaIndex (3,5,9),true,(105891/1000000)⟩⟩, .regular ⟨.polynomial 7,[407, 0, 14, 400, 336],⟨areaIndex (4,5,9),true,(104663/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[417, 5, 7, 406, 26],⟨areaIndex (1,2,8),true,(27701/200000)⟩⟩, .regular ⟨.polynomial 11,[20, 429, 400, 21, 3, 44, 373],⟨areaIndex (0,3,7),true,(65181/500000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 52, 17, 440, 411, 26, 339],⟨areaIndex (0,8,9),true,(100353/1000000)⟩⟩, .regular ⟨.polynomial 13,[46, 5, 431, 22, 14, 425, 391],⟨areaIndex (4,7,9),true,(185333/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(185333/1000000)⟩, ⟨areaIndex (0,8,9),true,(100353/1000000)⟩, ⟨areaIndex (0,3,7),true,(65181/500000)⟩,
   ⟨areaIndex (1,2,8),true,(27701/200000)⟩, ⟨areaIndex (4,5,9),true,(104663/1000000)⟩, ⟨areaIndex (3,5,9),true,(105891/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(27209/250000)⟩, ⟨areaIndex (1,5,8),true,(115433/1000000)⟩, ⟨areaIndex (1,2,3),true,(3601/31250)⟩,
   ⟨areaIndex (2,8,9),true,(346529/1000000)⟩, ⟨areaIndex (2,3,4),true,(87383/200000)⟩, ⟨areaIndex (1,8,9),true,(167779/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 14,[14, 6, 432, 22, 13, 426, 392],⟨areaIndex (5,7,9),true,(189247/1000000)⟩⟩, .regular ⟨.polynomial 15,[35, 422, 396, 24, 37, 424, 33],⟨areaIndex (3,5,8),true,(93503/500000)⟩⟩,
   .regular ⟨.polynomial 50,[397, 23, 35, 425, 1, 423, 34],⟨areaIndex (5,8,9),true,(41827/250000)⟩⟩, .regular ⟨.polynomial 51,[429, 413, 39, 49, 15, 414, 343],⟨areaIndex (1,7,8),true,(112501/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[430, 23, 404, 45, 10, 413, 345],⟨areaIndex (1,7,9),true,(120451/1000000)⟩⟩, .regular ⟨.polynomial 60,[449, 34, 18, 435, 22, 414, 380],⟨areaIndex (0,2,7),true,(168587/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[450, 15, 19, 9, 23, 414, 381],⟨areaIndex (0,2,8),true,(64219/500000)⟩⟩, .regular ⟨.polynomial 18,[48, 407, 26, 433, 436, 41, 382],⟨areaIndex (2,3,7),true,(52737/500000)⟩⟩,
   .regular ⟨.polynomial 62,[26, 405, 24, 429, 452, 35, 386],⟨areaIndex (0,4,8),true,(97307/1000000)⟩⟩, .regular ⟨.polynomial 66,[19, 404, 414, 415, 421, 45, 350],⟨areaIndex (4,7,8),true,(93737/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[34, 12, 436],⟨areaIndex (0,1,3),true,(12979/31250)⟩⟩, .regular ⟨.polynomial 21,[453, 2, 38],⟨areaIndex (0,3,4),true,(401553/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(401553/1000000)⟩, ⟨areaIndex (0,1,3),true,(12979/31250)⟩, ⟨areaIndex (4,7,8),true,(93737/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(97307/1000000)⟩, ⟨areaIndex (2,3,7),true,(52737/500000)⟩, ⟨areaIndex (0,2,8),true,(64219/500000)⟩,
   ⟨areaIndex (0,2,7),true,(168587/1000000)⟩, ⟨areaIndex (1,7,9),true,(120451/1000000)⟩, ⟨areaIndex (1,7,8),true,(112501/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(41827/250000)⟩, ⟨areaIndex (3,5,8),true,(93503/500000)⟩, ⟨areaIndex (5,7,9),true,(189247/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 22,[454, 40, 10],⟨areaIndex (0,3,5),true,(10247/25000)⟩⟩, .regular ⟨.polynomial 63,[4, 446, 3],⟨areaIndex (0,4,7),true,(71011/250000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 435, 424],⟨areaIndex (1,2,4),true,(64901/200000)⟩⟩, .regular ⟨.polynomial 52,[441, 11, 51],⟨areaIndex (1,3,8),true,(166797/500000)⟩⟩,
   .regular ⟨.polynomial 53,[437, 12, 6],⟨areaIndex (1,4,7),true,(149619/500000)⟩⟩, .regular ⟨.polynomial 24,[24, 13, 412],⟨areaIndex (1,5,7),true,(160467/500000)⟩⟩,
   .regular ⟨.polynomial 64,[10, 429, 55],⟨areaIndex (2,3,4),true,(21853/50000)⟩⟩, .support 28 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [4, 58] ⟨areaIndex (1,2,5),true,(72881/500000)⟩,
   .support 29 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [34, 55] ⟨areaIndex (0,2,5),true,(14737/100000)⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (2,4,5),false,(28147/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[411, 17, 454, 46, 466, 397],⟨areaIndex (1,5,7),false,(320629/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[412, 18, 455, 47, 11, 46, 426],⟨areaIndex (3,4,7),true,(119409/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(119409/500000)⟩, ⟨areaIndex (1,5,7),false,(320629/500000)⟩, ⟨areaIndex (2,4,5),false,(28147/50000)⟩,
   ⟨areaIndex (0,2,5),true,(14737/100000)⟩, ⟨areaIndex (1,2,5),true,(72881/500000)⟩, ⟨areaIndex (2,3,4),true,(21853/50000)⟩,
   ⟨areaIndex (1,5,7),true,(160467/500000)⟩, ⟨areaIndex (1,4,7),true,(149619/500000)⟩, ⟨areaIndex (1,3,8),true,(166797/500000)⟩,
   ⟨areaIndex (1,2,4),true,(64901/200000)⟩, ⟨areaIndex (0,4,7),true,(71011/250000)⟩, ⟨areaIndex (0,3,5),true,(10247/25000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[413, 19, 456, 48, 466, 8, 50],⟨areaIndex (3,7,8),true,(128207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[412, 54, 457, 19, 4, 397],⟨areaIndex (2,5,7),false,(109141/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[413, 55, 458, 20, 13, 46, 31],⟨areaIndex (3,5,7),true,(51017/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[413, 54, 18, 469, 459, 427, 27],⟨areaIndex (7,8,9),true,(5163/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[407, 4, 11, 454, 407],⟨areaIndex (1,4,7),false,(280883/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[408, 56, 450, 13, 51, 452],⟨areaIndex (1,5,8),true,(3609/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[409, 57, 451, 14, 406, 433],⟨areaIndex (4,8,9),false,(457311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[409, 4, 13, 457, 460, 444, 50],⟨areaIndex (2,7,9),true,(4697/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[3, 22, 28, 453, 476, 472, 46],⟨areaIndex (0,5,8),true,(16237/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[10, 428, 29, 3, 56, 438, 9],⟨areaIndex (3,4,8),true,(26429/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[11, 429, 30, 4, 40, 39, 434],⟨areaIndex (3,8,9),true,(48779/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[12, 430, 31, 5, 56, 39, 35],⟨areaIndex (4,8,9),true,(12879/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(12879/62500)⟩, ⟨areaIndex (3,8,9),true,(48779/500000)⟩, ⟨areaIndex (3,4,8),true,(26429/125000)⟩,
   ⟨areaIndex (0,5,8),true,(16237/125000)⟩, ⟨areaIndex (2,7,9),true,(4697/31250)⟩, ⟨areaIndex (4,8,9),false,(457311/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(3609/31250)⟩, ⟨areaIndex (1,4,7),false,(280883/500000)⟩, ⟨areaIndex (7,8,9),true,(5163/50000)⟩,
   ⟨areaIndex (3,5,7),true,(51017/200000)⟩, ⟨areaIndex (2,5,7),false,(109141/200000)⟩, ⟨areaIndex (3,7,8),true,(128207/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[377, 9, 445, 28, 481, 25, 480],⟨areaIndex (0,1,7),true,(3843/20000)⟩⟩, .regular ⟨.polynomial 32,[12, 27],⟨areaIndex (1,3,4),true,(364397/500000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 433],⟨areaIndex (1,3,5),true,(728057/1000000)⟩⟩, .regular ⟨.polynomial 34,[29, 11],⟨areaIndex (1,4,9),true,(703847/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 435],⟨areaIndex (2,3,5),true,(728057/1000000)⟩⟩, .regular ⟨.polynomial 36,[436, 13],⟨areaIndex (2,5,9),true,(70311/100000)⟩⟩,
   .regular ⟨.polynomial 54,[5, 44, 468],⟨areaIndex (0,1,3),true,(51939/125000)⟩⟩, .regular ⟨.polynomial 55,[6, 475, 38],⟨areaIndex (0,1,9),true,(405601/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[486, 11, 42],⟨areaIndex (0,3,5),true,(204951/500000)⟩⟩, .regular ⟨.polynomial 38,[36, 46, 9],⟨areaIndex (0,4,9),true,(100931/250000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 479, 441],⟨areaIndex (0,5,7),true,(39487/125000)⟩⟩, .regular ⟨.polynomial 40,[14, 48, 44],⟨areaIndex (0,5,9),true,(397557/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(397557/1000000)⟩, ⟨areaIndex (0,5,7),true,(39487/125000)⟩, ⟨areaIndex (0,4,9),true,(100931/250000)⟩,
   ⟨areaIndex (0,3,5),true,(204951/500000)⟩, ⟨areaIndex (0,1,9),true,(405601/1000000)⟩, ⟨areaIndex (0,1,3),true,(51939/125000)⟩,
   ⟨areaIndex (2,5,9),true,(70311/100000)⟩, ⟨areaIndex (2,3,5),true,(728057/1000000)⟩, ⟨areaIndex (1,4,9),true,(703847/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(728057/1000000)⟩, ⟨areaIndex (1,3,4),true,(364397/500000)⟩, ⟨areaIndex (0,1,7),true,(3843/20000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 42,[474, 44, 23],⟨areaIndex (1,3,8),true,(83427/250000)⟩⟩, .regular ⟨.polynomial 57,[45, 44, 21],⟨areaIndex (1,8,9),true,(84053/250000)⟩⟩,
   .regular ⟨.polynomial 65,[42, 461, 26],⟨areaIndex (2,3,4),true,(109323/250000)⟩⟩, .regular ⟨.polynomial 58,[457, 19, 23],⟨areaIndex (2,8,9),true,(86641/250000)⟩⟩,
   .regular ⟨.polynomial 43,[37, 58, 481, 14, 428],⟨areaIndex (1,2,3),true,(115373/1000000)⟩⟩, .regular ⟨.polynomial 4,[14, 474, 4, 476, 432],⟨areaIndex (1,5,8),true,(115513/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 457, 16, 467, 394],⟨areaIndex (1,3,9),true,(108887/1000000)⟩⟩, .regular ⟨.polynomial 45,[14, 458, 468, 460, 395],⟨areaIndex (3,5,9),true,(52953/500000)⟩⟩,
   .regular ⟨.polynomial 7,[468, 0, 14, 461, 397],⟨areaIndex (4,5,9),true,(104671/1000000)⟩⟩, .regular ⟨.polynomial 59,[478, 5, 7, 467, 26],⟨areaIndex (1,2,8),true,(138851/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[20, 490, 461, 21, 3, 44, 434],⟨areaIndex (0,3,7),true,(130459/1000000)⟩⟩, .regular ⟨.polynomial 49,[3, 52, 17, 501, 472, 26, 400],⟨areaIndex (0,8,9),true,(10041/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(10041/100000)⟩, ⟨areaIndex (0,3,7),true,(130459/1000000)⟩, ⟨areaIndex (1,2,8),true,(138851/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(104671/1000000)⟩, ⟨areaIndex (3,5,9),true,(52953/500000)⟩, ⟨areaIndex (1,3,9),true,(108887/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(115513/1000000)⟩, ⟨areaIndex (1,2,3),true,(115373/1000000)⟩, ⟨areaIndex (2,8,9),true,(86641/250000)⟩,
   ⟨areaIndex (2,3,4),true,(109323/250000)⟩, ⟨areaIndex (1,8,9),true,(84053/250000)⟩, ⟨areaIndex (1,3,8),true,(83427/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 13,[46, 5, 492, 22, 14, 486, 452],⟨areaIndex (4,7,9),true,(92741/500000)⟩⟩, .regular ⟨.polynomial 14,[14, 6, 493, 22, 13, 487, 453],⟨areaIndex (5,7,9),true,(189329/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[35, 483, 457, 24, 37, 485, 33],⟨areaIndex (3,5,8),true,(93583/500000)⟩⟩, .regular ⟨.polynomial 50,[458, 23, 35, 486, 1, 484, 34],⟨areaIndex (5,8,9),true,(6697/40000)⟩⟩,
   .regular ⟨.polynomial 51,[490, 474, 39, 49, 15, 475, 404],⟨areaIndex (1,7,8),true,(56371/500000)⟩⟩, .regular ⟨.polynomial 16,[491, 23, 465, 45, 10, 474, 406],⟨areaIndex (1,7,9),true,(60267/500000)⟩⟩,
   .regular ⟨.polynomial 60,[510, 34, 18, 496, 22, 475, 441],⟨areaIndex (0,2,7),true,(84359/500000)⟩⟩, .regular ⟨.polynomial 61,[511, 15, 19, 9, 23, 475, 442],⟨areaIndex (0,2,8),true,(16083/125000)⟩⟩,
   .regular ⟨.polynomial 18,[48, 468, 26, 494, 497, 41, 443],⟨areaIndex (2,3,7),true,(26387/250000)⟩⟩, .regular ⟨.polynomial 62,[26, 466, 24, 490, 513, 35, 447],⟨areaIndex (0,4,8),true,(9739/100000)⟩⟩,
   .regular ⟨.polynomial 66,[19, 465, 475, 476, 482, 45, 411],⟨areaIndex (4,7,8),true,(93811/1000000)⟩⟩, .regular ⟨.polynomial 20,[34, 12, 497],⟨areaIndex (0,1,3),true,(415609/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(415609/1000000)⟩, ⟨areaIndex (4,7,8),true,(93811/1000000)⟩, ⟨areaIndex (0,4,8),true,(9739/100000)⟩,
   ⟨areaIndex (2,3,7),true,(26387/250000)⟩, ⟨areaIndex (0,2,8),true,(16083/125000)⟩, ⟨areaIndex (0,2,7),true,(84359/500000)⟩,
   ⟨areaIndex (1,7,9),true,(60267/500000)⟩, ⟨areaIndex (1,7,8),true,(56371/500000)⟩, ⟨areaIndex (5,8,9),true,(6697/40000)⟩,
   ⟨areaIndex (3,5,8),true,(93583/500000)⟩, ⟨areaIndex (5,7,9),true,(189329/1000000)⟩, ⟨areaIndex (4,7,9),true,(92741/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 21,[514, 2, 38],⟨areaIndex (0,3,4),true,(200911/500000)⟩⟩, .regular ⟨.polynomial 22,[515, 40, 10],⟨areaIndex (0,3,5),true,(205031/500000)⟩⟩,
   .regular ⟨.polynomial 63,[4, 507, 3],⟨areaIndex (0,4,7),true,(284201/1000000)⟩⟩, .regular ⟨.polynomial 23,[17, 496, 485],⟨areaIndex (1,2,4),true,(324851/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[502, 11, 51],⟨areaIndex (1,3,8),true,(333949/1000000)⟩⟩, .regular ⟨.polynomial 53,[498, 12, 6],⟨areaIndex (1,4,7),true,(299553/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[24, 13, 473],⟨areaIndex (1,5,7),true,(64251/200000)⟩⟩, .regular ⟨.polynomial 64,[10, 490, 55],⟨areaIndex (2,3,4),true,(218683/500000)⟩⟩,
   .support 28 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [4, 58] ⟨areaIndex (1,2,5),true,(14609/100000)⟩, .support 29 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [34, 55] ⟨areaIndex (0,2,5),true,(29477/200000)⟩,
   .regular ⟨.polynomial 31,[2],⟨areaIndex (2,4,5),false,(281317/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[472, 17, 515, 46, 527, 458],⟨areaIndex (1,5,7),false,(160281/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(160281/250000)⟩, ⟨areaIndex (2,4,5),false,(281317/500000)⟩, ⟨areaIndex (0,2,5),true,(29477/200000)⟩,
   ⟨areaIndex (1,2,5),true,(14609/100000)⟩, ⟨areaIndex (2,3,4),true,(218683/500000)⟩, ⟨areaIndex (1,5,7),true,(64251/200000)⟩,
   ⟨areaIndex (1,4,7),true,(299553/1000000)⟩, ⟨areaIndex (1,3,8),true,(333949/1000000)⟩, ⟨areaIndex (1,2,4),true,(324851/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(284201/1000000)⟩, ⟨areaIndex (0,3,5),true,(205031/500000)⟩, ⟨areaIndex (0,3,4),true,(200911/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[473, 18, 516, 47, 11, 46, 487],⟨areaIndex (3,4,7),true,(238941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[474, 19, 517, 48, 527, 8, 50],⟨areaIndex (3,7,8),true,(128267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[473, 54, 518, 19, 4, 458],⟨areaIndex (2,5,7),false,(545697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[474, 55, 519, 20, 13, 46, 31],⟨areaIndex (3,5,7),true,(5103/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[474, 54, 18, 530, 520, 488, 27],⟨areaIndex (7,8,9),true,(103277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[468, 4, 11, 515, 468],⟨areaIndex (1,4,7),false,(561643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[469, 56, 511, 13, 51, 513],⟨areaIndex (1,5,8),true,(57771/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[470, 57, 512, 14, 467, 494],⟨areaIndex (4,8,9),false,(114239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[470, 4, 13, 518, 521, 505, 50],⟨areaIndex (2,7,9),true,(150307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[3, 22, 28, 514, 537, 533, 46],⟨areaIndex (0,5,8),true,(32477/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[10, 489, 29, 3, 56, 499, 9],⟨areaIndex (3,4,8),true,(26441/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[11, 490, 30, 4, 40, 39, 495],⟨areaIndex (3,8,9),true,(48787/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(48787/500000)⟩, ⟨areaIndex (3,4,8),true,(26441/125000)⟩, ⟨areaIndex (0,5,8),true,(32477/250000)⟩,
   ⟨areaIndex (2,7,9),true,(150307/1000000)⟩, ⟨areaIndex (4,8,9),false,(114239/250000)⟩, ⟨areaIndex (1,5,8),true,(57771/500000)⟩,
   ⟨areaIndex (1,4,7),false,(561643/1000000)⟩, ⟨areaIndex (7,8,9),true,(103277/1000000)⟩, ⟨areaIndex (3,5,7),true,(5103/20000)⟩,
   ⟨areaIndex (2,5,7),false,(545697/1000000)⟩, ⟨areaIndex (3,7,8),true,(128267/1000000)⟩, ⟨areaIndex (3,4,7),true,(238941/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[12, 491, 31, 5, 56, 39, 35],⟨areaIndex (4,8,9),true,(206149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[438, 9, 506, 28, 542, 25, 541],⟨areaIndex (0,1,7),true,(48059/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[470, 36, 5, 507, 470],⟨areaIndex (5,7,9),false,(115033/250000)⟩⟩, .regular ⟨.polynomial 32,[13, 28],⟨areaIndex (1,3,4),true,(22779/31250)⟩⟩,
   .regular ⟨.polynomial 33,[14, 495],⟨areaIndex (1,3,5),true,(728117/1000000)⟩⟩, .regular ⟨.polynomial 34,[30, 12],⟨areaIndex (1,4,9),true,(351969/500000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 497],⟨areaIndex (2,3,5),true,(728117/1000000)⟩⟩, .regular ⟨.polynomial 36,[498, 14],⟨areaIndex (2,5,9),true,(703127/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 45, 530],⟨areaIndex (0,1,3),true,(83139/200000)⟩⟩, .regular ⟨.polynomial 55,[7, 537, 39],⟨areaIndex (0,1,9),true,(40577/100000)⟩⟩,
   .regular ⟨.polynomial 56,[548, 12, 43],⟨areaIndex (0,3,5),true,(205037/500000)⟩⟩, .regular ⟨.polynomial 38,[37, 47, 10],⟨areaIndex (0,4,9),true,(403949/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(403949/1000000)⟩, ⟨areaIndex (0,3,5),true,(205037/500000)⟩, ⟨areaIndex (0,1,9),true,(40577/100000)⟩,
   ⟨areaIndex (0,1,3),true,(83139/200000)⟩, ⟨areaIndex (2,5,9),true,(703127/1000000)⟩, ⟨areaIndex (2,3,5),true,(728117/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(351969/500000)⟩, ⟨areaIndex (1,3,5),true,(728117/1000000)⟩, ⟨areaIndex (1,3,4),true,(22779/31250)⟩,
   ⟨areaIndex (5,7,9),false,(115033/250000)⟩, ⟨areaIndex (0,1,7),true,(48059/250000)⟩, ⟨areaIndex (4,8,9),true,(206149/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 39,[14, 541, 503],⟨areaIndex (0,5,7),true,(78977/250000)⟩⟩, .regular ⟨.polynomial 40,[15, 49, 45],⟨areaIndex (0,5,9),true,(397743/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[536, 45, 24],⟨areaIndex (1,3,8),true,(334009/1000000)⟩⟩, .regular ⟨.polynomial 57,[46, 45, 22],⟨areaIndex (1,8,9),true,(336553/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[43, 523, 27],⟨areaIndex (2,3,4),true,(437489/1000000)⟩⟩, .regular ⟨.polynomial 58,[519, 20, 24],⟨areaIndex (2,8,9),true,(43323/125000)⟩⟩,
   .regular ⟨.polynomial 43,[38, 59, 543, 14, 490],⟨areaIndex (1,2,3),true,(115447/1000000)⟩⟩, .regular ⟨.polynomial 4,[14, 536, 4, 538, 494],⟨areaIndex (1,5,8),true,(23111/200000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 519, 16, 529, 456],⟨areaIndex (1,3,9),true,(108913/1000000)⟩⟩, .regular ⟨.polynomial 45,[14, 520, 530, 522, 457],⟨areaIndex (3,5,9),true,(105913/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[530, 0, 14, 523, 459],⟨areaIndex (4,5,9),true,(4187/40000)⟩⟩, .regular ⟨.polynomial 67,[528, 30, 26, 514, 20],⟨areaIndex (2,7,8),true,(93001/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(93001/1000000)⟩, ⟨areaIndex (4,5,9),true,(4187/40000)⟩, ⟨areaIndex (3,5,9),true,(105913/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(108913/1000000)⟩, ⟨areaIndex (1,5,8),true,(23111/200000)⟩, ⟨areaIndex (1,2,3),true,(115447/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(43323/125000)⟩, ⟨areaIndex (2,3,4),true,(437489/1000000)⟩, ⟨areaIndex (1,8,9),true,(336553/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(334009/1000000)⟩, ⟨areaIndex (0,5,9),true,(397743/1000000)⟩, ⟨areaIndex (0,5,7),true,(78977/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 59,[541, 6, 8, 530, 28],⟨areaIndex (1,2,8),true,(17379/125000)⟩⟩, .regular ⟨.polynomial 11,[21, 553, 524, 23, 4, 46, 497],⟨areaIndex (0,3,7),true,(130509/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[4, 54, 18, 564, 535, 28, 463],⟨areaIndex (0,8,9),true,(2511/25000)⟩⟩, .regular ⟨.polynomial 13,[48, 6, 555, 23, 15, 549, 515],⟨areaIndex (4,7,9),true,(185561/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 7, 556, 23, 14, 550, 516],⟨areaIndex (5,7,9),true,(189373/1000000)⟩⟩, .regular ⟨.polynomial 15,[37, 546, 520, 25, 39, 548, 35],⟨areaIndex (3,5,8),true,(46813/250000)⟩⟩,
   .regular ⟨.polynomial 50,[521, 24, 37, 549, 1, 547, 36],⟨areaIndex (5,8,9),true,(167487/1000000)⟩⟩, .regular ⟨.polynomial 51,[553, 537, 41, 51, 16, 538, 467],⟨areaIndex (1,7,8),true,(11287/100000)⟩⟩,
   .regular ⟨.polynomial 16,[554, 24, 528, 47, 11, 537, 469],⟨areaIndex (1,7,9),true,(120577/1000000)⟩⟩, .regular ⟨.polynomial 60,[573, 36, 19, 559, 23, 538, 504],⟨areaIndex (0,2,7),true,(33757/200000)⟩⟩,
   .regular ⟨.polynomial 61,[574, 16, 20, 9, 24, 538, 505],⟨areaIndex (0,2,8),true,(64391/500000)⟩⟩, .regular ⟨.polynomial 18,[50, 531, 27, 557, 560, 43, 506],⟨areaIndex (2,3,7),true,(105587/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(105587/1000000)⟩, ⟨areaIndex (0,2,8),true,(64391/500000)⟩, ⟨areaIndex (0,2,7),true,(33757/200000)⟩,
   ⟨areaIndex (1,7,9),true,(120577/1000000)⟩, ⟨areaIndex (1,7,8),true,(11287/100000)⟩, ⟨areaIndex (5,8,9),true,(167487/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(46813/250000)⟩, ⟨areaIndex (5,7,9),true,(189373/1000000)⟩, ⟨areaIndex (4,7,9),true,(185561/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(2511/25000)⟩, ⟨areaIndex (0,3,7),true,(130509/1000000)⟩, ⟨areaIndex (1,2,8),true,(17379/125000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 62,[27, 529, 25, 553, 576, 37, 510],⟨areaIndex (0,4,8),true,(12179/125000)⟩⟩, .regular ⟨.polynomial 66,[20, 528, 538, 13, 545, 47, 474],⟨areaIndex (4,7,8),true,(1877/20000)⟩⟩,
   .regular ⟨.polynomial 20,[36, 12, 560],⟨areaIndex (0,1,3),true,(83149/200000)⟩⟩, .regular ⟨.polynomial 21,[577, 2, 40],⟨areaIndex (0,3,4),true,(10049/25000)⟩⟩,
   .regular ⟨.polynomial 22,[578, 42, 10],⟨areaIndex (0,3,5),true,(5127/12500)⟩⟩, .regular ⟨.polynomial 63,[4, 570, 3],⟨areaIndex (0,4,7),true,(142141/500000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 559, 548],⟨areaIndex (1,2,4),true,(40629/125000)⟩⟩, .regular ⟨.polynomial 52,[565, 11, 53],⟨areaIndex (1,3,8),true,(334137/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[561, 12, 6],⟨areaIndex (1,4,7),true,(7493/25000)⟩⟩, .regular ⟨.polynomial 24,[25, 13, 536],⟨areaIndex (1,5,7),true,(12857/40000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 13, 53],⟨areaIndex (1,8,9),true,(84181/250000)⟩⟩, .regular ⟨.polynomial 64,[11, 554, 58],⟨areaIndex (2,3,4),true,(54691/125000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(54691/125000)⟩, ⟨areaIndex (1,8,9),true,(84181/250000)⟩, ⟨areaIndex (1,5,7),true,(12857/40000)⟩,
   ⟨areaIndex (1,4,7),true,(7493/25000)⟩, ⟨areaIndex (1,3,8),true,(334137/1000000)⟩, ⟨areaIndex (1,2,4),true,(40629/125000)⟩,
   ⟨areaIndex (0,4,7),true,(142141/500000)⟩, ⟨areaIndex (0,3,5),true,(5127/12500)⟩, ⟨areaIndex (0,3,4),true,(10049/25000)⟩,
   ⟨areaIndex (0,1,3),true,(83149/200000)⟩, ⟨areaIndex (4,7,8),true,(1877/20000)⟩, ⟨areaIndex (0,4,8),true,(12179/125000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 68,[552, 24, 539],⟨areaIndex (2,5,7),true,(279001/1000000)⟩⟩, .support 28 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [6, 62] ⟨areaIndex (1,2,5),true,(146269/1000000)⟩,
   .support 29 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [37, 59] ⟨areaIndex (0,2,5),true,(147393/1000000)⟩, .regular ⟨.polynomial 30,[44],⟨areaIndex (3,4,5),false,(271883/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (2,4,5),false,(70309/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[538, 20, 581, 51, 593, 524],⟨areaIndex (1,5,7),false,(128211/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[539, 21, 582, 52, 14, 50, 553],⟨areaIndex (3,4,7),true,(47801/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[540, 22, 583, 53, 593, 11, 55],⟨areaIndex (3,7,8),true,(128299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[539, 59, 584, 22, 5, 524],⟨areaIndex (2,5,7),false,(545691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[540, 60, 585, 23, 16, 50, 35],⟨areaIndex (3,5,7),true,(51037/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[540, 59, 21, 596, 586, 554, 30],⟨areaIndex (7,8,9),true,(20657/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[534, 4, 14, 581, 534],⟨areaIndex (1,4,7),false,(561579/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(561579/1000000)⟩, ⟨areaIndex (7,8,9),true,(20657/200000)⟩, ⟨areaIndex (3,5,7),true,(51037/200000)⟩,
   ⟨areaIndex (2,5,7),false,(545691/1000000)⟩, ⟨areaIndex (3,7,8),true,(128299/1000000)⟩, ⟨areaIndex (3,4,7),true,(47801/200000)⟩,
   ⟨areaIndex (1,5,7),false,(128211/200000)⟩, ⟨areaIndex (2,4,5),false,(70309/125000)⟩, ⟨areaIndex (3,4,5),false,(271883/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(147393/1000000)⟩, ⟨areaIndex (1,2,5),true,(146269/1000000)⟩, ⟨areaIndex (2,5,7),true,(279001/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[535, 61, 577, 16, 55, 579],⟨areaIndex (1,5,8),true,(115571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[536, 62, 578, 17, 533, 560],⟨areaIndex (4,8,9),false,(7137/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[536, 4, 16, 584, 587, 571, 54],⟨areaIndex (2,7,9),true,(37577/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[3, 25, 31, 580, 603, 599, 50],⟨areaIndex (0,5,8),true,(64957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[536, 63, 17, 581, 539, 43],⟨areaIndex (1,3,8),false,(5831/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[11, 556, 33, 4, 61, 566, 10],⟨areaIndex (3,4,8),true,(105789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[12, 557, 34, 5, 45, 44, 562],⟨areaIndex (3,8,9),true,(48791/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[13, 558, 35, 6, 61, 44, 39],⟨areaIndex (4,8,9),true,(103097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[505, 10, 19, 32, 609, 29, 608],⟨areaIndex (0,1,7),true,(192279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[506, 11, 20, 33, 505, 17],⟨areaIndex (3,4,7),false,(446931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[538, 41, 7, 21, 538],⟨areaIndex (5,7,9),false,(46013/100000)⟩⟩, .regular ⟨.polynomial 32,[15, 33],⟨areaIndex (1,3,4),true,(728999/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(728999/1000000)⟩, ⟨areaIndex (5,7,9),false,(46013/100000)⟩, ⟨areaIndex (3,4,7),false,(446931/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(192279/1000000)⟩, ⟨areaIndex (4,8,9),true,(103097/500000)⟩, ⟨areaIndex (3,8,9),true,(48791/500000)⟩,
   ⟨areaIndex (3,4,8),true,(105789/500000)⟩, ⟨areaIndex (1,3,8),false,(5831/10000)⟩, ⟨areaIndex (0,5,8),true,(64957/500000)⟩,
   ⟨areaIndex (2,7,9),true,(37577/250000)⟩, ⟨areaIndex (4,8,9),false,(7137/15625)⟩, ⟨areaIndex (1,5,8),true,(115571/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 33,[16, 563],⟨areaIndex (1,3,5),true,(728149/1000000)⟩⟩, .regular ⟨.polynomial 34,[35, 14],⟨areaIndex (1,4,9),true,(140797/200000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 565],⟨areaIndex (2,3,5),true,(728149/1000000)⟩⟩, .regular ⟨.polynomial 36,[566, 16],⟨areaIndex (2,5,9),true,(140627/200000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 50, 598],⟨areaIndex (0,1,3),true,(103947/250000)⟩⟩, .regular ⟨.polynomial 55,[8, 605, 44],⟨areaIndex (0,1,9),true,(12683/31250)⟩⟩,
   .regular ⟨.polynomial 37,[616, 41, 12],⟨areaIndex (0,3,4),true,(40201/100000)⟩⟩, .regular ⟨.polynomial 56,[617, 15, 49],⟨areaIndex (0,3,5),true,(205083/500000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 609, 571],⟨areaIndex (0,5,7),true,(157957/500000)⟩⟩, .regular ⟨.polynomial 40,[17, 54, 50],⟨areaIndex (0,5,9),true,(397841/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[604, 50, 26],⟨areaIndex (1,3,8),true,(334169/1000000)⟩⟩, .regular ⟨.polynomial 57,[51, 50, 24],⟨areaIndex (1,8,9),true,(84183/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(84183/250000)⟩, ⟨areaIndex (1,3,8),true,(334169/1000000)⟩, ⟨areaIndex (0,5,9),true,(397841/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(157957/500000)⟩, ⟨areaIndex (0,3,5),true,(205083/500000)⟩, ⟨areaIndex (0,3,4),true,(40201/100000)⟩,
   ⟨areaIndex (0,1,9),true,(12683/31250)⟩, ⟨areaIndex (0,1,3),true,(103947/250000)⟩, ⟨areaIndex (2,5,9),true,(140627/200000)⟩,
   ⟨areaIndex (2,3,5),true,(728149/1000000)⟩, ⟨areaIndex (1,4,9),true,(140797/200000)⟩, ⟨areaIndex (1,3,5),true,(728149/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 65,[48, 591, 29],⟨areaIndex (2,3,4),true,(54699/125000)⟩⟩, .regular ⟨.polynomial 58,[61, 22, 26],⟨areaIndex (2,8,9),true,(173297/500000)⟩⟩,
   .regular ⟨.polynomial 69,[9, 605, 626, 14, 560],⟨areaIndex (0,1,4),true,(113163/1000000)⟩⟩, .regular ⟨.polynomial 43,[44, 66, 612, 15, 559],⟨areaIndex (1,2,3),true,(57743/500000)⟩⟩,
   .regular ⟨.polynomial 4,[15, 605, 5, 607, 563],⟨areaIndex (1,5,8),true,(57789/500000)⟩⟩, .regular ⟨.polynomial 70,[10, 585, 63, 588, 19],⟨areaIndex (0,3,9),true,(110809/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 589, 18, 599, 526],⟨areaIndex (1,3,9),true,(1702/15625)⟩⟩, .regular ⟨.polynomial 45,[16, 590, 600, 592, 527],⟨areaIndex (3,5,9),true,(105917/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[43, 33, 29, 583, 21],⟨areaIndex (2,7,8),true,(46503/500000)⟩⟩, .regular ⟨.polynomial 59,[610, 7, 9, 599, 31],⟨areaIndex (1,2,8),true,(17391/125000)⟩⟩,
   .regular ⟨.polynomial 11,[22, 622, 593, 25, 3, 52, 566],⟨areaIndex (0,3,7),true,(16317/125000)⟩⟩, .regular ⟨.polynomial 49,[3, 60, 19, 633, 604, 31, 532],⟨areaIndex (0,8,9),true,(12557/125000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(12557/125000)⟩, ⟨areaIndex (0,3,7),true,(16317/125000)⟩, ⟨areaIndex (1,2,8),true,(17391/125000)⟩,
   ⟨areaIndex (2,7,8),true,(46503/500000)⟩, ⟨areaIndex (3,5,9),true,(105917/1000000)⟩, ⟨areaIndex (1,3,9),true,(1702/15625)⟩,
   ⟨areaIndex (0,3,9),true,(110809/1000000)⟩, ⟨areaIndex (1,5,8),true,(57789/500000)⟩, ⟨areaIndex (1,2,3),true,(57743/500000)⟩,
   ⟨areaIndex (0,1,4),true,(113163/1000000)⟩, ⟨areaIndex (2,8,9),true,(173297/500000)⟩, ⟨areaIndex (2,3,4),true,(54699/125000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 14,[15, 5, 624, 23, 14, 618, 584],⟨areaIndex (5,7,9),true,(189397/1000000)⟩⟩, .regular ⟨.polynomial 15,[39, 614, 588, 25, 41, 616, 37],⟨areaIndex (3,5,8),true,(187297/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[589, 24, 39, 617, 1, 615, 38],⟨areaIndex (5,8,9),true,(167519/1000000)⟩⟩, .regular ⟨.polynomial 51,[621, 605, 43, 56, 16, 606, 535],⟨areaIndex (1,7,8),true,(112937/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[622, 24, 596, 50, 9, 51, 537],⟨areaIndex (1,7,9),true,(120601/1000000)⟩⟩, .regular ⟨.polynomial 60,[641, 38, 19, 627, 23, 52, 572],⟨areaIndex (0,2,7),true,(168819/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[52, 598, 26, 624, 627, 44, 573],⟨areaIndex (2,3,7),true,(105609/1000000)⟩⟩, .regular ⟨.polynomial 62,[26, 596, 23, 620, 643, 37, 577],⟨areaIndex (0,4,8),true,(48727/500000)⟩⟩,
   .regular ⟨.polynomial 66,[19, 595, 605, 11, 612, 48, 541],⟨areaIndex (4,7,8),true,(93871/1000000)⟩⟩, .regular ⟨.polynomial 20,[36, 10, 627],⟨areaIndex (0,1,3),true,(83163/200000)⟩⟩,
   .regular ⟨.polynomial 21,[644, 2, 40],⟨areaIndex (0,3,4),true,(25127/62500)⟩⟩, .regular ⟨.polynomial 22,[645, 43, 9],⟨areaIndex (0,3,5),true,(410211/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(410211/1000000)⟩, ⟨areaIndex (0,3,4),true,(25127/62500)⟩, ⟨areaIndex (0,1,3),true,(83163/200000)⟩,
   ⟨areaIndex (4,7,8),true,(93871/1000000)⟩, ⟨areaIndex (0,4,8),true,(48727/500000)⟩, ⟨areaIndex (2,3,7),true,(105609/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(168819/1000000)⟩, ⟨areaIndex (1,7,9),true,(120601/1000000)⟩, ⟨areaIndex (1,7,8),true,(112937/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(167519/1000000)⟩, ⟨areaIndex (3,5,8),true,(187297/1000000)⟩, ⟨areaIndex (5,7,9),true,(189397/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 71,[44, 12, 9],⟨areaIndex (0,5,9),true,(397889/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 626, 615],⟨areaIndex (1,2,4),true,(40641/125000)⟩⟩,
   .regular ⟨.polynomial 52,[632, 10, 54],⟨areaIndex (1,3,8),true,(83559/250000)⟩⟩, .regular ⟨.polynomial 53,[628, 11, 6],⟨areaIndex (1,4,7),true,(9369/31250)⟩⟩,
   .regular ⟨.polynomial 24,[23, 12, 603],⟨areaIndex (1,5,7),true,(64303/200000)⟩⟩, .regular ⟨.polynomial 25,[13, 12, 54],⟨areaIndex (1,8,9),true,(336823/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[11, 621, 59],⟨areaIndex (2,3,4),true,(218807/500000)⟩⟩, .regular ⟨.polynomial 68,[619, 22, 606],⟨areaIndex (2,5,7),true,(139503/500000)⟩⟩,
   .support 28 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [6, 63] ⟨areaIndex (1,2,5),true,(36591/250000)⟩, .support 29 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [36, 60] ⟨areaIndex (0,2,5),true,(73699/500000)⟩,
   .regular ⟨.polynomial 30,[43],⟨areaIndex (3,4,5),false,(271851/1000000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,4,5),false,(281193/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(281193/500000)⟩, ⟨areaIndex (3,4,5),false,(271851/1000000)⟩, ⟨areaIndex (0,2,5),true,(73699/500000)⟩,
   ⟨areaIndex (1,2,5),true,(36591/250000)⟩, ⟨areaIndex (2,5,7),true,(139503/500000)⟩, ⟨areaIndex (2,3,4),true,(218807/500000)⟩,
   ⟨areaIndex (1,8,9),true,(336823/1000000)⟩, ⟨areaIndex (1,5,7),true,(64303/200000)⟩, ⟨areaIndex (1,4,7),true,(9369/31250)⟩,
   ⟨areaIndex (1,3,8),true,(83559/250000)⟩, ⟨areaIndex (1,2,4),true,(40641/125000)⟩, ⟨areaIndex (0,5,9),true,(397889/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,0,5, false⟩,[605, 19, 648, 51, 606, 599],⟨areaIndex (0,5,7),false,(80899/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[606, 20, 649, 52, 661, 592],⟨areaIndex (1,5,7),false,(80127/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[607, 21, 650, 53, 15, 50, 621],⟨areaIndex (3,4,7),true,(747/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[608, 22, 651, 54, 661, 12, 56],⟨areaIndex (3,7,8),true,(25663/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[607, 61, 652, 22, 6, 592],⟨areaIndex (2,5,7),false,(545689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[608, 62, 653, 23, 17, 50, 33],⟨areaIndex (3,5,7),true,(63801/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[601, 3, 14, 648, 614, 19],⟨areaIndex (0,3,7),false,(369831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[602, 4, 15, 649, 602],⟨areaIndex (1,4,7),false,(70193/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,8, false⟩,[603, 5, 16, 650, 63, 645],⟨areaIndex (1,7,8),false,(22297/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[604, 63, 646, 18, 56, 648],⟨areaIndex (1,5,8),true,(57793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[605, 64, 647, 19, 605],⟨areaIndex (3,4,8),false,(116587/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,5, true⟩,[606, 65, 648, 20, 605, 632],⟨areaIndex (3,5,8),false,(96387/200000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(96387/200000)⟩, ⟨areaIndex (3,4,8),false,(116587/250000)⟩, ⟨areaIndex (1,5,8),true,(57793/500000)⟩,
   ⟨areaIndex (1,7,8),false,(22297/62500)⟩, ⟨areaIndex (1,4,7),false,(70193/125000)⟩, ⟨areaIndex (0,3,7),false,(369831/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(63801/250000)⟩, ⟨areaIndex (2,5,7),false,(545689/1000000)⟩, ⟨areaIndex (3,7,8),true,(25663/200000)⟩,
   ⟨areaIndex (3,4,7),true,(747/3125)⟩, ⟨areaIndex (1,5,7),false,(80127/125000)⟩, ⟨areaIndex (0,5,7),false,(80899/125000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[607, 66, 649, 21, 605, 13],⟨areaIndex (4,5,8),false,(33217/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[607, 7, 20, 655, 658, 642, 57],⟨areaIndex (2,7,9),true,(150309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,3, true⟩,[69, 10, 34, 656, 69],⟨areaIndex (1,3,7),false,(42731/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 30, 35, 652, 675, 671, 54],⟨areaIndex (0,5,8),true,(129917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,2, true⟩,[608, 68, 22, 653, 613, 612],⟨areaIndex (1,2,8),false,(547727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[609, 69, 23, 654, 612, 46],⟨areaIndex (1,3,8),false,(291527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[16, 629, 38, 8, 16],⟨areaIndex (1,5,8),false,(435079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[17, 630, 39, 9, 67, 640, 16],⟨areaIndex (3,4,8),true,(42321/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[577, 14, 24, 37, 577],⟨areaIndex (3,5,7),false,(104477/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[609, 44, 7, 25, 609],⟨areaIndex (5,7,9),false,(115031/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(115031/250000)⟩, ⟨areaIndex (3,5,7),false,(104477/200000)⟩, ⟨areaIndex (3,4,8),true,(42321/200000)⟩,
   ⟨areaIndex (1,5,8),false,(435079/1000000)⟩, ⟨areaIndex (1,3,8),false,(291527/500000)⟩, ⟨areaIndex (1,2,8),false,(547727/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(129917/1000000)⟩, ⟨areaIndex (1,3,7),false,(42731/125000)⟩, ⟨areaIndex (2,7,9),true,(150309/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(33217/125000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(83163/200000)⟩, ⟨areaIndex (0,1,3),false,(91823366567/125000000000)⟩, ⟨areaIndex (0,1,4),true,(113163/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(113743/250000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(73699/500000)⟩,
   ⟨areaIndex (0,2,5),false,(737626723299/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(168819/1000000)⟩, ⟨areaIndex (0,3,5),true,(410211/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(873927/1000000)⟩, ⟨areaIndex (0,3,7),true,(16317/125000)⟩, ⟨areaIndex (0,3,7),false,(369831/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(110809/1000000)⟩, ⟨areaIndex (0,4,8),true,(48727/500000)⟩,
   ⟨areaIndex (0,5,7),true,(157957/500000)⟩, ⟨areaIndex (0,5,7),false,(80899/125000)⟩, ⟨areaIndex (0,5,8),true,(129917/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(397889/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(57743/500000)⟩, ⟨areaIndex (1,2,3),false,(669022247/1000000000)⟩, ⟨areaIndex (1,2,4),true,(40641/125000)⟩,
   ⟨areaIndex (1,2,4),false,(737621/1000000)⟩, ⟨areaIndex (1,2,5),true,(36591/250000)⟩, ⟨areaIndex (1,2,8),false,(547727/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(728999/1000000)⟩, ⟨areaIndex (1,3,5),true,(728149/1000000)⟩, ⟨areaIndex (1,3,5),false,(61881457/62500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),false,(42731/125000)⟩, ⟨areaIndex (1,3,8),true,(83559/250000)⟩,
   ⟨areaIndex (1,3,8),false,(291527/500000)⟩, ⟨areaIndex (1,3,9),true,(1702/15625)⟩, ⟨areaIndex (1,4,5),true,(6651/62500)⟩,
   ⟨areaIndex (1,4,7),false,(70193/125000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(64303/200000)⟩,
   ⟨areaIndex (1,5,7),false,(80127/125000)⟩, ⟨areaIndex (1,5,8),true,(57793/500000)⟩, ⟨areaIndex (1,5,8),false,(435079/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(112937/1000000)⟩, ⟨areaIndex (1,7,8),false,(22297/62500)⟩, ⟨areaIndex (1,7,9),true,(120601/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(218807/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),true,(728149/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),false,(281193/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(139503/500000)⟩, ⟨areaIndex (2,5,7),false,(545689/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(140627/200000)⟩, ⟨areaIndex (2,5,9),false,(88943809123/100000000000)⟩, ⟨areaIndex (2,7,8),true,(46503/500000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(271851/1000000)⟩, ⟨areaIndex (3,4,8),true,(42321/200000)⟩,
   ⟨areaIndex (3,4,8),false,(116587/250000)⟩, ⟨areaIndex (3,5,7),true,(63801/250000)⟩, ⟨areaIndex (3,5,7),false,(104477/200000)⟩,
   ⟨areaIndex (3,5,8),true,(187297/1000000)⟩, ⟨areaIndex (3,5,8),false,(96387/200000)⟩, ⟨areaIndex (3,7,8),true,(25663/200000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(33217/125000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(189397/1000000)⟩, ⟨areaIndex (5,7,9),false,(115031/250000)⟩]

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
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmppmStage2
