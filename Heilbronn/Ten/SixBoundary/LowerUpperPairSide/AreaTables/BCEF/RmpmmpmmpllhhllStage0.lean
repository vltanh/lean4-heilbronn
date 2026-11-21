module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLHHLL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhllStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((80091/500000),(1017907/4000000)), ((55369/500000),(71149/250000)), ((128689/250000),(1382651/2000000)), ((304749/500000),(907/1000)), ((55369/500000),(71149/250000)), ((321717/400000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((7211/15625),(88187/125000)), ((126591/500000),(94321/200000)), ((352143/500000),(907/1000)), ((307461/500000),(166669/200000)), ((71/100),(1)), ((80091/500000),(680741/2000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (0,2,6) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false, Bracket.fact (3,5,6) true,
   Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (4,7,9) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (1,5,6) false,
   Bracket.fact (0,6,9) false, Bracket.fact (0,6,8) false, Bracket.fact (0,4,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false, Bracket.fact (0,3,6) true,
   Bracket.fact (0,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(425844163/500000000)⟩, ⟨areaIndex (1,3,5),false,(494850683/500000000)⟩, ⟨areaIndex (1,3,4),false,(444631/500000)⟩,
   ⟨areaIndex (1,2,8),false,(7741275043/16000000000)⟩, ⟨areaIndex (1,2,5),false,(46447/80000)⟩, ⟨areaIndex (1,2,4),false,(46447/80000)⟩,
   ⟨areaIndex (1,2,3),false,(42127429/80000000)⟩, ⟨areaIndex (0,8,9),false,(673163/1000000)⟩, ⟨areaIndex (0,4,9),false,(419909/500000)⟩,
   ⟨areaIndex (0,3,9),false,(373409/500000)⟩, ⟨areaIndex (0,3,5),false,(419909/500000)⟩, ⟨areaIndex (0,3,4),false,(98757705599/125000000000)⟩,
   ⟨areaIndex (0,2,8),false,(5047974356923/8000000000000)⟩, ⟨areaIndex (0,2,5),false,(580587598759/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(626174755231/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(5644661696543/8000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(1742141168229/4000000000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(41969/100000)⟩, ⟨areaIndex (1,4,5),true,(55369/500000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(374427382239/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(178851/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(774455070609/2000000000000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(144127199669/400000000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(5686461/50000000)⟩, ⟨areaIndex (0,2,8),true,(86723520873/250000000000)⟩, ⟨areaIndex (0,2,7),true,(932375554727/8000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(823885624837/2000000000000)⟩, ⟨areaIndex (0,2,3),true,(24466881681/62500000000)⟩, ⟨areaIndex (0,1,8),true,(40792734543/250000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(55369/500000)⟩, ⟨areaIndex (0,1,3),true,(26242294401/125000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (425844163/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (494850683/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (444631/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (7741275043/16000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (46447/80000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (46447/80000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (42127429/80000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (673163/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (419909/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (373409/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (419909/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (98757705599/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (5047974356923/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (580587598759/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (626174755231/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (5644661696543/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (1742141168229/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (41969/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (55369/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (374427382239/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (178851/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (774455070609/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (144127199669/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (5686461/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (86723520873/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (932375554727/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (823885624837/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (24466881681/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (40792734543/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (55369/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (26242294401/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,6,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 3 2 4 5 6

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 4 5 6 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 4 2 3 5 6

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 4 2 5 6 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 6 1 2 3 4

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 8 1 3 5 6

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 9 2 4 5 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 3 2 4 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 2 5 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 2 6 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 7 0 3 4 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 7 0 3 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 8 1 3 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 3 4 1 2 7 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 3 7 0 1 2 4

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 5 6 1 2 3 4

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 8 0 1 3 4

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,4,6)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,4,6,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,2,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,3,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,6,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,4,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,5,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((-1),[(2,6,8),(1,2,8)]), ((1023/1000),[(2,6,8)]), ((-1023/1000),[(1,6,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 6) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,4,7) 6

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,3) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,2,5) 6

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,2,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,5,7) 6

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨4,2,3,5,6⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 7 0 1 3 4

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 5 6 1 2 4 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,2,5,6)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,2,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (2,5,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,5,7,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def terms53 : SignedPoly := [((1),[(2,4,8),(2,6,8)]), ((1023/1000),[(2,4,8)]), ((1023/1000),[(4,6,8)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 6) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation54 : Relation := .fan (0,2,8) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (1,3,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 1 3 2 7 8 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 3 5 0 2 4 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 7 9 0 1 2 3

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,2,3,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,3,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def terms61 : SignedPoly := [((-1),[(1,2,8),(2,6,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,6)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 6) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation62 : Relation := .fan (0,5,7) 6

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨0,4,6,7,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   clause61_holds S hs,
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 66, 25],⟨areaIndex (0,4,8),false,(302031/500000)⟩⟩, .regular ⟨.polynomial 1,[11, 67, 24],⟨areaIndex (0,5,8),false,(326909/500000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 40, 27],⟨areaIndex (2,4,8),false,(665689/1000000)⟩⟩, .regular ⟨.polynomial 3,[71, 60, 69, 67, 2],⟨areaIndex (0,3,6),true,(30291/250000)⟩⟩,
   .regular ⟨.polynomial 4,[84, 45, 76, 59, 19],⟨areaIndex (1,2,4),true,(127181/500000)⟩⟩, .regular ⟨.polynomial 5,[46, 35, 43, 41, 2],⟨areaIndex (2,3,7),true,(109947/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[85, 32, 74, 55, 8],⟨areaIndex (0,3,7),true,(69223/500000)⟩⟩, .regular ⟨.polynomial 7,[86, 32, 73, 58, 18],⟨areaIndex (1,3,8),true,(27231/250000)⟩⟩,
   .regular ⟨.polynomial 8,[81, 33, 74, 49, 19],⟨areaIndex (2,3,8),true,(127773/1000000)⟩⟩, .regular ⟨.polynomial 9,[81, 36, 74, 50, 20],⟨areaIndex (2,4,5),true,(130183/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 6, 30, 83, 44, 78, 20],⟨areaIndex (2,4,6),true,(27797/200000)⟩⟩, .regular ⟨.polynomial 11,[31, 4, 28, 79, 30, 7, 21],⟨areaIndex (4,6,7),true,(105601/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(105601/1000000)⟩, ⟨areaIndex (2,4,6),true,(27797/200000)⟩, ⟨areaIndex (2,4,5),true,(130183/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(127773/1000000)⟩, ⟨areaIndex (1,3,8),true,(27231/250000)⟩, ⟨areaIndex (0,3,7),true,(69223/500000)⟩,
   ⟨areaIndex (2,3,7),true,(109947/1000000)⟩, ⟨areaIndex (1,2,4),true,(127181/500000)⟩, ⟨areaIndex (0,3,6),true,(30291/250000)⟩,
   ⟨areaIndex (2,4,8),false,(665689/1000000)⟩, ⟨areaIndex (0,5,8),false,(326909/500000)⟩, ⟨areaIndex (0,4,8),false,(302031/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[52, 76, 46, 80, 51, 77, 26],⟨areaIndex (3,5,6),true,(7737/31250)⟩⟩, .regular ⟨.polynomial 13,[47, 76, 44, 78, 46, 77, 27],⟨areaIndex (5,6,8),true,(79819/500000)⟩⟩,
   .regular ⟨.polynomial 14,[69, 78, 55, 90, 9, 10, 16],⟨areaIndex (0,2,6),true,(68207/500000)⟩⟩, .regular ⟨.polynomial 15,[65, 72, 2, 89, 60, 81, 13],⟨areaIndex (1,3,6),true,(36307/200000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 72, 35, 85, 52, 75, 24],⟨areaIndex (2,5,7),true,(51931/500000)⟩⟩, .regular ⟨.polynomial 17,[53, 9, 47, 68, 52, 66, 23],⟨areaIndex (4,7,8),true,(38971/200000)⟩⟩,
   .regular ⟨.polynomial 18,[1, 10, 48, 68, 51, 67, 24],⟨areaIndex (5,7,8),true,(46131/200000)⟩⟩, .regular ⟨.polynomial 19,[51, 11, 49, 3, 50, 68, 25],⟨areaIndex (6,7,8),true,(10057/100000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 91, 85, 14, 87, 56, 31],⟨areaIndex (2,5,7),true,(108353/1000000)⟩⟩, .regular ⟨.polynomial 21,[89, 51, 46, 92, 87, 57, 20],⟨areaIndex (2,3,7),true,(34777/250000)⟩⟩,
   .regular ⟨.polynomial 22,[71, 50, 64, 13, 70, 52, 25],⟨areaIndex (3,7,9),true,(1501/15625)⟩⟩, .regular ⟨.polynomial 23,[77, 48, 53, 74, 66, 64, 26],⟨areaIndex (3,4,7),true,(144393/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(144393/500000)⟩, ⟨areaIndex (3,7,9),true,(1501/15625)⟩, ⟨areaIndex (2,3,7),true,(34777/250000)⟩,
   ⟨areaIndex (2,5,7),true,(108353/1000000)⟩, ⟨areaIndex (6,7,8),true,(10057/100000)⟩, ⟨areaIndex (5,7,8),true,(46131/200000)⟩,
   ⟨areaIndex (4,7,8),true,(38971/200000)⟩, ⟨areaIndex (2,5,7),true,(51931/500000)⟩, ⟨areaIndex (1,3,6),true,(36307/200000)⟩,
   ⟨areaIndex (0,2,6),true,(68207/500000)⟩, ⟨areaIndex (5,6,8),true,(79819/500000)⟩, ⟨areaIndex (3,5,6),true,(7737/31250)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[104, 0, 96, 73, 102, 2, 29],⟨areaIndex (0,3,7),true,(138777/1000000)⟩⟩, .regular ⟨.polynomial 25,[80, 45, 66, 70, 76, 59, 30],⟨areaIndex (3,5,6),true,(67613/250000)⟩⟩,
   .regular ⟨.polynomial 26,[105, 8, 94, 69, 104, 48, 28],⟨areaIndex (0,7,8),true,(65081/500000)⟩⟩, .regular ⟨.polynomial 27,[38, 23, 91],⟨areaIndex (3,4,6),false,(287949/500000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 84, 5],⟨areaIndex (0,3,9),true,(327841/1000000)⟩⟩, .regular ⟨.polynomial 29,[93, 87, 17],⟨areaIndex (0,4,7),true,(291601/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[84, 79, 8],⟨areaIndex (1,2,3),true,(81277/250000)⟩⟩, .regular ⟨.polynomial 31,[80, 73, 8],⟨areaIndex (1,3,9),true,(17629/62500)⟩⟩,
   .regular ⟨.polynomial 32,[68, 62, 14],⟨areaIndex (2,4,8),true,(76171/200000)⟩⟩, .regular ⟨.polynomial 33,[65, 63, 13],⟨areaIndex (2,6,8),true,(28657/100000)⟩⟩,
   .regular ⟨.polynomial 34,[59, 56, 16],⟨areaIndex (3,4,7),true,(76171/200000)⟩⟩, .regular ⟨.polynomial 35,[58, 57, 16],⟨areaIndex (3,5,7),true,(83331/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(83331/200000)⟩, ⟨areaIndex (3,4,7),true,(76171/200000)⟩, ⟨areaIndex (2,6,8),true,(28657/100000)⟩,
   ⟨areaIndex (2,4,8),true,(76171/200000)⟩, ⟨areaIndex (1,3,9),true,(17629/62500)⟩, ⟨areaIndex (1,2,3),true,(81277/250000)⟩,
   ⟨areaIndex (0,4,7),true,(291601/1000000)⟩, ⟨areaIndex (0,3,9),true,(327841/1000000)⟩, ⟨areaIndex (3,4,6),false,(287949/500000)⟩,
   ⟨areaIndex (0,7,8),true,(65081/500000)⟩, ⟨areaIndex (3,5,6),true,(67613/250000)⟩, ⟨areaIndex (0,3,7),true,(138777/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 36 ⟨areaIndex (2,6,8), areaIndex (1,2,8), areaIndex (1,6,8), (1023/1000)⟩ [2, 39] ⟨areaIndex (1,6,8),true,(37759/250000)⟩, .regular ⟨.polynomial 37,[6],⟨areaIndex (1,2,5),true,(81277/250000)⟩⟩,
   .regular ⟨.polynomial 38,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[54, 17, 14, 110, 104, 29, 66],⟨areaIndex (4,5,7),true,(100313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 6,2,3, true⟩,[54, 29, 104, 25, 55, 40],⟨areaIndex (2,3,6),false,(346383/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[54, 75, 102, 26, 109, 82, 68],⟨areaIndex (3,4,6),true,(285539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[55, 76, 103, 27, 12, 78, 2],⟨areaIndex (4,6,7),true,(12653/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[56, 77, 104, 28, 106, 10, 61],⟨areaIndex (4,6,8),true,(181929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[56, 74, 17, 115, 15, 81, 65],⟨areaIndex (3,7,9),true,(31903/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,5, true⟩,[56, 3, 109, 41, 112, 110],⟨areaIndex (0,5,6),true,(47977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[57, 71, 109, 112, 61, 60],⟨areaIndex (0,2,8),false,(30659/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[58, 72, 110, 113, 119, 47],⟨areaIndex (2,4,8),false,(60269/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(60269/100000)⟩, ⟨areaIndex (0,2,8),false,(30659/50000)⟩, ⟨areaIndex (0,5,6),true,(47977/500000)⟩,
   ⟨areaIndex (3,7,9),true,(31903/250000)⟩, ⟨areaIndex (4,6,8),true,(181929/1000000)⟩, ⟨areaIndex (4,6,7),true,(12653/100000)⟩,
   ⟨areaIndex (3,4,6),true,(285539/1000000)⟩, ⟨areaIndex (2,3,6),false,(346383/500000)⟩, ⟨areaIndex (4,5,7),true,(100313/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(81277/250000)⟩, ⟨areaIndex (1,6,8),true,(37759/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[58, 71, 108, 114, 125, 49],⟨areaIndex (1,5,8),false,(47513/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[59, 72, 109, 115, 124, 98, 93],⟨areaIndex (1,7,8),true,(113597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[59, 5, 106, 25, 130, 19, 102],⟨areaIndex (1,2,7),true,(7619/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,2,8, true⟩,[50, 7, 108, 115, 4, 3],⟨areaIndex (2,6,8),false,(258581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[50, 38, 109, 6, 132, 14, 105],⟨areaIndex (1,2,6),true,(4791/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[51, 39, 110, 7, 128, 97, 3],⟨areaIndex (1,6,7),true,(122479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[60, 32, 103, 3, 130, 39, 50],⟨areaIndex (0,6,7),true,(107187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[61, 33, 104, 4, 129, 125, 121],⟨areaIndex (0,7,8),true,(19547/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[60, 90, 101, 3, 107, 97, 83],⟨areaIndex (3,4,6),true,(36121/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[60, 87, 7, 6, 25, 94, 78],⟨areaIndex (3,7,9),true,(129341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[61, 88, 8, 7, 105, 48, 76],⟨areaIndex (4,5,7),true,(105139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[61, 84, 105, 51, 139, 74, 73],⟨areaIndex (0,2,8),false,(30617/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(30617/50000)⟩, ⟨areaIndex (4,5,7),true,(105139/1000000)⟩, ⟨areaIndex (3,7,9),true,(129341/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(36121/125000)⟩, ⟨areaIndex (0,7,8),true,(19547/125000)⟩, ⟨areaIndex (0,6,7),true,(107187/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(122479/1000000)⟩, ⟨areaIndex (1,2,6),true,(4791/31250)⟩, ⟨areaIndex (2,6,8),false,(258581/500000)⟩,
   ⟨areaIndex (1,2,7),true,(7619/62500)⟩, ⟨areaIndex (1,7,8),true,(113597/1000000)⟩, ⟨areaIndex (1,5,8),false,(47513/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 6,3,7, true⟩,[11, 46, 23, 105, 109, 24, 82],⟨areaIndex (3,6,7),true,(78651/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[61, 26, 97, 39, 95, 35, 81],⟨areaIndex (5,6,7),true,(14047/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[21, 1, 94, 40, 142, 141, 138],⟨areaIndex (0,1,7),true,(54349/500000)⟩⟩, .regular ⟨.polynomial 39,[127, 8, 20],⟨areaIndex (0,4,7),true,(326717/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 113, 42],⟨areaIndex (1,2,3),true,(88503/250000)⟩⟩, .regular ⟨.polynomial 41,[12, 110, 99],⟨areaIndex (1,2,5),true,(21207/62500)⟩⟩,
   .regular ⟨.polynomial 42,[15, 16, 96],⟨areaIndex (1,2,8),true,(328501/1000000)⟩⟩, .regular ⟨.polynomial 43,[112, 13, 5],⟨areaIndex (1,5,7),true,(65571/200000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 58, 2, 109, 29],⟨areaIndex (1,2,4),true,(310439/1000000)⟩⟩, .regular ⟨.polynomial 45,[148, 110, 137, 4, 71],⟨areaIndex (0,2,3),true,(440119/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[149, 35, 138, 119, 72],⟨areaIndex (0,3,7),true,(40623/250000)⟩⟩, .regular ⟨.polynomial 8,[1, 96, 137, 112, 82],⟨areaIndex (2,3,8),true,(133499/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(133499/1000000)⟩, ⟨areaIndex (0,3,7),true,(40623/250000)⟩, ⟨areaIndex (0,2,3),true,(440119/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(310439/1000000)⟩, ⟨areaIndex (1,5,7),true,(65571/200000)⟩, ⟨areaIndex (1,2,8),true,(328501/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(21207/62500)⟩, ⟨areaIndex (1,2,3),true,(88503/250000)⟩, ⟨areaIndex (0,4,7),true,(326717/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(54349/500000)⟩, ⟨areaIndex (5,6,7),true,(14047/125000)⟩, ⟨areaIndex (3,6,7),true,(78651/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[113, 92, 61, 99, 44],⟨areaIndex (2,4,5),true,(33629/250000)⟩⟩, .regular ⟨.polynomial 10,[0, 69, 93, 3, 107, 141, 83],⟨areaIndex (2,4,6),true,(144997/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 138, 115, 150, 5, 70, 76],⟨areaIndex (0,2,6),true,(1519/10000)⟩⟩, .regular ⟨.polynomial 17,[111, 67, 105, 126, 42, 124, 81],⟨areaIndex (4,7,8),true,(212843/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[55, 68, 106, 126, 109, 125, 82],⟨areaIndex (5,7,8),true,(7237/31250)⟩⟩, .regular ⟨.polynomial 47,[156, 113, 145, 26, 155, 55, 79],⟨areaIndex (0,2,7),true,(26883/200000)⟩⟩,
   .regular ⟨.polynomial 20,[105, 0, 143, 56, 145, 114, 89],⟨areaIndex (2,5,7),true,(113889/1000000)⟩⟩, .regular ⟨.polynomial 21,[147, 109, 104, 1, 145, 115, 78],⟨areaIndex (2,3,7),true,(70929/500000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 100, 121, 125, 131, 114, 85],⟨areaIndex (3,5,6),true,(70617/250000)⟩⟩, .regular ⟨.polynomial 48,[48, 126, 127, 115, 14, 101, 86],⟨areaIndex (5,6,8),true,(180853/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 36, 116],⟨areaIndex (0,2,5),true,(170427/500000)⟩⟩, .regular ⟨.polynomial 50,[5, 27, 113],⟨areaIndex (0,2,8),true,(383791/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(383791/1000000)⟩, ⟨areaIndex (0,2,5),true,(170427/500000)⟩, ⟨areaIndex (5,6,8),true,(180853/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(70617/250000)⟩, ⟨areaIndex (2,3,7),true,(70929/500000)⟩, ⟨areaIndex (2,5,7),true,(113889/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(26883/200000)⟩, ⟨areaIndex (5,7,8),true,(7237/31250)⟩, ⟨areaIndex (4,7,8),true,(212843/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(1519/10000)⟩, ⟨areaIndex (2,4,6),true,(144997/1000000)⟩, ⟨areaIndex (2,4,5),true,(33629/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[13, 140, 26],⟨areaIndex (0,3,9),true,(384833/1000000)⟩⟩, .regular ⟨.polynomial 30,[34, 134, 5],⟨areaIndex (1,2,3),true,(178381/500000)⟩⟩,
   .regular ⟨.polynomial 32,[122, 116, 10],⟨areaIndex (2,4,8),true,(398843/1000000)⟩⟩, .regular ⟨.polynomial 51,[8, 117, 10],⟨areaIndex (2,5,8),true,(438473/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 117, 104],⟨areaIndex (2,5,9),true,(299889/1000000)⟩⟩, .regular ⟨.polynomial 34,[114, 111, 13],⟨areaIndex (3,4,7),true,(398843/1000000)⟩⟩,
   .support 53 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [3, 38] ⟨areaIndex (4,6,8),true,(98607/500000)⟩, .regular ⟨.polynomial 37,[5],⟨areaIndex (1,2,5),true,(178381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 6,2,3, true⟩,[106, 18, 156, 17, 107, 92],⟨areaIndex (2,3,6),false,(691363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[106, 127, 47, 18, 29, 129, 34],⟨areaIndex (4,6,7),true,(133613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[34, 124, 38, 16, 9, 131, 115],⟨areaIndex (3,7,9),true,(68661/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[105, 118, 155, 161, 32, 144, 27],⟨areaIndex (1,7,8),true,(24149/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(24149/200000)⟩, ⟨areaIndex (3,7,9),true,(68661/500000)⟩, ⟨areaIndex (4,6,7),true,(133613/1000000)⟩,
   ⟨areaIndex (2,3,6),false,(691363/1000000)⟩, ⟨areaIndex (1,2,5),true,(178381/500000)⟩, ⟨areaIndex (4,6,8),true,(98607/500000)⟩,
   ⟨areaIndex (3,4,7),true,(398843/1000000)⟩, ⟨areaIndex (2,5,9),true,(299889/1000000)⟩, ⟨areaIndex (2,5,8),true,(438473/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(398843/1000000)⟩, ⟨areaIndex (1,2,3),true,(178381/500000)⟩, ⟨areaIndex (0,3,9),true,(384833/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[106, 119, 156, 162, 168, 96, 23],⟨areaIndex (2,4,8),false,(301273/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[106, 2, 153, 26, 177, 11, 149],⟨areaIndex (1,2,7),true,(25169/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,2,8, true⟩,[97, 7, 155, 162, 38, 1],⟨areaIndex (2,6,8),false,(258279/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,3,7, true⟩,[98, 8, 156, 163, 28, 9, 121],⟨areaIndex (3,6,7),true,(81387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[98, 18, 157, 54, 37, 32, 4],⟨areaIndex (1,6,7),true,(141639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[107, 21, 150, 3, 177, 26, 97],⟨areaIndex (0,6,7),true,(27533/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[108, 22, 151, 4, 176, 18, 168],⟨areaIndex (0,7,8),true,(81629/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[106, 133, 7, 5, 150, 30, 121],⟨areaIndex (4,5,7),true,(10677/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[104, 14, 140, 24, 65, 131],⟨areaIndex (3,5,7),false,(3207/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[105, 15, 141, 25, 139, 24, 125],⟨areaIndex (5,6,7),true,(14211/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[106, 131, 19, 34, 23, 173, 171],⟨areaIndex (0,5,8),true,(40151/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[14, 7, 139, 27, 187, 186, 183],⟨areaIndex (0,1,7),true,(10873/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(10873/100000)⟩, ⟨areaIndex (0,5,8),true,(40151/100000)⟩, ⟨areaIndex (5,6,7),true,(14211/125000)⟩,
   ⟨areaIndex (3,5,7),false,(3207/5000)⟩, ⟨areaIndex (4,5,7),true,(10677/100000)⟩, ⟨areaIndex (0,7,8),true,(81629/500000)⟩,
   ⟨areaIndex (0,6,7),true,(27533/250000)⟩, ⟨areaIndex (1,6,7),true,(141639/1000000)⟩, ⟨areaIndex (3,6,7),true,(81387/500000)⟩,
   ⟨areaIndex (2,6,8),false,(258279/500000)⟩, ⟨areaIndex (1,2,7),true,(25169/200000)⟩, ⟨areaIndex (2,4,8),false,(301273/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 31, 130, 131, 145, 19, 137],⟨areaIndex (2,8,9),true,(122997/1000000)⟩⟩, .regular ⟨.polynomial 54,[31, 6, 139],⟨areaIndex (0,2,8),true,(390673/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[174, 8, 16],⟨areaIndex (0,4,7),true,(67349/200000)⟩⟩, .regular ⟨.polynomial 40,[13, 160, 31],⟨areaIndex (1,2,3),true,(360703/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 16, 142],⟨areaIndex (1,2,8),true,(33959/100000)⟩⟩, .regular ⟨.polynomial 55,[162, 155, 18],⟨areaIndex (1,3,9),true,(161661/500000)⟩⟩,
   .regular ⟨.polynomial 43,[159, 13, 8],⟨areaIndex (1,5,7),true,(348327/1000000)⟩⟩, .regular ⟨.polynomial 44,[3, 42, 23, 156, 76],⟨areaIndex (1,2,4),true,(13059/40000)⟩⟩,
   .regular ⟨.polynomial 45,[195, 157, 184, 4, 118],⟨areaIndex (0,2,3),true,(445341/1000000)⟩⟩, .regular ⟨.polynomial 6,[196, 27, 185, 166, 119],⟨areaIndex (0,3,7),true,(83369/500000)⟩⟩,
   .regular ⟨.polynomial 46,[159, 138, 44, 145, 90],⟨areaIndex (2,4,5),true,(135487/1000000)⟩⟩, .regular ⟨.polynomial 10,[0, 115, 139, 2, 153, 187, 129],⟨areaIndex (2,4,6),true,(29143/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(29143/200000)⟩, ⟨areaIndex (2,4,5),true,(135487/1000000)⟩, ⟨areaIndex (0,3,7),true,(83369/500000)⟩,
   ⟨areaIndex (0,2,3),true,(445341/1000000)⟩, ⟨areaIndex (1,2,4),true,(13059/40000)⟩, ⟨areaIndex (1,5,7),true,(348327/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(161661/500000)⟩, ⟨areaIndex (1,2,8),true,(33959/100000)⟩, ⟨areaIndex (1,2,3),true,(360703/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(67349/200000)⟩, ⟨areaIndex (0,2,8),true,(390673/1000000)⟩, ⟨areaIndex (2,8,9),true,(122997/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 14,[8, 184, 161, 196, 4, 116, 122],⟨areaIndex (0,2,6),true,(4837/31250)⟩⟩, .regular ⟨.polynomial 17,[157, 113, 151, 172, 34, 170, 127],⟨areaIndex (4,7,8),true,(10801/50000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 114, 152, 172, 34, 171, 128],⟨areaIndex (5,7,8),true,(233247/1000000)⟩⟩, .regular ⟨.polynomial 56,[153, 9, 14, 172, 152, 115, 129],⟨areaIndex (7,8,9),true,(98059/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[203, 160, 192, 26, 202, 44, 126],⟨areaIndex (0,2,7),true,(137833/1000000)⟩⟩, .regular ⟨.polynomial 20,[152, 0, 190, 45, 192, 161, 136],⟨areaIndex (2,5,7),true,(22923/200000)⟩⟩,
   .regular ⟨.polynomial 21,[194, 156, 151, 1, 192, 162, 125],⟨areaIndex (2,3,7),true,(28477/200000)⟩⟩, .regular ⟨.polynomial 57,[199, 150, 40, 194, 17, 154, 88],⟨areaIndex (0,4,8),true,(15499/40000)⟩⟩,
   .regular ⟨.polynomial 25,[16, 148, 169, 173, 179, 162, 133],⟨areaIndex (3,5,6),true,(14177/50000)⟩⟩, .regular ⟨.polynomial 48,[42, 174, 175, 163, 16, 149, 134],⟨areaIndex (5,6,8),true,(185511/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[210, 35, 18, 186, 209, 159, 145],⟨areaIndex (1,7,9),true,(93313/1000000)⟩⟩, .regular ⟨.polynomial 59,[6, 13, 4],⟨areaIndex (0,2,3),true,(111739/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(111739/250000)⟩, ⟨areaIndex (1,7,9),true,(93313/1000000)⟩, ⟨areaIndex (5,6,8),true,(185511/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(14177/50000)⟩, ⟨areaIndex (0,4,8),true,(15499/40000)⟩, ⟨areaIndex (2,3,7),true,(28477/200000)⟩,
   ⟨areaIndex (2,5,7),true,(22923/200000)⟩, ⟨areaIndex (0,2,7),true,(137833/1000000)⟩, ⟨areaIndex (7,8,9),true,(98059/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(233247/1000000)⟩, ⟨areaIndex (4,7,8),true,(10801/50000)⟩, ⟨areaIndex (0,2,6),true,(4837/31250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 49,[11, 86, 166],⟨areaIndex (0,2,5),true,(171869/500000)⟩⟩, .regular ⟨.polynomial 50,[8, 30, 163],⟨areaIndex (0,2,8),true,(394091/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 190, 39],⟨areaIndex (0,3,9),true,(19853/50000)⟩⟩, .regular ⟨.polynomial 30,[37, 184, 8],⟨areaIndex (1,2,3),true,(36123/100000)⟩⟩,
   .regular ⟨.polynomial 32,[172, 166, 14],⟨areaIndex (2,4,8),true,(20101/50000)⟩⟩, .regular ⟨.polynomial 51,[11, 167, 14],⟨areaIndex (2,5,8),true,(220431/500000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 167, 154],⟨areaIndex (2,5,9),true,(60123/200000)⟩⟩, .regular ⟨.polynomial 34,[164, 161, 17],⟨areaIndex (3,4,7),true,(20101/50000)⟩⟩,
   .support 53 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [3, 41] ⟨areaIndex (4,6,8),true,(99511/500000)⟩, .regular ⟨.polynomial 37,[5],⟨areaIndex (1,2,5),true,(36123/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[155, 176, 96, 21, 31, 178, 38],⟨areaIndex (4,6,7),true,(67857/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[83, 173, 40, 18, 8, 180, 164],⟨areaIndex (3,7,9),true,(139179/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(139179/1000000)⟩, ⟨areaIndex (4,6,7),true,(67857/500000)⟩, ⟨areaIndex (1,2,5),true,(36123/100000)⟩,
   ⟨areaIndex (4,6,8),true,(99511/500000)⟩, ⟨areaIndex (3,4,7),true,(20101/50000)⟩, ⟨areaIndex (2,5,9),true,(60123/200000)⟩,
   ⟨areaIndex (2,5,8),true,(220431/500000)⟩, ⟨areaIndex (2,4,8),true,(20101/50000)⟩, ⟨areaIndex (1,2,3),true,(36123/100000)⟩,
   ⟨areaIndex (0,3,9),true,(19853/50000)⟩, ⟨areaIndex (0,2,8),true,(394091/1000000)⟩, ⟨areaIndex (0,2,5),true,(171869/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[155, 169, 16, 210, 12, 185],⟨areaIndex (2,3,8),true,(4197/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[155, 168, 38, 211, 37, 194, 30],⟨areaIndex (1,7,8),true,(15377/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[156, 169, 39, 212, 218, 146, 27],⟨areaIndex (2,4,8),false,(301219/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,2,8, true⟩,[146, 6, 204, 211, 87, 0],⟨areaIndex (2,6,8),false,(258271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[146, 18, 205, 102, 40, 33, 2],⟨areaIndex (1,6,7),true,(144907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[156, 25, 205, 46, 229, 36, 201],⟨areaIndex (1,2,7),true,(127067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[156, 23, 199, 0, 226, 29, 146],⟨areaIndex (0,6,7),true,(110707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[157, 24, 200, 1, 225, 17, 217],⟨areaIndex (0,7,8),true,(41287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[155, 182, 6, 2, 199, 33, 170],⟨areaIndex (4,5,7),true,(26803/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[153, 13, 189, 26, 233, 232, 231],⟨areaIndex (0,1,7),true,(54367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[154, 14, 190, 27, 115, 181],⟨areaIndex (3,5,7),false,(640781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[155, 15, 191, 28, 189, 26, 175],⟨areaIndex (5,6,7),true,(22761/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(22761/200000)⟩, ⟨areaIndex (3,5,7),false,(640781/1000000)⟩, ⟨areaIndex (0,1,7),true,(54367/500000)⟩,
   ⟨areaIndex (4,5,7),true,(26803/250000)⟩, ⟨areaIndex (0,7,8),true,(41287/250000)⟩, ⟨areaIndex (0,6,7),true,(110707/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(127067/1000000)⟩, ⟨areaIndex (1,6,7),true,(144907/1000000)⟩, ⟨areaIndex (2,6,8),false,(258271/500000)⟩,
   ⟨areaIndex (2,4,8),false,(301219/500000)⟩, ⟨areaIndex (1,7,8),true,(15377/125000)⟩, ⟨areaIndex (2,3,8),true,(4197/31250)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[156, 181, 19, 11, 23, 223, 221],⟨areaIndex (0,5,8),true,(404067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[2, 34, 179, 180, 194, 18, 186],⟨areaIndex (2,8,9),true,(30783/250000)⟩⟩,
   .regular ⟨.polynomial 54,[33, 6, 188],⟨areaIndex (0,2,8),true,(395981/1000000)⟩⟩, .regular ⟨.polynomial 39,[223, 8, 16],⟨areaIndex (0,4,7),true,(339421/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 209, 33],⟨areaIndex (1,2,3),true,(90613/250000)⟩⟩, .regular ⟨.polynomial 42,[11, 15, 191],⟨areaIndex (1,2,8),true,(343083/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[211, 31, 18],⟨areaIndex (1,3,9),true,(81373/250000)⟩⟩, .regular ⟨.polynomial 43,[208, 14, 7],⟨areaIndex (1,5,7),true,(10991/31250)⟩⟩,
   .regular ⟨.polynomial 44,[3, 45, 22, 205, 125],⟨areaIndex (1,2,4),true,(330541/1000000)⟩⟩, .regular ⟨.polynomial 6,[244, 25, 233, 214, 167],⟨areaIndex (0,3,7),true,(2617/15625)⟩⟩,
   .regular ⟨.polynomial 46,[207, 186, 46, 193, 138],⟨areaIndex (2,4,5),true,(67801/500000)⟩⟩, .regular ⟨.polynomial 10,[0, 163, 187, 35, 201, 235, 177],⟨areaIndex (2,4,6),true,(145911/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(145911/1000000)⟩, ⟨areaIndex (2,4,5),true,(67801/500000)⟩, ⟨areaIndex (0,3,7),true,(2617/15625)⟩,
   ⟨areaIndex (1,2,4),true,(330541/1000000)⟩, ⟨areaIndex (1,5,7),true,(10991/31250)⟩, ⟨areaIndex (1,3,9),true,(81373/250000)⟩,
   ⟨areaIndex (1,2,8),true,(343083/1000000)⟩, ⟨areaIndex (1,2,3),true,(90613/250000)⟩, ⟨areaIndex (0,4,7),true,(339421/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(395981/1000000)⟩, ⟨areaIndex (2,8,9),true,(30783/250000)⟩, ⟨areaIndex (0,5,8),true,(404067/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 14,[7, 232, 209, 244, 3, 164, 170],⟨areaIndex (0,2,6),true,(155521/1000000)⟩⟩, .regular ⟨.polynomial 17,[205, 161, 199, 220, 32, 218, 175],⟨areaIndex (4,7,8),true,(216581/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 162, 200, 220, 32, 219, 176],⟨areaIndex (5,7,8),true,(11691/50000)⟩⟩, .regular ⟨.polynomial 56,[201, 8, 13, 220, 200, 163, 177],⟨areaIndex (7,8,9),true,(49233/500000)⟩⟩,
   .regular ⟨.polynomial 47,[251, 208, 240, 22, 250, 45, 174],⟨areaIndex (0,2,7),true,(34713/250000)⟩⟩, .regular ⟨.polynomial 20,[200, 0, 238, 46, 240, 209, 184],⟨areaIndex (2,5,7),true,(114797/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[242, 204, 199, 1, 240, 210, 173],⟨areaIndex (2,3,7),true,(71271/500000)⟩⟩, .regular ⟨.polynomial 57,[247, 198, 38, 242, 16, 202, 136],⟨areaIndex (0,4,8),true,(7809/20000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 196, 217, 221, 227, 210, 181],⟨areaIndex (3,5,6),true,(14191/50000)⟩⟩, .regular ⟨.polynomial 48,[40, 222, 223, 211, 15, 197, 182],⟨areaIndex (5,6,8),true,(186579/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[258, 34, 17, 234, 257, 207, 193],⟨areaIndex (1,7,9),true,(93789/1000000)⟩⟩, .regular ⟨.polynomial 59,[6, 13, 4],⟨areaIndex (0,2,3),true,(224441/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(224441/500000)⟩, ⟨areaIndex (1,7,9),true,(93789/1000000)⟩, ⟨areaIndex (5,6,8),true,(186579/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(14191/50000)⟩, ⟨areaIndex (0,4,8),true,(7809/20000)⟩, ⟨areaIndex (2,3,7),true,(71271/500000)⟩,
   ⟨areaIndex (2,5,7),true,(114797/1000000)⟩, ⟨areaIndex (0,2,7),true,(34713/250000)⟩, ⟨areaIndex (7,8,9),true,(49233/500000)⟩,
   ⟨areaIndex (5,7,8),true,(11691/50000)⟩, ⟨areaIndex (4,7,8),true,(216581/1000000)⟩, ⟨areaIndex (0,2,6),true,(155521/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 49,[11, 134, 214],⟨areaIndex (0,2,5),true,(13779/40000)⟩⟩, .regular ⟨.polynomial 50,[8, 29, 211],⟨areaIndex (0,2,8),true,(397/1000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 238, 38],⟨areaIndex (0,3,9),true,(399667/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 232, 8],⟨areaIndex (1,2,3),true,(362609/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[220, 214, 14],⟨areaIndex (2,4,8),true,(402581/1000000)⟩⟩, .regular ⟨.polynomial 51,[11, 215, 14],⟨areaIndex (2,5,8),true,(441617/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 215, 202],⟨areaIndex (2,5,9),true,(300797/1000000)⟩⟩, .regular ⟨.polynomial 34,[212, 209, 17],⟨areaIndex (3,4,7),true,(402581/1000000)⟩⟩,
   .support 53 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [3, 40] ⟨areaIndex (4,6,8),true,(99653/500000)⟩, .regular ⟨.polynomial 37,[5],⟨areaIndex (1,2,5),true,(362609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[203, 224, 144, 21, 30, 226, 37],⟨areaIndex (4,6,7),true,(136279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[131, 221, 39, 18, 8, 228, 212],⟨areaIndex (3,7,9),true,(5583/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(5583/40000)⟩, ⟨areaIndex (4,6,7),true,(136279/1000000)⟩, ⟨areaIndex (1,2,5),true,(362609/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(99653/500000)⟩, ⟨areaIndex (3,4,7),true,(402581/1000000)⟩, ⟨areaIndex (2,5,9),true,(300797/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(441617/1000000)⟩, ⟨areaIndex (2,4,8),true,(402581/1000000)⟩, ⟨areaIndex (1,2,3),true,(362609/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(399667/1000000)⟩, ⟨areaIndex (0,2,8),true,(397/1000)⟩, ⟨areaIndex (0,2,5),true,(13779/40000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[203, 217, 16, 258, 12, 233],⟨areaIndex (2,3,8),true,(134531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[203, 216, 36, 259, 39, 242, 29],⟨areaIndex (1,7,8),true,(123391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[204, 217, 37, 260, 266, 194, 27],⟨areaIndex (2,4,8),false,(301213/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,2,8, true⟩,[194, 6, 252, 259, 135, 0],⟨areaIndex (2,6,8),false,(25827/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[194, 18, 253, 150, 42, 32, 2],⟨areaIndex (1,6,7),true,(72723/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[204, 25, 253, 45, 277, 35, 249],⟨areaIndex (1,2,7),true,(127549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[204, 23, 247, 0, 274, 29, 194],⟨areaIndex (0,6,7),true,(110863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[205, 24, 248, 1, 273, 17, 265],⟨areaIndex (0,7,8),true,(82841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[203, 230, 6, 2, 247, 33, 218],⟨areaIndex (4,5,7),true,(53637/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[201, 13, 237, 26, 281, 280, 279],⟨areaIndex (0,1,7),true,(108737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[202, 14, 238, 27, 163, 229],⟨areaIndex (3,5,7),false,(640597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[203, 15, 239, 28, 237, 26, 223],⟨areaIndex (5,6,7),true,(28459/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(28459/250000)⟩, ⟨areaIndex (3,5,7),false,(640597/1000000)⟩, ⟨areaIndex (0,1,7),true,(108737/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(53637/500000)⟩, ⟨areaIndex (0,7,8),true,(82841/500000)⟩, ⟨areaIndex (0,6,7),true,(110863/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(127549/1000000)⟩, ⟨areaIndex (1,6,7),true,(72723/500000)⟩, ⟨areaIndex (2,6,8),false,(25827/50000)⟩,
   ⟨areaIndex (2,4,8),false,(301213/500000)⟩, ⟨areaIndex (1,7,8),true,(123391/1000000)⟩, ⟨areaIndex (2,3,8),true,(134531/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[204, 229, 19, 11, 23, 271, 269],⟨areaIndex (0,5,8),true,(404543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[2, 34, 227, 228, 242, 18, 234],⟨areaIndex (2,8,9),true,(123167/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[33, 6, 236],⟨areaIndex (0,2,8),true,(198767/500000)⟩⟩, .regular ⟨.polynomial 39,[271, 8, 16],⟨areaIndex (0,4,7),true,(170071/500000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 257, 33],⟨areaIndex (1,2,3),true,(363091/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 15, 239],⟨areaIndex (1,2,8),true,(17197/50000)⟩⟩,
   .regular ⟨.polynomial 55,[259, 31, 18],⟨areaIndex (1,3,9),true,(81591/250000)⟩⟩, .regular ⟨.polynomial 43,[256, 14, 7],⟨areaIndex (1,5,7),true,(176141/500000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 45, 22, 253, 173],⟨areaIndex (1,2,4),true,(165869/500000)⟩⟩, .regular ⟨.polynomial 6,[292, 25, 281, 262, 215],⟨areaIndex (0,3,7),true,(167621/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[255, 234, 46, 241, 186],⟨areaIndex (2,4,5),true,(67817/500000)⟩⟩, .regular ⟨.polynomial 10,[0, 211, 235, 35, 249, 283, 225],⟨areaIndex (2,4,6),true,(146129/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(146129/1000000)⟩, ⟨areaIndex (2,4,5),true,(67817/500000)⟩, ⟨areaIndex (0,3,7),true,(167621/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(165869/500000)⟩, ⟨areaIndex (1,5,7),true,(176141/500000)⟩, ⟨areaIndex (1,3,9),true,(81591/250000)⟩,
   ⟨areaIndex (1,2,8),true,(17197/50000)⟩, ⟨areaIndex (1,2,3),true,(363091/1000000)⟩, ⟨areaIndex (0,4,7),true,(170071/500000)⟩,
   ⟨areaIndex (0,2,8),true,(198767/500000)⟩, ⟨areaIndex (2,8,9),true,(123167/1000000)⟩, ⟨areaIndex (0,5,8),true,(404543/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 14,[7, 280, 257, 292, 3, 212, 218],⟨areaIndex (0,2,6),true,(155751/1000000)⟩⟩, .regular ⟨.polynomial 17,[253, 209, 247, 268, 32, 266, 223],⟨areaIndex (4,7,8),true,(5417/25000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 210, 248, 268, 32, 267, 224],⟨areaIndex (5,7,8),true,(233991/1000000)⟩⟩, .regular ⟨.polynomial 56,[249, 8, 13, 268, 248, 211, 225],⟨areaIndex (7,8,9),true,(98627/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[299, 256, 288, 22, 298, 45, 222],⟨areaIndex (0,2,7),true,(8703/62500)⟩⟩, .regular ⟨.polynomial 20,[248, 0, 286, 46, 288, 257, 232],⟨areaIndex (2,5,7),true,(57431/500000)⟩⟩,
   .regular ⟨.polynomial 21,[290, 252, 247, 1, 288, 258, 221],⟨areaIndex (2,3,7),true,(142603/1000000)⟩⟩, .regular ⟨.polynomial 57,[295, 246, 38, 290, 16, 250, 184],⟨areaIndex (0,4,8),true,(391039/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 244, 265, 269, 275, 258, 229],⟨areaIndex (3,5,6),true,(141961/500000)⟩⟩, .regular ⟨.polynomial 48,[40, 270, 271, 259, 15, 245, 230],⟨areaIndex (5,6,8),true,(93403/500000)⟩⟩,
   .regular ⟨.polynomial 58,[306, 34, 17, 282, 305, 255, 241],⟨areaIndex (1,7,9),true,(3757/40000)⟩⟩, .regular ⟨.polynomial 59,[6, 13, 4],⟨areaIndex (0,2,3),true,(7023/15625)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(7023/15625)⟩, ⟨areaIndex (1,7,9),true,(3757/40000)⟩, ⟨areaIndex (5,6,8),true,(93403/500000)⟩,
   ⟨areaIndex (3,5,6),true,(141961/500000)⟩, ⟨areaIndex (0,4,8),true,(391039/1000000)⟩, ⟨areaIndex (2,3,7),true,(142603/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(57431/500000)⟩, ⟨areaIndex (0,2,7),true,(8703/62500)⟩, ⟨areaIndex (7,8,9),true,(98627/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(233991/1000000)⟩, ⟨areaIndex (4,7,8),true,(5417/25000)⟩, ⟨areaIndex (0,2,6),true,(155751/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 49,[11, 182, 262],⟨areaIndex (0,2,5),true,(68941/200000)⟩⟩, .regular ⟨.polynomial 50,[8, 29, 259],⟨areaIndex (0,2,8),true,(39793/100000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 286, 38],⟨areaIndex (0,3,9),true,(100049/250000)⟩⟩, .regular ⟨.polynomial 30,[33, 280, 8],⟨areaIndex (1,2,3),true,(22697/62500)⟩⟩,
   .regular ⟨.polynomial 32,[268, 262, 14],⟨areaIndex (2,4,8),true,(10067/25000)⟩⟩, .regular ⟨.polynomial 51,[11, 263, 14],⟨areaIndex (2,5,8),true,(441853/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 263, 250],⟨areaIndex (2,5,9),true,(150431/500000)⟩⟩, .regular ⟨.polynomial 34,[260, 257, 17],⟨areaIndex (3,4,7),true,(10067/25000)⟩⟩,
   .support 53 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [3, 40] ⟨areaIndex (4,6,8),true,(49839/250000)⟩, .regular ⟨.polynomial 37,[5],⟨areaIndex (1,2,5),true,(22697/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[251, 272, 192, 21, 30, 274, 37],⟨areaIndex (4,6,7),true,(136417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[179, 269, 39, 18, 8, 276, 260],⟨areaIndex (3,7,9),true,(27931/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(27931/200000)⟩, ⟨areaIndex (4,6,7),true,(136417/1000000)⟩, ⟨areaIndex (1,2,5),true,(22697/62500)⟩,
   ⟨areaIndex (4,6,8),true,(49839/250000)⟩, ⟨areaIndex (3,4,7),true,(10067/25000)⟩, ⟨areaIndex (2,5,9),true,(150431/500000)⟩,
   ⟨areaIndex (2,5,8),true,(441853/1000000)⟩, ⟨areaIndex (2,4,8),true,(10067/25000)⟩, ⟨areaIndex (1,2,3),true,(22697/62500)⟩,
   ⟨areaIndex (0,3,9),true,(100049/250000)⟩, ⟨areaIndex (0,2,8),true,(39793/100000)⟩, ⟨areaIndex (0,2,5),true,(68941/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[251, 265, 16, 306, 12, 281],⟨areaIndex (2,3,8),true,(673/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[251, 264, 36, 307, 39, 290, 29],⟨areaIndex (1,7,8),true,(24691/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[252, 265, 37, 308, 314, 242, 27],⟨areaIndex (2,4,8),false,(301211/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,2,8, true⟩,[242, 6, 300, 307, 183, 0],⟨areaIndex (2,6,8),false,(516539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[242, 18, 301, 198, 42, 32, 2],⟨areaIndex (1,6,7),true,(145539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[252, 25, 301, 45, 325, 35, 297],⟨areaIndex (1,2,7),true,(31917/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[252, 23, 295, 0, 322, 29, 242],⟨areaIndex (0,6,7),true,(11091/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[253, 24, 296, 1, 321, 17, 313],⟨areaIndex (0,7,8),true,(33171/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[251, 278, 6, 2, 295, 33, 266],⟨areaIndex (4,5,7),true,(13411/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[249, 13, 285, 26, 329, 328, 327],⟨areaIndex (0,1,7),true,(108739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[250, 14, 286, 27, 211, 277],⟨areaIndex (3,5,7),false,(25621/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[251, 15, 287, 28, 285, 26, 271],⟨areaIndex (5,6,7),true,(113847/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(113847/1000000)⟩, ⟨areaIndex (3,5,7),false,(25621/40000)⟩, ⟨areaIndex (0,1,7),true,(108739/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(13411/125000)⟩, ⟨areaIndex (0,7,8),true,(33171/200000)⟩, ⟨areaIndex (0,6,7),true,(11091/100000)⟩,
   ⟨areaIndex (1,2,7),true,(31917/250000)⟩, ⟨areaIndex (1,6,7),true,(145539/1000000)⟩, ⟨areaIndex (2,6,8),false,(516539/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(301211/500000)⟩, ⟨areaIndex (1,7,8),true,(24691/200000)⟩, ⟨areaIndex (2,3,8),true,(673/5000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[252, 277, 19, 11, 23, 319, 317],⟨areaIndex (0,5,8),true,(202319/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[2, 34, 275, 276, 290, 18, 282],⟨areaIndex (2,8,9),true,(6159/50000)⟩⟩,
   .regular ⟨.polynomial 54,[33, 6, 284],⟨areaIndex (0,2,8),true,(398103/1000000)⟩⟩, .regular ⟨.polynomial 39,[319, 8, 16],⟨areaIndex (0,4,7),true,(340327/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 305, 33],⟨areaIndex (1,2,3),true,(363271/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 15, 287],⟨areaIndex (1,2,8),true,(344123/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[307, 31, 18],⟨areaIndex (1,3,9),true,(16329/50000)⟩⟩, .regular ⟨.polynomial 43,[304, 14, 7],⟨areaIndex (1,5,7),true,(176193/500000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 45, 22, 301, 221],⟨areaIndex (1,2,4),true,(332193/1000000)⟩⟩, .regular ⟨.polynomial 6,[340, 25, 329, 310, 263],⟨areaIndex (0,3,7),true,(41911/250000)⟩⟩,
   .regular ⟨.polynomial 46,[303, 282, 46, 289, 234],⟨areaIndex (2,4,5),true,(135669/1000000)⟩⟩, .regular ⟨.polynomial 10,[0, 259, 283, 35, 297, 331, 273],⟨areaIndex (2,4,6),true,(146199/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(146199/1000000)⟩, ⟨areaIndex (2,4,5),true,(135669/1000000)⟩, ⟨areaIndex (0,3,7),true,(41911/250000)⟩,
   ⟨areaIndex (1,2,4),true,(332193/1000000)⟩, ⟨areaIndex (1,5,7),true,(176193/500000)⟩, ⟨areaIndex (1,3,9),true,(16329/50000)⟩,
   ⟨areaIndex (1,2,8),true,(344123/1000000)⟩, ⟨areaIndex (1,2,3),true,(363271/1000000)⟩, ⟨areaIndex (0,4,7),true,(340327/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(398103/1000000)⟩, ⟨areaIndex (2,8,9),true,(6159/50000)⟩, ⟨areaIndex (0,5,8),true,(202319/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 14,[7, 328, 305, 340, 3, 260, 266],⟨areaIndex (0,2,6),true,(19479/125000)⟩⟩, .regular ⟨.polynomial 17,[301, 257, 295, 316, 32, 314, 271],⟨areaIndex (4,7,8),true,(108349/500000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 258, 296, 316, 32, 315, 272],⟨areaIndex (5,7,8),true,(117023/500000)⟩⟩, .regular ⟨.polynomial 56,[297, 8, 13, 316, 296, 259, 273],⟨areaIndex (7,8,9),true,(98667/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[347, 304, 336, 22, 346, 45, 270],⟨areaIndex (0,2,7),true,(34837/250000)⟩⟩, .regular ⟨.polynomial 20,[296, 0, 334, 46, 336, 305, 280],⟨areaIndex (2,5,7),true,(114881/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[338, 300, 295, 1, 336, 306, 269],⟨areaIndex (2,3,7),true,(71309/500000)⟩⟩, .regular ⟨.polynomial 57,[343, 294, 38, 338, 16, 298, 232],⟨areaIndex (0,4,8),true,(391173/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 292, 313, 317, 323, 306, 277],⟨areaIndex (3,5,6),true,(283951/1000000)⟩⟩, .regular ⟨.polynomial 48,[40, 318, 319, 307, 15, 293, 278],⟨areaIndex (5,6,8),true,(186851/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[354, 34, 17, 330, 353, 303, 289],⟨areaIndex (1,7,9),true,(93959/1000000)⟩⟩, .regular ⟨.polynomial 59,[6, 13, 4],⟨areaIndex (0,2,3),true,(44961/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(44961/100000)⟩, ⟨areaIndex (1,7,9),true,(93959/1000000)⟩, ⟨areaIndex (5,6,8),true,(186851/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(283951/1000000)⟩, ⟨areaIndex (0,4,8),true,(391173/1000000)⟩, ⟨areaIndex (2,3,7),true,(71309/500000)⟩,
   ⟨areaIndex (2,5,7),true,(114881/1000000)⟩, ⟨areaIndex (0,2,7),true,(34837/250000)⟩, ⟨areaIndex (7,8,9),true,(98667/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(117023/500000)⟩, ⟨areaIndex (4,7,8),true,(108349/500000)⟩, ⟨areaIndex (0,2,6),true,(19479/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 49,[11, 230, 310],⟨areaIndex (0,2,5),true,(172393/500000)⟩⟩, .regular ⟨.polynomial 50,[8, 29, 307],⟨areaIndex (0,2,8),true,(398203/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 334, 38],⟨areaIndex (0,3,9),true,(400299/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 328, 8],⟨areaIndex (1,2,3),true,(181643/500000)⟩⟩,
   .regular ⟨.polynomial 32,[316, 310, 14],⟨areaIndex (2,4,8),true,(201349/500000)⟩⟩, .regular ⟨.polynomial 51,[11, 311, 14],⟨areaIndex (2,5,8),true,(441927/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 311, 298],⟨areaIndex (2,5,9),true,(300881/1000000)⟩⟩, .regular ⟨.polynomial 34,[308, 305, 17],⟨areaIndex (3,4,7),true,(201349/500000)⟩⟩,
   .support 53 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [3, 40] ⟨areaIndex (4,6,8),true,(39873/200000)⟩, .regular ⟨.polynomial 37,[5],⟨areaIndex (1,2,5),true,(181643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[299, 320, 240, 21, 30, 322, 37],⟨areaIndex (4,6,7),true,(34113/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[227, 317, 39, 18, 8, 324, 308],⟨areaIndex (3,7,9),true,(139671/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(139671/1000000)⟩, ⟨areaIndex (4,6,7),true,(34113/250000)⟩, ⟨areaIndex (1,2,5),true,(181643/500000)⟩,
   ⟨areaIndex (4,6,8),true,(39873/200000)⟩, ⟨areaIndex (3,4,7),true,(201349/500000)⟩, ⟨areaIndex (2,5,9),true,(300881/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(441927/1000000)⟩, ⟨areaIndex (2,4,8),true,(201349/500000)⟩, ⟨areaIndex (1,2,3),true,(181643/500000)⟩,
   ⟨areaIndex (0,3,9),true,(400299/1000000)⟩, ⟨areaIndex (0,2,8),true,(398203/1000000)⟩, ⟨areaIndex (0,2,5),true,(172393/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[299, 313, 16, 354, 12, 329],⟨areaIndex (2,3,8),true,(134617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[299, 312, 36, 355, 39, 338, 29],⟨areaIndex (1,7,8),true,(61733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[300, 313, 37, 356, 362, 290, 27],⟨areaIndex (2,4,8),false,(301209/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[301, 314, 38, 357, 14, 252],⟨areaIndex (2,5,8),false,(33397/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,2,8, true⟩,[291, 7, 349, 356, 232, 1],⟨areaIndex (2,6,8),false,(258269/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[291, 19, 350, 247, 43, 33, 3],⟨areaIndex (1,6,7),true,(145557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[301, 26, 350, 46, 374, 36, 346],⟨areaIndex (1,2,7),true,(127693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[301, 24, 344, 0, 371, 30, 291],⟨areaIndex (0,6,7),true,(55463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[302, 25, 345, 1, 370, 18, 362],⟨areaIndex (0,7,8),true,(33181/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[300, 327, 7, 2, 344, 34, 315],⟨areaIndex (4,5,7),true,(53649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[298, 14, 334, 27, 259, 325],⟨areaIndex (3,5,7),false,(640507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[299, 15, 335, 28, 333, 26, 319],⟨areaIndex (5,6,7),true,(2277/20000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(2277/20000)⟩, ⟨areaIndex (3,5,7),false,(640507/1000000)⟩, ⟨areaIndex (4,5,7),true,(53649/500000)⟩,
   ⟨areaIndex (0,7,8),true,(33181/200000)⟩, ⟨areaIndex (0,6,7),true,(55463/500000)⟩, ⟨areaIndex (1,2,7),true,(127693/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(145557/1000000)⟩, ⟨areaIndex (2,6,8),false,(258269/500000)⟩, ⟨areaIndex (2,5,8),false,(33397/50000)⟩,
   ⟨areaIndex (2,4,8),false,(301209/500000)⟩, ⟨areaIndex (1,7,8),true,(61733/500000)⟩, ⟨areaIndex (2,3,8),true,(134617/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[300, 325, 19, 11, 23, 367, 365],⟨areaIndex (0,5,8),true,(20233/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[9, 34, 331, 31, 315, 366, 300],⟨areaIndex (0,4,7),false,(261119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 35, 324, 325, 339, 19, 331],⟨areaIndex (2,8,9),true,(123183/1000000)⟩⟩, .regular ⟨.polynomial 39,[367, 7, 16],⟨areaIndex (0,4,7),true,(170189/500000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 353, 33],⟨areaIndex (1,2,3),true,(363311/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 15, 335],⟨areaIndex (1,2,8),true,(344159/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[355, 31, 18],⟨areaIndex (1,3,9),true,(32663/100000)⟩⟩, .regular ⟨.polynomial 43,[352, 13, 7],⟨areaIndex (1,5,7),true,(352407/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 45, 22, 349, 269],⟨areaIndex (1,2,4),true,(66463/200000)⟩⟩, .regular ⟨.polynomial 6,[388, 25, 377, 358, 311],⟨areaIndex (0,3,7),true,(5239/31250)⟩⟩,
   .regular ⟨.polynomial 46,[351, 330, 46, 337, 282],⟨areaIndex (2,4,5),true,(135681/1000000)⟩⟩, .regular ⟨.polynomial 10,[0, 307, 331, 35, 345, 379, 321],⟨areaIndex (2,4,6),true,(18277/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(18277/125000)⟩, ⟨areaIndex (2,4,5),true,(135681/1000000)⟩, ⟨areaIndex (0,3,7),true,(5239/31250)⟩,
   ⟨areaIndex (1,2,4),true,(66463/200000)⟩, ⟨areaIndex (1,5,7),true,(352407/1000000)⟩, ⟨areaIndex (1,3,9),true,(32663/100000)⟩,
   ⟨areaIndex (1,2,8),true,(344159/1000000)⟩, ⟨areaIndex (1,2,3),true,(363311/1000000)⟩, ⟨areaIndex (0,4,7),true,(170189/500000)⟩,
   ⟨areaIndex (2,8,9),true,(123183/1000000)⟩, ⟨areaIndex (0,4,7),false,(261119/500000)⟩, ⟨areaIndex (0,5,8),true,(20233/50000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 14,[7, 376, 353, 388, 3, 308, 314],⟨areaIndex (0,2,6),true,(155853/1000000)⟩⟩, .regular ⟨.polynomial 17,[349, 305, 343, 364, 32, 362, 319],⟨areaIndex (4,7,8),true,(216701/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 306, 344, 364, 32, 363, 320],⟨areaIndex (5,7,8),true,(234063/1000000)⟩⟩, .regular ⟨.polynomial 56,[345, 8, 12, 364, 344, 307, 321],⟨areaIndex (7,8,9),true,(24669/250000)⟩⟩,
   .regular ⟨.polynomial 47,[395, 352, 384, 21, 394, 45, 318],⟨areaIndex (0,2,7),true,(139369/1000000)⟩⟩, .regular ⟨.polynomial 20,[344, 0, 382, 46, 384, 353, 328],⟨areaIndex (2,5,7),true,(22977/200000)⟩⟩,
   .regular ⟨.polynomial 21,[386, 348, 343, 1, 384, 354, 317],⟨areaIndex (2,3,7),true,(142621/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 339, 360, 364, 370, 353, 324],⟨areaIndex (3,5,6),true,(141979/500000)⟩⟩,
   .regular ⟨.polynomial 58,[400, 32, 15, 376, 399, 349, 335],⟨areaIndex (1,7,9),true,(93967/1000000)⟩⟩, .regular ⟨.polynomial 50,[4, 24, 351],⟨areaIndex (0,2,8),true,(199137/500000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 378, 34],⟨areaIndex (0,3,9),true,(400319/1000000)⟩⟩, .regular ⟨.polynomial 30,[28, 372, 4],⟨areaIndex (1,2,3),true,(181657/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(181657/500000)⟩, ⟨areaIndex (0,3,9),true,(400319/1000000)⟩, ⟨areaIndex (0,2,8),true,(199137/500000)⟩,
   ⟨areaIndex (1,7,9),true,(93967/1000000)⟩, ⟨areaIndex (3,5,6),true,(141979/500000)⟩, ⟨areaIndex (2,3,7),true,(142621/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(22977/200000)⟩, ⟨areaIndex (0,2,7),true,(139369/1000000)⟩, ⟨areaIndex (7,8,9),true,(24669/250000)⟩,
   ⟨areaIndex (5,7,8),true,(234063/1000000)⟩, ⟨areaIndex (4,7,8),true,(216701/1000000)⟩, ⟨areaIndex (0,2,6),true,(155853/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 52,[6, 353, 340],⟨areaIndex (2,5,9),true,(60177/200000)⟩⟩, .regular ⟨.polynomial 34,[350, 347, 11],⟨areaIndex (3,4,7),true,(402701/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[2],⟨areaIndex (1,2,5),true,(181657/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[340, 361, 281, 14, 23, 363, 29],⟨areaIndex (4,6,7),true,(136463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[268, 358, 31, 11, 5, 365, 349],⟨areaIndex (3,7,9),true,(69837/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[339, 352, 28, 395, 79, 378, 21],⟨areaIndex (1,7,8),true,(123469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[337, 14, 386, 33, 410, 24, 382],⟨areaIndex (1,2,7),true,(63849/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[337, 12, 380, 0, 407, 18, 327],⟨areaIndex (0,6,7),true,(11093/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[338, 13, 381, 1, 406, 10, 398],⟨areaIndex (0,7,8),true,(82959/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[336, 363, 3, 2, 380, 22, 351],⟨areaIndex (4,5,7),true,(107301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[334, 8, 370, 15, 295, 361],⟨areaIndex (3,5,7),false,(80063/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[335, 9, 371, 16, 369, 15, 355],⟨areaIndex (5,6,7),true,(113851/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(113851/1000000)⟩, ⟨areaIndex (3,5,7),false,(80063/125000)⟩, ⟨areaIndex (4,5,7),true,(107301/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(82959/500000)⟩, ⟨areaIndex (0,6,7),true,(11093/100000)⟩, ⟨areaIndex (1,2,7),true,(63849/500000)⟩,
   ⟨areaIndex (1,7,8),true,(123469/1000000)⟩, ⟨areaIndex (3,7,9),true,(69837/500000)⟩, ⟨areaIndex (4,6,7),true,(136463/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(181657/500000)⟩, ⟨areaIndex (3,4,7),true,(402701/1000000)⟩, ⟨areaIndex (2,5,9),true,(60177/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[1, 21, 358, 359, 373, 11, 365],⟨areaIndex (2,8,9),true,(7699/62500)⟩⟩, .regular ⟨.polynomial 39,[401, 5, 9],⟨areaIndex (0,4,7),true,(340393/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 387, 19],⟨areaIndex (1,2,3),true,(363319/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 9, 369],⟨areaIndex (1,2,8),true,(344167/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[389, 19, 11],⟨areaIndex (1,3,9),true,(326641/1000000)⟩⟩, .regular ⟨.polynomial 44,[2, 30, 14, 382, 302],⟨areaIndex (1,2,4),true,(332343/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[421, 16, 410, 391, 344],⟨areaIndex (0,3,7),true,(167649/1000000)⟩⟩, .regular ⟨.polynomial 46,[384, 363, 31, 370, 315],⟨areaIndex (2,4,5),true,(135683/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 408, 385, 420, 2, 340, 346],⟨areaIndex (0,2,6),true,(77929/500000)⟩⟩, .regular ⟨.polynomial 56,[375, 4, 8, 394, 374, 337, 351],⟨areaIndex (7,8,9),true,(49339/500000)⟩⟩,
   .regular ⟨.polynomial 47,[425, 382, 414, 15, 424, 27, 348],⟨areaIndex (0,2,7),true,(69687/500000)⟩⟩, .regular ⟨.polynomial 21,[415, 377, 372, 0, 413, 383, 346],⟨areaIndex (2,3,7),true,(71311/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(71311/500000)⟩, ⟨areaIndex (0,2,7),true,(69687/500000)⟩, ⟨areaIndex (7,8,9),true,(49339/500000)⟩,
   ⟨areaIndex (0,2,6),true,(77929/500000)⟩, ⟨areaIndex (2,4,5),true,(135683/1000000)⟩, ⟨areaIndex (0,3,7),true,(167649/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(332343/1000000)⟩, ⟨areaIndex (1,3,9),true,(326641/1000000)⟩, ⟨areaIndex (1,2,8),true,(344167/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(363319/1000000)⟩, ⟨areaIndex (0,4,7),true,(340393/1000000)⟩, ⟨areaIndex (2,8,9),true,(7699/62500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 50,[1, 15, 378],⟨areaIndex (0,2,8),true,(99573/250000)⟩⟩, .regular ⟨.polynomial 28,[6, 405, 20],⟨areaIndex (0,3,9),true,(400323/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 399, 2],⟨areaIndex (1,2,3),true,(9083/25000)⟩⟩, .regular ⟨.polynomial 37,[0],⟨areaIndex (1,2,5),true,(9083/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[365, 386, 306, 7, 14, 388, 18],⟨areaIndex (4,6,7),true,(136467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[293, 383, 20, 6, 3, 390, 374],⟨areaIndex (3,7,9),true,(5587/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[361, 8, 410, 21, 434, 14, 406],⟨areaIndex (1,2,7),true,(127699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[361, 7, 404, 0, 429, 6, 421],⟨areaIndex (0,7,8),true,(165921/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[13, 412, 2],⟨areaIndex (0,3,9),true,(100081/250000)⟩⟩, .regular ⟨.polynomial 40,[2, 406, 9],⟨areaIndex (1,2,3),true,(363321/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 28, 388],⟨areaIndex (1,2,8),true,(43021/125000)⟩⟩, .regular ⟨.polynomial 44,[1, 15, 7, 400, 320],⟨areaIndex (1,2,4),true,(332349/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(332349/1000000)⟩, ⟨areaIndex (1,2,8),true,(43021/125000)⟩, ⟨areaIndex (1,2,3),true,(363321/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(100081/250000)⟩, ⟨areaIndex (0,7,8),true,(165921/1000000)⟩, ⟨areaIndex (1,2,7),true,(127699/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(5587/40000)⟩, ⟨areaIndex (4,6,7),true,(136467/1000000)⟩, ⟨areaIndex (1,2,5),true,(9083/25000)⟩,
   ⟨areaIndex (1,2,3),true,(9083/25000)⟩, ⟨areaIndex (0,3,9),true,(400323/1000000)⟩, ⟨areaIndex (0,2,8),true,(99573/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 14,[2, 424, 401, 436, 0, 356, 362],⟨areaIndex (0,2,6),true,(155859/1000000)⟩⟩, .regular ⟨.polynomial 47,[440, 397, 429, 6, 439, 13, 363],⟨areaIndex (0,2,7),true,(223/1600)⟩⟩,
   .support 61 ⟨areaIndex (1,2,8), areaIndex (2,6,8), areaIndex (1,2,6), (1023/1000)⟩ [3, 69] ⟨areaIndex (1,2,6),true,(170389/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,0,5, false⟩,[303, 393, 7, 1, 376, 361],⟨areaIndex (0,5,7),false,(133669/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 6,3,9, true⟩,[62, 11, 32, 428, 7, 388, 10],⟨areaIndex (3,6,9),true,(11869/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[371, 17, 414, 10, 441, 4, 361],⟨areaIndex (0,6,7),true,(110931/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[2, 0, 30],⟨areaIndex (0,5,6),false,(154947/500000)⟩⟩, .regular ⟨.polynomial 63,[431, 423, 429, 1, 65],⟨areaIndex (0,6,9),true,(163977/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(163977/1000000)⟩, ⟨areaIndex (0,5,6),false,(154947/500000)⟩, ⟨areaIndex (0,6,7),true,(110931/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(11869/50000)⟩, ⟨areaIndex (0,5,7),false,(133669/250000)⟩, ⟨areaIndex (1,2,6),true,(170389/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(223/1600)⟩, ⟨areaIndex (0,2,6),true,(155859/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(155859/1000000)⟩, ⟨areaIndex (0,3,6),true,(30291/250000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(47977/500000)⟩, ⟨areaIndex (0,5,6),false,(154947/500000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(163977/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(363321/1000000)⟩, ⟨areaIndex (1,2,4),false,(46447/80000)⟩, ⟨areaIndex (1,2,6),true,(170389/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(43021/125000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(123469/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(71311/500000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(36121/125000)⟩, ⟨areaIndex (3,6,9),true,(11869/50000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhllStage0
