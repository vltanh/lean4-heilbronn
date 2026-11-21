module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLHHLLm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhllmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((80091/500000),(1017907/4000000)), ((55369/500000),(49469/200000)), ((554719/1000000),(1382651/2000000)), ((634681/1000000),(907/1000)), ((55369/500000),(140249/500000)), ((427091/500000),(1)), ((101869/500000),(83513/250000)), ((382271/1000000),(57077/100000)), ((10229/20000),(135827/200000)), ((126591/500000),(223441/500000)), ((352143/500000),(8767/10000)), ((127929/200000),(166669/200000)), ((826369/1000000),(1)), ((80091/500000),(680741/2000000))]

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
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (1,4,6) false,
   Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (0,2,6) true, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,3,6) true, Bracket.fact (0,6,7) false, Bracket.fact (0,6,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,5,6) false, Bracket.fact (1,6,7) false,
   Bracket.fact (1,6,8) false, Bracket.fact (1,7,9) false, Bracket.fact (2,4,6) true,
   Bracket.fact (2,4,8) false, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) true, Bracket.fact (4,6,9) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (6,7,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (0,6,8) false, Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,6),false,(270336962999/500000000000)⟩, ⟨areaIndex (2,3,8),false,(138072680909/500000000000)⟩, ⟨areaIndex (2,3,6),false,(123684801373/200000000000)⟩,
   ⟨areaIndex (2,3,5),false,(948411133/1000000000)⟩, ⟨areaIndex (2,3,4),false,(847971767/1000000000)⟩, ⟨areaIndex (1,3,5),false,(494850683/500000000)⟩,
   ⟨areaIndex (1,3,4),false,(444631/500000)⟩, ⟨areaIndex (1,2,8),false,(7741275043/16000000000)⟩, ⟨areaIndex (1,2,5),false,(46447/80000)⟩,
   ⟨areaIndex (1,2,4),false,(46447/80000)⟩, ⟨areaIndex (1,2,3),false,(42127429/80000000)⟩, ⟨areaIndex (0,4,9),false,(419909/500000)⟩,
   ⟨areaIndex (0,3,5),false,(419909/500000)⟩, ⟨areaIndex (0,3,4),false,(393636464869/500000000000)⟩, ⟨areaIndex (0,2,5),false,(580587598759/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(125103665879/200000000000)⟩, ⟨areaIndex (0,2,3),false,(5644661696543/8000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,6,8),true,(16260407157/100000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(906547050517/2000000000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(55369/500000)⟩,
   ⟨areaIndex (2,3,6),true,(155135582689/500000000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(548523769787/1000000000000)⟩, ⟨areaIndex (1,5,7),true,(2882170389/10000000000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(55369/500000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(159977905031/200000000000)⟩,
   ⟨areaIndex (1,3,4),true,(722585229/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(153687/500000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(844728023403/2000000000000)⟩,
   ⟨areaIndex (0,4,7),true,(163664289199/500000000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(66184719579/500000000000)⟩, ⟨areaIndex (0,2,8),true,(378781175949/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(1034056320771/8000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(1766944632233/4000000000000)⟩, ⟨areaIndex (0,2,3),true,(423395610781/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(82954356873/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(55369/500000)⟩, ⟨areaIndex (0,1,3),true,(106363535131/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,6) true false
      [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((1),[]), ((1),[3, 6])] (270336962999/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (138072680909/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,6) true false
      [((1),[7]), ((-1),[2, 7]), ((-1),[3, 6]), ((1),[2, 3])] (123684801373/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (948411133/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (847971767/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (419909/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (393636464869/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (125103665879/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (4,6,8) true true
      [((-1),[6, 11]), ((1),[6]), ((1),[4, 11]), ((1),[7, 10]), ((-1),[4, 7]), ((-1),[10])] (16260407157/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (906547050517/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (55369/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,6) true true
      [((-1),[7]), ((1),[2, 7]), ((1),[3, 6]), ((-1),[2, 3])] (155135582689/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (548523769787/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (2882170389/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (55369/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (159977905031/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (722585229/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (153687/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (844728023403/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (163664289199/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (66184719579/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (378781175949/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (1034056320771/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1766944632233/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (423395610781/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (82954356873/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (106363535131/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,6) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,6,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,6⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,6,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,4,6,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,6,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,3,6⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,2,3,5,6⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨6,0,3,4,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,2,3,4,6⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,2,3,5,6⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 3 1 4 5 6

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 2 4 5 6

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 5 1 3 4 6

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 6 1 2 3 4

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 8 1 2 4 6

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 8 1 3 4 6

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 9 2 4 5 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 3 2 4 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 3 2 5 7 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 3 2 6 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 4 0 3 6 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 7 0 3 4 6

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 1 7 0 3 5 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 7 0 3 4 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 7 4 5 6 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 8 1 3 7 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 3 4 1 2 7 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 3 7 0 1 2 4

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 3 8 2 5 6 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 4 6 0 1 3 5

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 6 8 0 1 3 5

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 7 9 0 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,2,3,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,4,6,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,5,6,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,2,4,6)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,2,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (1,3,5,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,4,6,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,5,6,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,7,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,5,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,6,7,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (3,4,6,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (3,4,7,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (3,5,6,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (3,5,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def terms52 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,6,8)]), ((1),[(3,6,8)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation55 : Relation := .fan (0,2,8) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (0,3,5) 6

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (0,3,5) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,4,7) 6

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (0,4,8) 6

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (0,5,8) 6

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (1,2,5) 6

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,2,8) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,3,5) 6

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (1,4,7) 6

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (1,5,7) 6

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (2,3,6) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (2,4,8) 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (2,6,8) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (3,4,7) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (3,5,6) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨3,1,5,6,8⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨4,2,5,6,8⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨6,0,3,5,8⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨8,0,3,5,6⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨8,3,5,6,7⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 0 3 4 5 6 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 0 8 1 3 5 6

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 0 8 2 4 5 6

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 1 2 0 5 6 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 1 7 0 3 5 6

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 2 7 0 4 5 8

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 2 7 3 5 6 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 2 8 0 1 3 7

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 2 8 1 3 6 7

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 3 5 0 1 4 6

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .affine (0,3,5,6)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (1,2,5,6)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (1,3,5,6)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (1,4,6,7)

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (2,3,6,7)

def clause95 : Clause := [(relation95.index facts true).getD []]

def terms96 : SignedPoly := [((-1),[(2,6,8),(1,2,8)]), ((1023/1000),[(2,6,8)]), ((-1023/1000),[(1,6,8)])]

def clause96 : Clause := [(terms96.index facts).getD []]

theorem clause96_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause96).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms96 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 6) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms96,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms97 : SignedPoly := [((1),[(2,6,8),(2,4,8)]), ((1023/1000),[(2,6,8)]), ((1023/1000),[(2,4,6)])]

def clause97 : Clause := [(terms97.index facts).getD []]

theorem clause97_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause97).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms97 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 6) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms97,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms98 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause98 : Clause := [(terms98.index facts).getD []]

theorem clause98_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause98).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms98 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms98,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation99 : Relation := .fan (1,2,3) 7

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .fan (1,2,4) 6

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .fan (1,3,4) 6

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .fan (1,4,8) 6

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .fan (1,5,8) 6

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .fan (2,3,4) 8

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .fan (2,5,8) 7

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .plucker ⟨0,3,5,6,8⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨1,0,2,3,6⟩

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .plucker ⟨1,0,2,6,8⟩

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .plucker ⟨4,5,6,7,8⟩

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .plucker ⟨6,0,1,2,8⟩

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .plucker ⟨6,0,1,3,4⟩

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .plucker ⟨6,0,1,3,5⟩

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .plucker ⟨6,0,1,4,5⟩

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .plucker ⟨6,0,1,5,8⟩

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .plucker ⟨6,0,1,7,8⟩

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .plucker ⟨6,0,2,4,5⟩

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .plucker ⟨6,0,4,5,7⟩

def clause123 : Clause := [(relation123.index facts false).getD []]

def relation124 : Relation := .plucker ⟨6,1,3,4,5⟩

def clause124 : Clause := [(relation124.index facts false).getD []]

def relation125 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause125 : Clause := [(relation125.index facts false).getD []]

def relation126 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .plucker ⟨7,2,4,6,8⟩

def clause127 : Clause := [(relation127.index facts false).getD []]

def relation128 : Relation := .plucker ⟨8,0,1,2,6⟩

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .plucker ⟨8,0,1,3,6⟩

def clause129 : Clause := [(relation129.index facts true).getD []]

def relation130 : Relation := .plucker ⟨8,0,1,5,6⟩

def clause130 : Clause := [(relation130.index facts false).getD []]

def relation131 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause131 : Clause := [(relation131.index facts false).getD []]

def relation132 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause132 : Clause := [(relation132.index facts false).getD []]

def relation133 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause133 : Clause := [(relation133.index facts false).getD []]

def relation134 : Relation := .plucker ⟨8,0,3,4,6⟩

def clause134 : Clause := [(relation134.index facts true).getD []]

def relation135 : Relation := .plucker ⟨8,1,2,5,7⟩

def clause135 : Clause := [(relation135.index facts true).getD []]

def relation136 : Relation := .plucker ⟨8,1,3,4,6⟩

def clause136 : Clause := [(relation136.index facts true).getD []]

def relation137 : Relation := .plucker ⟨8,2,4,5,6⟩

def clause137 : Clause := [(relation137.index facts true).getD []]

def relation138 : Relation := .plucker ⟨8,3,4,5,6⟩

def clause138 : Clause := [(relation138.index facts true).getD []]

def relation139 : Relation := .plucker ⟨8,4,5,6,7⟩

def clause139 : Clause := [(relation139.index facts false).getD []]

def relation140 : Relation := .six 0 1 2 6 7 8

def clause140 : Clause := [(relation140.index facts true).getD []]

def relation141 : Relation := .six 0 3 2 4 5 8

def clause141 : Clause := [(relation141.index facts false).getD []]

def relation142 : Relation := .six 0 3 2 4 6 8

def clause142 : Clause := [(relation142.index facts false).getD []]

def relation143 : Relation := .six 0 3 2 5 7 8

def clause143 : Clause := [(relation143.index facts true).getD []]

def relation144 : Relation := .six 0 4 2 5 6 8

def clause144 : Clause := [(relation144.index facts true).getD []]

def relation145 : Relation := .six 0 6 1 2 3 7

def clause145 : Clause := [(relation145.index facts false).getD []]

def relation146 : Relation := .six 0 6 1 2 4 8

def clause146 : Clause := [(relation146.index facts true).getD []]

def relation147 : Relation := .six 0 8 1 4 5 6

def clause147 : Clause := [(relation147.index facts false).getD []]

def relation148 : Relation := .six 1 2 0 4 6 8

def clause148 : Clause := [(relation148.index facts true).getD []]

def relation149 : Relation := .six 1 3 0 4 6 8

def clause149 : Clause := [(relation149.index facts true).getD []]

def relation150 : Relation := .six 1 3 2 4 5 8

def clause150 : Clause := [(relation150.index facts false).getD []]

def relation151 : Relation := .six 1 3 2 4 6 8

def clause151 : Clause := [(relation151.index facts false).getD []]

def relation152 : Relation := .six 1 3 2 5 6 8

def clause152 : Clause := [(relation152.index facts false).getD []]

def relation153 : Relation := .six 1 6 0 2 3 8

def clause153 : Clause := [(relation153.index facts true).getD []]

def relation154 : Relation := .six 1 7 0 2 3 4

def clause154 : Clause := [(relation154.index facts true).getD []]

def relation155 : Relation := .six 1 7 0 2 3 8

def clause155 : Clause := [(relation155.index facts true).getD []]

def relation156 : Relation := .six 1 7 0 4 6 8

def clause156 : Clause := [(relation156.index facts true).getD []]

def relation157 : Relation := .six 2 3 0 4 6 8

def clause157 : Clause := [(relation157.index facts true).getD []]

def relation158 : Relation := .six 2 4 0 1 6 8

def clause158 : Clause := [(relation158.index facts true).getD []]

def relation159 : Relation := .six 2 6 3 4 5 8

def clause159 : Clause := [(relation159.index facts false).getD []]

def relation160 : Relation := .six 2 7 0 1 6 8

def clause160 : Clause := [(relation160.index facts true).getD []]

def relation161 : Relation := .six 2 7 3 4 5 6

def clause161 : Clause := [(relation161.index facts false).getD []]

def relation162 : Relation := .six 2 7 3 4 6 8

def clause162 : Clause := [(relation162.index facts true).getD []]

def relation163 : Relation := .six 2 8 0 1 3 6

def clause163 : Clause := [(relation163.index facts false).getD []]

def relation164 : Relation := .six 2 8 1 3 4 6

def clause164 : Clause := [(relation164.index facts true).getD []]

def relation165 : Relation := .six 3 7 0 1 2 6

def clause165 : Clause := [(relation165.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148, clause149, clause150, clause151, clause152, clause153, clause154, clause155, clause156, clause157, clause158, clause159, clause160, clause161, clause162, clause163, clause164, clause165]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   clause96_holds S hs,
   clause97_holds S hs,
   clause98_holds S hs,
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation139 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation140 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation141 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation142 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation143 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation144 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation145 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation146 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation147 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation148 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation149 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation150 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation151 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation152 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation153 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation154 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation155 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation156 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation157 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation158 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation159 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation160 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation161 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation162 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation163 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation164 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation165 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 60, 25],⟨areaIndex (0,4,8),false,(601273/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 46, 26],⟨areaIndex (1,4,8),false,(351631/500000)⟩⟩,
   .regular ⟨.polynomial 2,[27, 25, 20],⟨areaIndex (3,4,6),true,(87151/250000)⟩⟩, .regular ⟨.polynomial 2,[3, 28, 26],⟨areaIndex (4,6,8),false,(177337/500000)⟩⟩,
   .regular ⟨.polynomial 3,[66, 58, 64, 62, 3],⟨areaIndex (0,3,6),true,(60863/500000)⟩⟩, .regular ⟨.polynomial 4,[42, 37, 41, 40, 8],⟨areaIndex (2,4,6),true,(2607/25000)⟩⟩,
   .regular ⟨.polynomial 5,[79, 3, 1, 54, 19],⟨areaIndex (1,3,6),true,(205919/1000000)⟩⟩, .regular ⟨.polynomial 6,[69, 30, 2, 32, 7],⟨areaIndex (0,3,8),true,(140311/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[56, 31, 1, 33, 8],⟨areaIndex (1,3,8),true,(159709/1000000)⟩⟩, .regular ⟨.polynomial 8,[46, 32, 45, 34, 9],⟨areaIndex (2,3,8),true,(86371/500000)⟩⟩,
   .regular ⟨.polynomial 9,[82, 7, 72, 52, 16],⟨areaIndex (0,4,6),true,(11599/100000)⟩⟩, .regular ⟨.polynomial 10,[48, 32, 5, 37, 11],⟨areaIndex (2,4,5),true,(13731/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(13731/100000)⟩, ⟨areaIndex (0,4,6),true,(11599/100000)⟩, ⟨areaIndex (2,3,8),true,(86371/500000)⟩,
   ⟨areaIndex (1,3,8),true,(159709/1000000)⟩, ⟨areaIndex (0,3,8),true,(140311/1000000)⟩, ⟨areaIndex (1,3,6),true,(205919/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(2607/25000)⟩, ⟨areaIndex (0,3,6),true,(60863/500000)⟩, ⟨areaIndex (4,6,8),false,(177337/500000)⟩,
   ⟨areaIndex (3,4,6),true,(87151/250000)⟩, ⟨areaIndex (1,4,8),false,(351631/500000)⟩, ⟨areaIndex (0,4,8),false,(601273/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[1, 35, 66, 9, 8],⟨areaIndex (0,3,6),true,(60911/500000)⟩⟩, .regular ⟨.polynomial 12,[46, 36, 42, 38, 14],⟨areaIndex (4,6,8),true,(93961/500000)⟩⟩,
   .regular ⟨.polynomial 13,[45, 37, 43, 38, 15],⟨areaIndex (5,6,8),true,(123307/500000)⟩⟩, .regular ⟨.polynomial 14,[58, 2, 36, 88, 57, 76, 28],⟨areaIndex (1,5,6),true,(62123/500000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 3, 37, 83, 48, 78, 28],⟨areaIndex (2,4,6),true,(17957/125000)⟩⟩, .regular ⟨.polynomial 16,[14, 88, 59, 78, 10, 76, 23],⟨areaIndex (0,5,6),true,(130571/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[70, 7, 55, 88, 69, 5, 24],⟨areaIndex (0,2,6),true,(75539/500000)⟩⟩, .regular ⟨.polynomial 18,[70, 73, 2, 87, 61, 83, 18],⟨areaIndex (1,2,6),true,(145767/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[68, 74, 17, 88, 62, 12, 19],⟨areaIndex (1,3,6),true,(45931/200000)⟩⟩, .regular ⟨.polynomial 20,[9, 74, 41, 84, 55, 76, 32],⟨areaIndex (2,5,7),true,(26679/250000)⟩⟩,
   .regular ⟨.polynomial 21,[56, 13, 50, 70, 55, 68, 32],⟨areaIndex (4,7,8),true,(51273/250000)⟩⟩, .regular ⟨.polynomial 22,[1, 14, 51, 70, 54, 69, 33],⟨areaIndex (5,7,8),true,(253683/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(253683/1000000)⟩, ⟨areaIndex (4,7,8),true,(51273/250000)⟩, ⟨areaIndex (2,5,7),true,(26679/250000)⟩,
   ⟨areaIndex (1,3,6),true,(45931/200000)⟩, ⟨areaIndex (1,2,6),true,(145767/1000000)⟩, ⟨areaIndex (0,2,6),true,(75539/500000)⟩,
   ⟨areaIndex (0,5,6),true,(130571/1000000)⟩, ⟨areaIndex (2,4,6),true,(17957/125000)⟩, ⟨areaIndex (1,5,6),true,(62123/500000)⟩,
   ⟨areaIndex (5,6,8),true,(123307/500000)⟩, ⟨areaIndex (4,6,8),true,(93961/500000)⟩, ⟨areaIndex (0,3,6),true,(60911/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[54, 15, 52, 3, 53, 70, 34],⟨areaIndex (6,7,8),true,(118037/1000000)⟩⟩, .regular ⟨.polynomial 24,[48, 97, 79, 73, 17, 67, 23],⟨areaIndex (0,3,6),true,(64377/500000)⟩⟩,
   .regular ⟨.polynomial 25,[23, 95, 15, 72, 0, 67, 39],⟨areaIndex (1,6,7),true,(100511/1000000)⟩⟩, .regular ⟨.polynomial 26,[51, 96, 83, 73, 19, 67, 39],⟨areaIndex (1,7,8),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[90, 56, 53, 93, 20, 62, 27],⟨areaIndex (2,3,7),true,(37259/250000)⟩⟩, .regular ⟨.polynomial 28,[50, 57, 14, 63, 48, 59, 25],⟨areaIndex (2,5,7),true,(28359/250000)⟩⟩,
   .regular ⟨.polynomial 29,[76, 57, 68, 20, 74, 58, 37],⟨areaIndex (3,7,9),true,(26177/250000)⟩⟩, .regular ⟨.polynomial 30,[81, 56, 59, 79, 3, 68, 38],⟨areaIndex (3,4,7),true,(307699/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[106, 0, 98, 78, 104, 3, 41],⟨areaIndex (0,3,7),true,(18559/125000)⟩⟩, .regular ⟨.polynomial 32,[65, 55, 63, 57, 3, 56, 34],⟨areaIndex (5,6,7),true,(100843/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[107, 55, 95, 76, 105, 31, 39],⟨areaIndex (0,4,6),true,(2949/25000)⟩⟩, .regular ⟨.polynomial 34,[108, 20, 82, 89, 106, 58, 47],⟨areaIndex (1,6,8),true,(2521/15625)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(2521/15625)⟩, ⟨areaIndex (0,4,6),true,(2949/25000)⟩, ⟨areaIndex (5,6,7),true,(100843/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(18559/125000)⟩, ⟨areaIndex (3,4,7),true,(307699/1000000)⟩, ⟨areaIndex (3,7,9),true,(26177/250000)⟩,
   ⟨areaIndex (2,5,7),true,(28359/250000)⟩, ⟨areaIndex (2,3,7),true,(37259/250000)⟩, ⟨areaIndex (1,7,8),true,(105223/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(100511/1000000)⟩, ⟨areaIndex (0,3,6),true,(64377/500000)⟩, ⟨areaIndex (6,7,8),true,(118037/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[98, 53, 62, 89, 95, 5, 48],⟨areaIndex (4,7,9),true,(49373/500000)⟩⟩, .regular ⟨.polynomial 36,[102, 4, 8],⟨areaIndex (0,2,3),true,(85353/200000)⟩⟩,
   .regular ⟨.polynomial 37,[50, 30, 62],⟨areaIndex (0,5,8),false,(606507/1000000)⟩⟩, .regular ⟨.polynomial 38,[4, 93, 25],⟨areaIndex (0,4,8),true,(199441/500000)⟩⟩,
   .regular ⟨.polynomial 39,[22, 94, 25],⟨areaIndex (0,5,8),true,(94037/200000)⟩⟩, .regular ⟨.polynomial 40,[21, 83, 24],⟨areaIndex (1,2,4),true,(382423/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[92, 14, 70],⟨areaIndex (1,2,8),true,(291223/1000000)⟩⟩, .regular ⟨.polynomial 42,[34, 82, 67],⟨areaIndex (1,3,5),true,(50077/62500)⟩⟩,
   .regular ⟨.polynomial 43,[86, 8, 30],⟨areaIndex (1,4,8),true,(221133/500000)⟩⟩, .regular ⟨.polynomial 44,[29, 18, 11],⟨areaIndex (1,5,7),true,(407/1250)⟩⟩,
   .regular ⟨.polynomial 45,[80, 74, 23],⟨areaIndex (2,4,8),true,(97773/250000)⟩⟩, .regular ⟨.polynomial 46,[17, 75, 23],⟨areaIndex (2,5,8),true,(460119/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(460119/1000000)⟩, ⟨areaIndex (2,4,8),true,(97773/250000)⟩, ⟨areaIndex (1,5,7),true,(407/1250)⟩,
   ⟨areaIndex (1,4,8),true,(221133/500000)⟩, ⟨areaIndex (1,3,5),true,(50077/62500)⟩, ⟨areaIndex (1,2,8),true,(291223/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(382423/1000000)⟩, ⟨areaIndex (0,5,8),true,(94037/200000)⟩, ⟨areaIndex (0,4,8),true,(199441/500000)⟩,
   ⟨areaIndex (0,5,8),false,(606507/1000000)⟩, ⟨areaIndex (0,2,3),true,(85353/200000)⟩, ⟨areaIndex (4,7,9),true,(49373/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[78, 76, 23],⟨areaIndex (2,6,8),true,(304037/1000000)⟩⟩, .regular ⟨.polynomial 48,[74, 72, 35],⟨areaIndex (3,4,6),true,(186961/500000)⟩⟩,
   .regular ⟨.polynomial 49,[75, 72, 27],⟨areaIndex (3,4,7),true,(97773/250000)⟩⟩, .regular ⟨.polynomial 50,[75, 74, 36],⟨areaIndex (3,5,6),true,(216307/500000)⟩⟩,
   .regular ⟨.polynomial 51,[76, 74, 28],⟨areaIndex (3,5,7),true,(439683/1000000)⟩⟩, .regular ⟨.polynomial 52,[79],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[70, 25, 21, 119, 113, 42, 80],⟨areaIndex (4,5,7),true,(102323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[69, 87, 37, 36, 112, 89, 0],⟨areaIndex (4,6,7),true,(132961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[70, 88, 38, 37, 16, 9, 75],⟨areaIndex (4,6,8),true,(52259/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[70, 82, 17, 49, 19, 94],⟨areaIndex (2,3,8),true,(1741/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[70, 82, 17, 50, 74, 72],⟨areaIndex (0,2,8),false,(121313/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[71, 83, 18, 51, 72, 118],⟨areaIndex (0,4,8),false,(276511/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(276511/500000)⟩, ⟨areaIndex (0,2,8),false,(121313/200000)⟩, ⟨areaIndex (2,3,8),true,(1741/10000)⟩,
   ⟨areaIndex (4,6,8),true,(52259/250000)⟩, ⟨areaIndex (4,6,7),true,(132961/1000000)⟩, ⟨areaIndex (4,5,7),true,(102323/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,7),true,(439683/1000000)⟩, ⟨areaIndex (3,5,6),true,(216307/500000)⟩,
   ⟨areaIndex (3,4,7),true,(97773/250000)⟩, ⟨areaIndex (3,4,6),true,(186961/500000)⟩, ⟨areaIndex (2,6,8),true,(304037/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[72, 84, 19, 52, 132, 66, 103],⟨areaIndex (1,4,8),false,(611451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[73, 85, 20, 53, 132, 66],⟨areaIndex (1,5,8),false,(704453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[74, 86, 21, 54, 131, 108, 16],⟨areaIndex (1,7,8),true,(131861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[75, 87, 22, 55, 129, 67, 51],⟨areaIndex (2,4,8),false,(270269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,0,2, false⟩,[4, 7, 118, 29, 130, 128],⟨areaIndex (0,2,6),true,(155079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[5, 8, 119, 30, 127, 57],⟨areaIndex (0,3,6),true,(36659/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,2, false⟩,[6, 9, 120, 31, 140, 24, 23],⟨areaIndex (1,2,6),true,(11497/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[78, 30, 120, 124, 141, 25, 116],⟨areaIndex (1,2,7),true,(2501/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,0,4, false⟩,[29, 53, 122, 50, 127, 8],⟨areaIndex (0,4,6),false,(229097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,3, false⟩,[30, 54, 123, 51, 142, 25, 60],⟨areaIndex (1,3,6),true,(69909/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,4, false⟩,[31, 55, 124, 52, 142, 113, 9],⟨areaIndex (1,4,6),false,(207061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[32, 56, 125, 53, 140, 25, 8],⟨areaIndex (1,6,7),true,(17129/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(17129/125000)⟩, ⟨areaIndex (1,4,6),false,(207061/1000000)⟩, ⟨areaIndex (1,3,6),true,(69909/250000)⟩,
   ⟨areaIndex (0,4,6),false,(229097/1000000)⟩, ⟨areaIndex (1,2,7),true,(2501/20000)⟩, ⟨areaIndex (1,2,6),true,(11497/62500)⟩,
   ⟨areaIndex (0,3,6),true,(36659/250000)⟩, ⟨areaIndex (0,2,6),true,(155079/1000000)⟩, ⟨areaIndex (2,4,8),false,(270269/500000)⟩,
   ⟨areaIndex (1,7,8),true,(131861/1000000)⟩, ⟨areaIndex (1,5,8),false,(704453/1000000)⟩, ⟨areaIndex (1,4,8),false,(611451/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[82, 43, 118, 4, 142, 7, 6],⟨areaIndex (0,6,7),true,(1167/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[83, 44, 119, 5, 141, 137, 65],⟨areaIndex (0,7,8),true,(189671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[84, 45, 120, 6, 38, 25, 97],⟨areaIndex (6,7,8),true,(149613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,8, true⟩,[83, 107, 59, 8, 30, 28, 94],⟨areaIndex (4,6,8),true,(106369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[83, 104, 13, 8, 119, 64, 95],⟨areaIndex (4,5,7),true,(21697/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,4, true⟩,[83, 27, 119, 7, 149, 139],⟨areaIndex (0,4,6),true,(119143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[84, 28, 120, 8, 149, 139, 137],⟨areaIndex (0,5,6),true,(155853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,3,4, true⟩,[85, 29, 121, 9, 85],⟨areaIndex (3,4,6),false,(258313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,3,5, true⟩,[86, 30, 122, 10, 85, 106],⟨areaIndex (3,5,6),false,(545733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,7, true⟩,[19, 66, 45, 65, 127, 28, 103],⟨areaIndex (3,6,7),true,(86201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[86, 31, 116, 53, 114, 30, 103],⟨areaIndex (5,6,7),true,(65123/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[87, 108, 36, 25, 115, 31, 104],⟨areaIndex (5,6,8),true,(7801/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(7801/31250)⟩, ⟨areaIndex (5,6,7),true,(65123/500000)⟩, ⟨areaIndex (3,6,7),true,(86201/500000)⟩,
   ⟨areaIndex (3,5,6),false,(545733/1000000)⟩, ⟨areaIndex (3,4,6),false,(258313/500000)⟩, ⟨areaIndex (0,5,6),true,(155853/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(119143/1000000)⟩, ⟨areaIndex (4,5,7),true,(21697/200000)⟩, ⟨areaIndex (4,6,8),true,(106369/500000)⟩,
   ⟨areaIndex (6,7,8),true,(149613/1000000)⟩, ⟨areaIndex (0,7,8),true,(189671/1000000)⟩, ⟨areaIndex (0,6,7),true,(1167/10000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[86, 2, 114, 55, 158, 157, 154],⟨areaIndex (0,1,7),true,(27751/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[21, 62, 113, 119, 151, 149],⟨areaIndex (0,2,7),true,(14117/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[22, 63, 114, 120, 123, 28],⟨areaIndex (2,3,7),true,(149357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,0,3, false⟩,[7, 11, 110, 112, 149, 21],⟨areaIndex (0,3,8),true,(75663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,4, false⟩,[7, 4, 111, 112, 101, 147, 19],⟨areaIndex (0,4,8),false,(542143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,4, false⟩,[8, 5, 112, 113, 95, 132, 18],⟨areaIndex (1,4,8),false,(301297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[9, 6, 113, 114, 136, 44, 18],⟨areaIndex (1,7,8),true,(140141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[10, 7, 114, 115, 95, 79, 74],⟨areaIndex (2,4,8),false,(511081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,5, false⟩,[11, 8, 115, 116, 38, 124],⟨areaIndex (2,5,8),false,(582023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,7, true⟩,[12, 9, 116, 117, 40, 11],⟨areaIndex (3,7,8),true,(104307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,4,6, true⟩,[13, 10, 117, 118, 14, 115],⟨areaIndex (4,6,8),false,(324699/1000000)⟩⟩, .regular ⟨.polynomial 53,[59, 118],⟨areaIndex (1,3,4),true,(380597/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(380597/500000)⟩, ⟨areaIndex (4,6,8),false,(324699/1000000)⟩, ⟨areaIndex (3,7,8),true,(104307/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(582023/1000000)⟩, ⟨areaIndex (2,4,8),false,(511081/1000000)⟩, ⟨areaIndex (1,7,8),true,(140141/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(301297/500000)⟩, ⟨areaIndex (0,4,8),false,(542143/1000000)⟩, ⟨areaIndex (0,3,8),true,(75663/500000)⟩,
   ⟨areaIndex (2,3,7),true,(149357/1000000)⟩, ⟨areaIndex (0,2,7),true,(14117/100000)⟩, ⟨areaIndex (0,1,7),true,(27751/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 54,[124, 2],⟨areaIndex (2,3,4),true,(704157/1000000)⟩⟩, .regular ⟨.polynomial 55,[11, 23, 125],⟨areaIndex (0,2,8),true,(423841/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[32, 19, 46],⟨areaIndex (0,3,5),true,(735103/1000000)⟩⟩, .regular ⟨.polynomial 56,[111, 33, 20],⟨areaIndex (3,5,6),false,(537329/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[112, 12, 124],⟨areaIndex (0,5,8),false,(148873/250000)⟩⟩, .regular ⟨.polynomial 58,[23, 28, 45],⟨areaIndex (0,4,7),true,(92201/250000)⟩⟩,
   .regular ⟨.polynomial 59,[24, 156, 26],⟨areaIndex (0,4,8),true,(424881/1000000)⟩⟩, .regular ⟨.polynomial 60,[24, 157, 19],⟨areaIndex (0,5,8),true,(99697/200000)⟩⟩,
   .regular ⟨.polynomial 60,[3, 25, 158],⟨areaIndex (5,6,8),false,(346639/1000000)⟩⟩, .regular ⟨.polynomial 61,[38, 89, 137],⟨areaIndex (1,2,5),true,(200599/500000)⟩⟩,
   .regular ⟨.polynomial 62,[38, 15, 134],⟨areaIndex (1,2,8),true,(358191/1000000)⟩⟩, .regular ⟨.polynomial 63,[37, 91, 55],⟨areaIndex (1,3,5),true,(52281/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(52281/62500)⟩, ⟨areaIndex (1,2,8),true,(358191/1000000)⟩, ⟨areaIndex (1,2,5),true,(200599/500000)⟩,
   ⟨areaIndex (5,6,8),false,(346639/1000000)⟩, ⟨areaIndex (0,5,8),true,(99697/200000)⟩, ⟨areaIndex (0,4,8),true,(424881/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(92201/250000)⟩, ⟨areaIndex (0,5,8),false,(148873/250000)⟩, ⟨areaIndex (3,5,6),false,(537329/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(735103/1000000)⟩, ⟨areaIndex (0,2,8),true,(423841/1000000)⟩, ⟨areaIndex (2,3,4),true,(704157/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 64,[150, 36, 52],⟨areaIndex (1,4,7),true,(362993/1000000)⟩⟩, .regular ⟨.polynomial 65,[93, 37, 26],⟨areaIndex (1,5,7),true,(97881/250000)⟩⟩,
   .regular ⟨.polynomial 66,[23, 140, 28],⟨areaIndex (2,3,6),true,(414759/1000000)⟩⟩, .regular ⟨.polynomial 67,[19, 145, 139],⟨areaIndex (4,7,8),false,(325081/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[142, 140, 37],⟨areaIndex (2,6,8),true,(335613/1000000)⟩⟩, .regular ⟨.polynomial 69,[138, 19, 90],⟨areaIndex (3,4,7),true,(402399/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[138, 137, 30],⟨areaIndex (3,5,6),true,(27227/62500)⟩⟩, .regular ⟨.polynomial 71,[188, 1, 177, 161, 121],⟨areaIndex (0,3,7),true,(4221/25000)⟩⟩,
   .regular ⟨.polynomial 72,[178, 140, 28, 142, 128],⟨areaIndex (3,4,8),true,(93609/1000000)⟩⟩, .regular ⟨.polynomial 73,[9, 140, 47, 141, 17],⟨areaIndex (1,3,8),true,(96589/500000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 141, 7, 1, 38],⟨areaIndex (2,3,8),true,(201909/1000000)⟩⟩, .regular ⟨.polynomial 74,[102, 138, 72, 140, 24],⟨areaIndex (2,4,5),true,(76581/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(76581/500000)⟩, ⟨areaIndex (2,3,8),true,(201909/1000000)⟩, ⟨areaIndex (1,3,8),true,(96589/500000)⟩,
   ⟨areaIndex (3,4,8),true,(93609/1000000)⟩, ⟨areaIndex (0,3,7),true,(4221/25000)⟩, ⟨areaIndex (3,5,6),true,(27227/62500)⟩,
   ⟨areaIndex (3,4,7),true,(402399/1000000)⟩, ⟨areaIndex (2,6,8),true,(335613/1000000)⟩, ⟨areaIndex (4,7,8),false,(325081/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(414759/1000000)⟩, ⟨areaIndex (1,5,7),true,(97881/250000)⟩, ⟨areaIndex (1,4,7),true,(362993/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 75,[41, 143, 174, 5, 15],⟨areaIndex (0,3,6),true,(158689/1000000)⟩⟩, .regular ⟨.polynomial 76,[19, 149, 47, 155, 9],⟨areaIndex (0,2,7),true,(159769/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[13, 150, 31, 156, 10],⟨areaIndex (1,2,7),true,(143937/1000000)⟩⟩, .regular ⟨.polynomial 78,[19, 146, 177, 147, 18],⟨areaIndex (0,3,8),true,(158689/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[5, 143, 77, 148, 31],⟨areaIndex (3,4,8),true,(47377/500000)⟩⟩, .regular ⟨.polynomial 12,[78, 148, 12, 0, 126],⟨areaIndex (4,6,8),true,(24687/100000)⟩⟩,
   .regular ⟨.polynomial 13,[78, 149, 13, 150, 21],⟨areaIndex (2,3,8),true,(213487/1000000)⟩⟩, .regular ⟨.polynomial 13,[79, 150, 14, 151, 128],⟨areaIndex (5,6,8),true,(53597/200000)⟩⟩,
   .regular ⟨.polynomial 80,[152, 53, 151, 104, 23],⟨areaIndex (3,7,8),true,(541/5000)⟩⟩, .regular ⟨.polynomial 14,[172, 8, 150, 202, 171, 30, 142],⟨areaIndex (1,5,6),true,(134287/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[151, 14, 47, 192, 53, 9, 142],⟨areaIndex (4,6,7),true,(146827/1000000)⟩⟩, .regular ⟨.polynomial 82,[23, 185, 16, 199, 1, 7, 30],⟨areaIndex (1,3,6),true,(143897/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(143897/500000)⟩, ⟨areaIndex (4,6,7),true,(146827/1000000)⟩, ⟨areaIndex (1,5,6),true,(134287/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(541/5000)⟩, ⟨areaIndex (5,6,8),true,(53597/200000)⟩, ⟨areaIndex (2,3,8),true,(213487/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(24687/100000)⟩, ⟨areaIndex (3,4,8),true,(47377/500000)⟩, ⟨areaIndex (0,3,8),true,(158689/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(143937/1000000)⟩, ⟨areaIndex (0,2,7),true,(159769/1000000)⟩, ⟨areaIndex (0,3,6),true,(158689/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 83,[12, 186, 153, 34, 164, 29, 31],⟨areaIndex (2,4,6),true,(156467/1000000)⟩⟩, .regular ⟨.polynomial 84,[54, 26, 5, 207, 187, 27, 32],⟨areaIndex (1,2,6),true,(99127/500000)⟩⟩,
   .regular ⟨.polynomial 21,[168, 16, 162, 38, 87, 180, 144],⟨areaIndex (4,7,8),true,(118809/500000)⟩⟩, .regular ⟨.polynomial 22,[105, 17, 163, 27, 87, 181, 145],⟨areaIndex (5,7,8),true,(67651/250000)⟩⟩,
   .regular ⟨.polynomial 24,[159, 208, 190, 40, 12, 178, 46],⟨areaIndex (0,3,6),true,(79529/500000)⟩⟩, .regular ⟨.polynomial 85,[22, 52, 58, 183, 0, 27, 149],⟨areaIndex (1,6,7),true,(2328/15625)⟩⟩,
   .regular ⟨.polynomial 26,[162, 53, 34, 184, 14, 28, 150],⟨areaIndex (1,7,8),true,(70737/500000)⟩⟩, .regular ⟨.polynomial 86,[198, 167, 158, 17, 35, 173, 50],⟨areaIndex (2,5,7),true,(128871/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[25, 168, 163, 0, 164, 170, 35],⟨areaIndex (2,3,7),true,(176401/1000000)⟩⟩, .regular ⟨.polynomial 28,[162, 169, 13, 175, 160, 171, 46],⟨areaIndex (2,5,7),true,(130029/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[215, 170, 188, 44, 57, 15, 149],⟨areaIndex (0,3,7),true,(85669/500000)⟩⟩, .regular ⟨.polynomial 89,[11, 171, 5, 16, 189, 30, 150],⟨areaIndex (3,6,7),true,(18557/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(18557/100000)⟩, ⟨areaIndex (0,3,7),true,(85669/500000)⟩, ⟨areaIndex (2,5,7),true,(130029/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(176401/1000000)⟩, ⟨areaIndex (2,5,7),true,(128871/1000000)⟩, ⟨areaIndex (1,7,8),true,(70737/500000)⟩,
   ⟨areaIndex (1,6,7),true,(2328/15625)⟩, ⟨areaIndex (0,3,6),true,(79529/500000)⟩, ⟨areaIndex (5,7,8),true,(67651/250000)⟩,
   ⟨areaIndex (4,7,8),true,(118809/500000)⟩, ⟨areaIndex (1,2,6),true,(99127/500000)⟩, ⟨areaIndex (2,4,6),true,(156467/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 90,[216, 29, 186, 45, 214, 170, 149],⟨areaIndex (0,4,6),true,(126557/1000000)⟩⟩, .regular ⟨.polynomial 91,[8, 66, 30],⟨areaIndex (0,3,5),true,(750543/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[158, 22, 170],⟨areaIndex (0,5,8),false,(588129/1000000)⟩⟩, .regular ⟨.polynomial 38,[2, 201, 21],⟨areaIndex (0,4,8),true,(466427/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[69, 202, 20],⟨areaIndex (0,5,8),true,(258419/500000)⟩⟩, .regular ⟨.polynomial 40,[15, 191, 16],⟨areaIndex (1,2,4),true,(447721/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[16, 20, 182],⟨areaIndex (1,2,5),true,(425541/1000000)⟩⟩, .regular ⟨.polynomial 41,[28, 12, 179],⟨areaIndex (1,2,8),true,(378411/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[20, 22, 37],⟨areaIndex (1,3,5),true,(857713/1000000)⟩⟩, .regular ⟨.polynomial 94,[195, 15, 22],⟨areaIndex (1,4,7),true,(388819/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[24, 16, 71],⟨areaIndex (1,5,7),true,(16541/40000)⟩⟩, .regular ⟨.polynomial 95,[14, 185, 11],⟨areaIndex (2,3,6),true,(454971/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(454971/1000000)⟩, ⟨areaIndex (1,5,7),true,(16541/40000)⟩, ⟨areaIndex (1,4,7),true,(388819/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(857713/1000000)⟩, ⟨areaIndex (1,2,8),true,(378411/1000000)⟩, ⟨areaIndex (1,2,5),true,(425541/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(447721/1000000)⟩, ⟨areaIndex (0,5,8),true,(258419/500000)⟩, ⟨areaIndex (0,4,8),true,(466427/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(588129/1000000)⟩, ⟨areaIndex (0,3,5),true,(750543/1000000)⟩, ⟨areaIndex (0,4,6),true,(126557/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 45,[190, 184, 21],⟨areaIndex (2,4,8),true,(211809/500000)⟩⟩, .regular ⟨.polynomial 48,[32, 180, 31],⟨areaIndex (3,4,6),true,(6791/15625)⟩⟩,
   .regular ⟨.polynomial 49,[33, 29, 23],⟨areaIndex (3,4,7),true,(110143/250000)⟩⟩, .regular ⟨.polynomial 50,[183, 182, 31],⟨areaIndex (3,5,6),true,(90797/200000)⟩⟩,
   .support 96 ⟨areaIndex (2,6,8), areaIndex (1,2,8), areaIndex (1,6,8), (1023/1000)⟩ [47, 167] ⟨areaIndex (1,6,8),true,(44221/250000)⟩, .support 97 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [48, 69] ⟨areaIndex (2,4,6),true,(167943/1000000)⟩,
   .regular ⟨.polynomial 98,[42],⟨areaIndex (2,3,4),false,(423419/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[104, 191, 89, 41, 222, 43, 182],⟨areaIndex (4,5,7),true,(27953/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,7, true⟩,[177, 39, 16, 40, 21, 5],⟨areaIndex (3,7,8),true,(54713/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,0,5, false⟩,[177, 5, 86, 28, 177],⟨areaIndex (0,5,6),false,(9071/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[178, 190, 17, 42, 179, 225],⟨areaIndex (0,4,8),false,(533759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[179, 191, 18, 43, 239, 173, 210],⟨areaIndex (1,4,8),false,(9212/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(9212/15625)⟩, ⟨areaIndex (0,4,8),false,(533759/1000000)⟩, ⟨areaIndex (0,5,6),false,(9071/40000)⟩,
   ⟨areaIndex (3,7,8),true,(54713/500000)⟩, ⟨areaIndex (4,5,7),true,(27953/250000)⟩, ⟨areaIndex (2,3,4),false,(423419/500000)⟩,
   ⟨areaIndex (2,4,6),true,(167943/1000000)⟩, ⟨areaIndex (1,6,8),true,(44221/250000)⟩, ⟨areaIndex (3,5,6),true,(90797/200000)⟩,
   ⟨areaIndex (3,4,7),true,(110143/250000)⟩, ⟨areaIndex (3,4,6),true,(6791/15625)⟩, ⟨areaIndex (2,4,8),true,(211809/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[180, 192, 19, 44, 83, 214, 13],⟨areaIndex (1,7,8),true,(77779/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,2, false⟩,[2, 43, 223, 24, 243, 19, 17],⟨areaIndex (1,2,6),true,(222477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,0,3, false⟩,[23, 42, 224, 91, 24, 46],⟨areaIndex (0,3,6),true,(80367/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,0,4, false⟩,[24, 43, 225, 92, 230, 4],⟨areaIndex (0,4,6),false,(2393/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,3, false⟩,[25, 44, 226, 93, 245, 19, 54],⟨areaIndex (1,3,6),true,(307167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[26, 45, 227, 94, 88, 18, 4],⟨areaIndex (1,6,7),true,(170647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[184, 33, 220, 51, 13, 61, 197],⟨areaIndex (6,7,8),true,(163947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[183, 207, 45, 5, 21, 209, 11],⟨areaIndex (4,6,7),true,(147593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,4, false⟩,[183, 204, 7, 53, 185, 8],⟨areaIndex (1,4,7),false,(473357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,2, true⟩,[183, 19, 219, 4, 251, 193, 192],⟨areaIndex (0,2,6),false,(287623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,0,3, true⟩,[184, 20, 220, 5, 251, 191],⟨areaIndex (0,3,6),false,(216193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[185, 21, 221, 6, 250, 33, 238],⟨areaIndex (0,5,6),true,(80883/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(80883/500000)⟩, ⟨areaIndex (0,3,6),false,(216193/1000000)⟩, ⟨areaIndex (0,2,6),false,(287623/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(473357/1000000)⟩, ⟨areaIndex (4,6,7),true,(147593/1000000)⟩, ⟨areaIndex (6,7,8),true,(163947/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(170647/1000000)⟩, ⟨areaIndex (1,3,6),true,(307167/1000000)⟩, ⟨areaIndex (0,4,6),false,(2393/12500)⟩,
   ⟨areaIndex (0,3,6),true,(80367/500000)⟩, ⟨areaIndex (1,2,6),true,(222477/1000000)⟩, ⟨areaIndex (1,7,8),true,(77779/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 6,0,8, true⟩,[186, 22, 222, 7, 248, 56, 13],⟨areaIndex (0,6,8),false,(59691/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,2, true⟩,[187, 23, 223, 8, 191, 190],⟨areaIndex (1,2,6),false,(291181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[188, 24, 224, 9, 188],⟨areaIndex (1,3,6),false,(180819/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,4, false⟩,[189, 25, 225, 10, 189],⟨areaIndex (1,4,6),false,(147471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,3,4, true⟩,[190, 26, 226, 11, 190],⟨areaIndex (3,4,6),false,(97819/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,3,5, true⟩,[191, 27, 227, 12, 190, 211],⟨areaIndex (3,5,6),false,(512213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[18, 60, 25, 228, 232, 27, 21],⟨areaIndex (3,6,7),true,(19987/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[24, 28, 221, 46, 219, 27, 208],⟨areaIndex (5,6,7),true,(132643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[25, 63, 31, 61, 220, 28, 209],⟨areaIndex (5,6,8),true,(273577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,6, false⟩,[96, 53, 217, 47, 11, 9, 8],⟨areaIndex (0,6,7),false,(17823/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[97, 54, 218, 48, 39, 38],⟨areaIndex (1,2,7),true,(19067/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,1,6, false⟩,[6, 65, 214, 66, 8, 233],⟨areaIndex (1,6,8),false,(205129/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,6,8),false,(205129/1000000)⟩, ⟨areaIndex (1,2,7),true,(19067/125000)⟩, ⟨areaIndex (0,6,7),false,(17823/100000)⟩,
   ⟨areaIndex (5,6,8),true,(273577/1000000)⟩, ⟨areaIndex (5,6,7),true,(132643/1000000)⟩, ⟨areaIndex (3,6,7),true,(19987/100000)⟩,
   ⟨areaIndex (3,5,6),false,(512213/1000000)⟩, ⟨areaIndex (3,4,6),false,(97819/200000)⟩, ⟨areaIndex (1,4,6),false,(147471/1000000)⟩,
   ⟨areaIndex (1,3,6),false,(180819/500000)⟩, ⟨areaIndex (1,2,6),false,(291181/1000000)⟩, ⟨areaIndex (0,6,8),false,(59691/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,6), 8,2,3, false⟩,[7, 66, 215, 67, 95, 36],⟨areaIndex (2,3,8),true,(55509/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,3,7, true⟩,[8, 67, 216, 68, 34, 6],⟨areaIndex (3,7,8),true,(61247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,3, false⟩,[8, 5, 217, 218, 48, 23],⟨areaIndex (0,3,8),true,(10341/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,4, false⟩,[9, 6, 218, 219, 208, 254, 23],⟨areaIndex (0,4,8),false,(16227/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,5, false⟩,[10, 7, 219, 220, 208, 30],⟨areaIndex (0,5,8),false,(57603/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, false⟩,[11, 8, 220, 221, 44, 24],⟨areaIndex (1,3,8),true,(211501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,4, false⟩,[12, 9, 221, 222, 204, 241, 14],⟨areaIndex (1,4,8),false,(286507/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[13, 10, 222, 223, 245, 44, 25],⟨areaIndex (1,7,8),true,(82647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[14, 11, 223, 224, 37, 80, 38],⟨areaIndex (2,4,8),false,(19241/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,5, false⟩,[15, 12, 224, 225, 147, 233],⟨areaIndex (2,5,8),false,(140189/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,3,4, false⟩,[16, 13, 225, 226, 228, 44],⟨areaIndex (3,4,8),true,(47899/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,4,6, true⟩,[17, 14, 226, 227, 18, 224],⟨areaIndex (4,6,8),false,(58921/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,6,8),false,(58921/200000)⟩, ⟨areaIndex (3,4,8),true,(47899/500000)⟩, ⟨areaIndex (2,5,8),false,(140189/250000)⟩,
   ⟨areaIndex (2,4,8),false,(19241/40000)⟩, ⟨areaIndex (1,7,8),true,(82647/500000)⟩, ⟨areaIndex (1,4,8),false,(286507/500000)⟩,
   ⟨areaIndex (1,3,8),true,(211501/1000000)⟩, ⟨areaIndex (0,5,8),false,(57603/100000)⟩, ⟨areaIndex (0,4,8),false,(16227/31250)⟩,
   ⟨areaIndex (0,3,8),true,(10341/62500)⟩, ⟨areaIndex (3,7,8),true,(61247/500000)⟩, ⟨areaIndex (2,3,8),true,(55509/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 0,[9, 56, 1],⟨areaIndex (0,3,4),true,(727681/1000000)⟩⟩, .regular ⟨.polynomial 56,[34, 25, 45],⟨areaIndex (0,3,5),true,(155297/200000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 260, 80],⟨areaIndex (0,4,6),false,(89697/500000)⟩⟩, .regular ⟨.polynomial 60,[27, 261, 18],⟨areaIndex (0,5,8),true,(528343/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 262, 19],⟨areaIndex (0,5,6),false,(209453/1000000)⟩⟩, .regular ⟨.polynomial 99,[18, 255, 68],⟨areaIndex (1,2,3),true,(421937/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[40, 252, 48],⟨areaIndex (1,2,4),true,(24171/50000)⟩⟩, .regular ⟨.polynomial 62,[20, 11, 239],⟨areaIndex (1,2,8),true,(41083/100000)⟩⟩,
   .regular ⟨.polynomial 101,[39, 254, 54],⟨areaIndex (1,3,4),true,(834791/1000000)⟩⟩, .regular ⟨.polynomial 63,[40, 83, 53],⟨areaIndex (1,3,5),true,(895439/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[256, 53, 88],⟨areaIndex (1,4,8),true,(258377/500000)⟩⟩, .regular ⟨.polynomial 65,[85, 41, 27],⟨areaIndex (1,5,7),true,(437577/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(437577/1000000)⟩, ⟨areaIndex (1,4,8),true,(258377/500000)⟩, ⟨areaIndex (1,3,5),true,(895439/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(834791/1000000)⟩, ⟨areaIndex (1,2,8),true,(41083/100000)⟩, ⟨areaIndex (1,2,4),true,(24171/50000)⟩,
   ⟨areaIndex (1,2,3),true,(421937/1000000)⟩, ⟨areaIndex (0,5,6),false,(209453/1000000)⟩, ⟨areaIndex (0,5,8),true,(528343/1000000)⟩,
   ⟨areaIndex (0,4,6),false,(89697/500000)⟩, ⟨areaIndex (0,3,5),true,(155297/200000)⟩, ⟨areaIndex (0,3,4),true,(727681/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 103,[86, 55, 27],⟨areaIndex (1,5,8),true,(146187/250000)⟩⟩, .regular ⟨.polynomial 104,[24, 60, 14],⟨areaIndex (2,3,4),true,(185363/250000)⟩⟩,
   .regular ⟨.polynomial 67,[17, 252, 246],⟨areaIndex (4,7,8),false,(11801/40000)⟩⟩, .regular ⟨.polynomial 105,[17, 77, 247],⟨areaIndex (5,7,8),false,(337727/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[250, 248, 45],⟨areaIndex (2,6,8),true,(349947/1000000)⟩⟩, .regular ⟨.polynomial 2,[18, 244, 95],⟨areaIndex (3,4,6),true,(108917/250000)⟩⟩,
   .regular ⟨.polynomial 69,[19, 28, 87],⟨areaIndex (3,4,7),true,(45591/100000)⟩⟩, .regular ⟨.polynomial 70,[247, 246, 34],⟨areaIndex (3,5,6),true,(459577/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[18, 278, 29, 44, 27],⟨areaIndex (0,3,6),true,(42957/250000)⟩⟩, .regular ⟨.polynomial 107,[299, 52, 295, 15, 43],⟨areaIndex (0,1,3),true,(232867/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[300, 65, 296, 14, 44],⟨areaIndex (0,1,8),true,(187709/1000000)⟩⟩, .regular ⟨.polynomial 109,[16, 255, 15, 261, 26],⟨areaIndex (1,2,7),true,(172891/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(172891/1000000)⟩, ⟨areaIndex (0,1,8),true,(187709/1000000)⟩, ⟨areaIndex (0,1,3),true,(232867/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(42957/250000)⟩, ⟨areaIndex (3,5,6),true,(459577/1000000)⟩, ⟨areaIndex (3,4,7),true,(45591/100000)⟩,
   ⟨areaIndex (3,4,6),true,(108917/250000)⟩, ⟨areaIndex (2,6,8),true,(349947/1000000)⟩, ⟨areaIndex (5,7,8),false,(337727/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(11801/40000)⟩, ⟨areaIndex (2,3,4),true,(185363/250000)⟩, ⟨areaIndex (1,5,8),true,(146187/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 110,[10, 256, 35, 262, 27],⟨areaIndex (2,3,7),true,(93139/500000)⟩⟩, .regular ⟨.polynomial 111,[3, 11, 24, 19, 235],⟨areaIndex (0,2,3),true,(53943/100000)⟩⟩,
   .regular ⟨.polynomial 5,[4, 8, 5, 17, 243],⟨areaIndex (1,3,6),true,(62213/200000)⟩⟩, .regular ⟨.polynomial 71,[5, 8, 26, 277, 237],⟨areaIndex (0,3,7),true,(6109/31250)⟩⟩,
   .regular ⟨.polynomial 72,[27, 256, 37, 258, 244],⟨areaIndex (3,4,8),true,(12363/125000)⟩⟩, .regular ⟨.polynomial 112,[23, 0, 35, 15, 239],⟨areaIndex (2,3,8),true,(111637/500000)⟩⟩,
   .regular ⟨.polynomial 7,[21, 257, 3, 1, 49],⟨areaIndex (1,3,8),true,(55409/250000)⟩⟩, .regular ⟨.polynomial 113,[17, 259, 1, 261, 181],⟨areaIndex (3,4,8),true,(49459/500000)⟩⟩,
   .regular ⟨.polynomial 114,[308, 255, 295, 21, 40],⟨areaIndex (1,4,5),true,(112383/1000000)⟩⟩, .regular ⟨.polynomial 74,[75, 256, 80, 258, 33],⟨areaIndex (2,4,5),true,(93371/500000)⟩⟩,
   .regular ⟨.polynomial 115,[259, 103, 257, 62, 34],⟨areaIndex (4,5,7),true,(60801/500000)⟩⟩, .regular ⟨.polynomial 116,[309, 18, 293, 69, 47],⟨areaIndex (0,2,6),true,(259521/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(259521/1000000)⟩, ⟨areaIndex (4,5,7),true,(60801/500000)⟩, ⟨areaIndex (2,4,5),true,(93371/500000)⟩,
   ⟨areaIndex (1,4,5),true,(112383/1000000)⟩, ⟨areaIndex (3,4,8),true,(49459/500000)⟩, ⟨areaIndex (1,3,8),true,(55409/250000)⟩,
   ⟨areaIndex (2,3,8),true,(111637/500000)⟩, ⟨areaIndex (3,4,8),true,(12363/125000)⟩, ⟨areaIndex (0,3,7),true,(6109/31250)⟩,
   ⟨areaIndex (1,3,6),true,(62213/200000)⟩, ⟨areaIndex (0,2,3),true,(53943/100000)⟩, ⟨areaIndex (2,3,7),true,(93139/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 116,[62, 48, 310, 19, 294],⟨areaIndex (1,2,6),false,(14223/50000)⟩⟩, .regular ⟨.polynomial 117,[311, 19, 16, 283, 58],⟨areaIndex (0,4,6),true,(6249/40000)⟩⟩,
   .regular ⟨.polynomial 117,[312, 20, 17, 284, 35],⟨areaIndex (1,3,6),true,(314933/1000000)⟩⟩, .regular ⟨.polynomial 118,[313, 19, 18, 113, 60],⟨areaIndex (0,5,6),true,(181991/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[314, 265, 0, 286, 37],⟨areaIndex (1,5,6),true,(71279/500000)⟩⟩, .regular ⟨.polynomial 120,[315, 56, 299, 0, 53],⟨areaIndex (0,5,6),true,(23583/125000)⟩⟩,
   .regular ⟨.polynomial 120,[37, 54, 300, 1, 316],⟨areaIndex (5,6,8),false,(319431/1000000)⟩⟩, .regular ⟨.polynomial 120,[38, 55, 317, 58, 301],⟨areaIndex (1,5,6),false,(47103/250000)⟩⟩,
   .regular ⟨.polynomial 121,[318, 73, 302, 74, 56],⟨areaIndex (0,6,7),true,(30339/200000)⟩⟩, .regular ⟨.polynomial 122,[9, 270, 7, 281, 40],⟨areaIndex (2,4,6),true,(46149/250000)⟩⟩,
   .regular ⟨.polynomial 75,[4, 273, 304, 26, 3],⟨areaIndex (0,3,6),true,(18873/100000)⟩⟩, .regular ⟨.polynomial 75,[5, 274, 305, 27, 72],⟨areaIndex (5,6,8),true,(139427/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(139427/500000)⟩, ⟨areaIndex (0,3,6),true,(18873/100000)⟩, ⟨areaIndex (2,4,6),true,(46149/250000)⟩,
   ⟨areaIndex (0,6,7),true,(30339/200000)⟩, ⟨areaIndex (1,5,6),false,(47103/250000)⟩, ⟨areaIndex (5,6,8),false,(319431/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(23583/125000)⟩, ⟨areaIndex (1,5,6),true,(71279/500000)⟩, ⟨areaIndex (0,5,6),true,(181991/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(314933/1000000)⟩, ⟨areaIndex (0,4,6),true,(6249/40000)⟩, ⟨areaIndex (1,2,6),false,(14223/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 123,[10, 64, 3, 273, 43],⟨areaIndex (4,6,7),true,(166289/1000000)⟩⟩, .regular ⟨.polynomial 124,[10, 274, 295, 29, 68],⟨areaIndex (1,5,6),true,(14727/100000)⟩⟩,
   .regular ⟨.polynomial 125,[26, 15, 38, 288, 77],⟨areaIndex (2,5,7),true,(8149/62500)⟩⟩, .regular ⟨.polynomial 126,[39, 283, 55, 0, 35],⟨areaIndex (1,2,7),true,(184309/1000000)⟩⟩,
   .regular ⟨.polynomial 127,[290, 81, 284, 3, 37],⟨areaIndex (2,6,7),true,(104099/1000000)⟩⟩, .regular ⟨.polynomial 128,[30, 36, 311, 45, 65],⟨areaIndex (0,2,8),true,(63311/125000)⟩⟩,
   .regular ⟨.polynomial 129,[31, 281, 312, 23, 66],⟨areaIndex (0,3,8),true,(92793/500000)⟩⟩, .regular ⟨.polynomial 130,[32, 7, 313, 42, 62],⟨areaIndex (1,6,8),true,(46319/250000)⟩⟩,
   .regular ⟨.polynomial 131,[2, 24, 1, 103, 64],⟨areaIndex (2,3,8),true,(123943/500000)⟩⟩, .regular ⟨.polynomial 132,[3, 280, 53, 104, 59],⟨areaIndex (0,4,8),true,(483131/1000000)⟩⟩,
   .regular ⟨.polynomial 132,[4, 281, 54, 105, 66],⟨areaIndex (2,5,8),true,(65217/125000)⟩⟩, .regular ⟨.polynomial 133,[4, 282, 1, 287, 66],⟨areaIndex (3,4,8),true,(26991/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(26991/250000)⟩, ⟨areaIndex (2,5,8),true,(65217/125000)⟩, ⟨areaIndex (0,4,8),true,(483131/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(123943/500000)⟩, ⟨areaIndex (1,6,8),true,(46319/250000)⟩, ⟨areaIndex (0,3,8),true,(92793/500000)⟩,
   ⟨areaIndex (0,2,8),true,(63311/125000)⟩, ⟨areaIndex (2,6,7),true,(104099/1000000)⟩, ⟨areaIndex (1,2,7),true,(184309/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(8149/62500)⟩, ⟨areaIndex (1,5,6),true,(14727/100000)⟩, ⟨areaIndex (4,6,7),true,(166289/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 134,[2, 287, 318, 0, 60],⟨areaIndex (0,3,8),true,(37319/200000)⟩⟩, .regular ⟨.polynomial 135,[48, 293, 65, 2, 45],⟨areaIndex (1,2,8),true,(3331/8000)⟩⟩,
   .regular ⟨.polynomial 136,[51, 289, 6, 2, 62],⟨areaIndex (1,3,8),true,(9241/40000)⟩⟩, .regular ⟨.polynomial 79,[6, 286, 110, 291, 65],⟨areaIndex (3,4,8),true,(111367/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[111, 291, 47, 0, 64],⟨areaIndex (2,3,8),true,(266013/1000000)⟩⟩, .regular ⟨.polynomial 12,[112, 292, 48, 1, 270],⟨areaIndex (4,6,8),true,(70949/250000)⟩⟩,
   .regular ⟨.polynomial 12,[271, 66, 113, 293, 2],⟨areaIndex (2,6,8),false,(376749/1000000)⟩⟩, .regular ⟨.polynomial 12,[272, 67, 114, 294, 50],⟨areaIndex (3,4,8),false,(119897/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 295, 51, 296, 273],⟨areaIndex (5,6,8),true,(73391/250000)⟩⟩, .regular ⟨.polynomial 137,[116, 0, 52, 292, 69],⟨areaIndex (2,5,8),true,(532591/1000000)⟩⟩,
   .regular ⟨.polynomial 137,[72, 70, 53, 293, 117],⟨areaIndex (5,6,8),false,(4893/15625)⟩⟩, .regular ⟨.polynomial 138,[299, 5, 298, 294, 0],⟨areaIndex (3,4,8),true,(111901/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(111901/1000000)⟩, ⟨areaIndex (5,6,8),false,(4893/15625)⟩, ⟨areaIndex (2,5,8),true,(532591/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(73391/250000)⟩, ⟨areaIndex (3,4,8),false,(119897/1000000)⟩, ⟨areaIndex (2,6,8),false,(376749/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(70949/250000)⟩, ⟨areaIndex (2,3,8),true,(266013/1000000)⟩, ⟨areaIndex (3,4,8),true,(111367/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(9241/40000)⟩, ⟨areaIndex (1,2,8),true,(3331/8000)⟩, ⟨areaIndex (0,3,8),true,(37319/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 138,[4, 1, 299, 295, 6],⟨areaIndex (3,5,8),false,(1591/15625)⟩⟩, .regular ⟨.polynomial 139,[73, 57, 296, 102, 4],⟨areaIndex (4,7,8),false,(286987/1000000)⟩⟩,
   .regular ⟨.polynomial 140,[21, 51, 103, 352, 306, 348, 7],⟨areaIndex (0,1,7),true,(28823/250000)⟩⟩, .regular ⟨.polynomial 141,[41, 14, 298, 49, 122, 73, 77],⟨areaIndex (0,3,4),true,(738191/1000000)⟩⟩,
   .regular ⟨.polynomial 142,[9, 293, 30, 15, 123, 29, 10],⟨areaIndex (0,2,3),false,(642047/1000000)⟩⟩, .regular ⟨.polynomial 143,[26, 16, 309, 75, 7, 49, 61],⟨areaIndex (0,2,3),true,(29707/50000)⟩⟩,
   .regular ⟨.polynomial 143,[62, 1, 27, 17, 310, 76, 8],⟨areaIndex (0,3,7),false,(225867/1000000)⟩⟩, .regular ⟨.polynomial 144,[315, 21, 62, 342, 9, 41, 8],⟨areaIndex (0,2,4),true,(256553/500000)⟩⟩,
   .regular ⟨.polynomial 145,[55, 354, 330, 44, 28, 33, 94],⟨areaIndex (1,2,3),true,(53473/125000)⟩⟩, .regular ⟨.polynomial 146,[74, 339, 128, 355, 19, 43, 86],⟨areaIndex (0,2,6),true,(260731/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[73, 340, 64, 59, 328, 21, 103],⟨areaIndex (0,4,8),true,(488797/1000000)⟩⟩, .regular ⟨.polynomial 82,[73, 341, 63, 60, 33, 22, 104],⟨areaIndex (0,5,8),true,(108961/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(108961/200000)⟩, ⟨areaIndex (0,4,8),true,(488797/1000000)⟩, ⟨areaIndex (0,2,6),true,(260731/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(53473/125000)⟩, ⟨areaIndex (0,2,4),true,(256553/500000)⟩, ⟨areaIndex (0,3,7),false,(225867/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(29707/50000)⟩, ⟨areaIndex (0,2,3),false,(642047/1000000)⟩, ⟨areaIndex (0,3,4),true,(738191/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(28823/250000)⟩, ⟨areaIndex (4,7,8),false,(286987/1000000)⟩, ⟨areaIndex (3,5,8),false,(1591/15625)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 147,[40, 92, 51, 342, 309, 61, 0],⟨areaIndex (1,4,6),false,(128353/1000000)⟩⟩, .regular ⟨.polynomial 83,[51, 343, 310, 31, 321, 2, 92],⟨areaIndex (2,4,6),true,(95419/500000)⟩⟩,
   .regular ⟨.polynomial 148,[48, 24, 20, 364, 344, 79, 94],⟨areaIndex (1,2,6),true,(131339/500000)⟩⟩, .regular ⟨.polynomial 149,[49, 24, 21, 65, 345, 78, 95],⟨areaIndex (1,3,6),true,(173143/500000)⟩⟩,
   .regular ⟨.polynomial 150,[90, 298, 54, 25, 311, 7, 135],⟨areaIndex (1,3,5),false,(981387/1000000)⟩⟩, .regular ⟨.polynomial 151,[22, 299, 3, 26, 136, 1, 23],⟨areaIndex (1,2,3),false,(254139/500000)⟩⟩,
   .regular ⟨.polynomial 21,[328, 27, 322, 81, 137, 340, 16],⟨areaIndex (1,2,3),true,(24133/50000)⟩⟩, .regular ⟨.polynomial 152,[327, 28, 22, 0, 21, 3, 2],⟨areaIndex (2,6,8),true,(177099/500000)⟩⟩,
   .regular ⟨.polynomial 152,[328, 29, 23, 1, 22, 4, 25],⟨areaIndex (1,3,5),true,(184529/200000)⟩⟩, .regular ⟨.polynomial 22,[77, 3, 325, 0, 23, 343, 30],⟨areaIndex (2,5,7),false,(157223/1000000)⟩⟩,
   .regular ⟨.polynomial 153,[16, 38, 29, 368, 33, 7, 115],⟨areaIndex (0,2,8),true,(101667/200000)⟩⟩, .regular ⟨.polynomial 154,[81, 20, 19, 43, 15, 345, 18],⟨areaIndex (1,4,7),true,(419373/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(419373/1000000)⟩, ⟨areaIndex (0,2,8),true,(101667/200000)⟩, ⟨areaIndex (2,5,7),false,(157223/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(184529/200000)⟩, ⟨areaIndex (2,6,8),true,(177099/500000)⟩, ⟨areaIndex (1,2,3),true,(24133/50000)⟩,
   ⟨areaIndex (1,2,3),false,(254139/500000)⟩, ⟨areaIndex (1,3,5),false,(981387/1000000)⟩, ⟨areaIndex (1,3,6),true,(173143/500000)⟩,
   ⟨areaIndex (1,2,6),true,(131339/500000)⟩, ⟨areaIndex (2,4,6),true,(95419/500000)⟩, ⟨areaIndex (1,4,6),false,(128353/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 155,[31, 21, 35, 44, 1, 346, 19],⟨areaIndex (1,7,8),true,(43741/250000)⟩⟩, .regular ⟨.polynomial 156,[59, 0, 31, 22, 355, 1, 105],⟨areaIndex (1,6,7),true,(4769/25000)⟩⟩,
   .regular ⟨.polynomial 157,[60, 33, 32, 20, 356, 84, 106],⟨areaIndex (2,3,6),true,(67193/125000)⟩⟩, .regular ⟨.polynomial 158,[111, 318, 373, 146, 357, 92, 76],⟨areaIndex (2,4,6),false,(234179/1000000)⟩⟩,
   .regular ⟨.polynomial 159,[323, 1, 28, 336, 27, 0, 33],⟨areaIndex (3,4,5),true,(97023/1000000)⟩⟩, .regular ⟨.polynomial 160,[375, 333, 359, 49, 78, 48, 113],⟨areaIndex (0,2,7),true,(220983/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[26, 334, 30, 0, 41, 340, 110],⟨areaIndex (2,3,7),true,(853/4000)⟩⟩, .regular ⟨.polynomial 161,[2, 50, 328, 0, 83, 341, 9],⟨areaIndex (3,4,6),true,(115557/250000)⟩⟩,
   .regular ⟨.polynomial 162,[0, 336, 331, 342, 32, 51, 104],⟨areaIndex (2,3,7),true,(214813/1000000)⟩⟩, .regular ⟨.polynomial 163,[83, 13, 58, 43, 379, 40, 126],⟨areaIndex (0,2,8),true,(25689/50000)⟩⟩,
   .regular ⟨.polynomial 88,[84, 338, 356, 0, 31, 41, 27],⟨areaIndex (1,2,8),true,(443213/1000000)⟩⟩, .regular ⟨.polynomial 164,[3, 0, 19, 154, 22, 312, 317],⟨areaIndex (2,6,8),true,(355479/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(355479/1000000)⟩, ⟨areaIndex (1,2,8),true,(443213/1000000)⟩, ⟨areaIndex (0,2,8),true,(25689/50000)⟩,
   ⟨areaIndex (2,3,7),true,(214813/1000000)⟩, ⟨areaIndex (3,4,6),true,(115557/250000)⟩, ⟨areaIndex (2,3,7),true,(853/4000)⟩,
   ⟨areaIndex (0,2,7),true,(220983/1000000)⟩, ⟨areaIndex (3,4,5),true,(97023/1000000)⟩, ⟨areaIndex (2,4,6),false,(234179/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(67193/125000)⟩, ⟨areaIndex (1,6,7),true,(4769/25000)⟩, ⟨areaIndex (1,7,8),true,(43741/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 89,[20, 340, 10, 43, 358, 0, 319],⟨areaIndex (3,6,7),true,(239771/1000000)⟩⟩, .regular ⟨.polynomial 165,[72, 30, 27, 359, 383, 4, 0],⟨areaIndex (0,1,2),false,(20879/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,2),false,(20879/250000)⟩, ⟨areaIndex (3,6,7),true,(239771/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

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
  exact false_of_endpoints (l := 388) (u := 0)
    (index := areaIndex (0,1,2)) (low := (93/1000))
    (high := (20879/250000)) hb27
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhllmStage1
