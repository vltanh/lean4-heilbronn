module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLHHLL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhllStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((80091/500000),(1017907/4000000)), ((55369/500000),(27833/100000)), ((135501/250000),(1382651/2000000)), ((625781/1000000),(907/1000)), ((55369/500000),(140901/500000)), ((427091/500000),(1)), ((134997/1000000),(360401/1000000)), ((1721/5000),(670337/1000000)), ((7211/15625),(85337/125000)), ((126591/500000),(460501/1000000)), ((352143/500000),(438831/500000)), ((313013/500000),(166669/200000)), ((826369/1000000),(1)), ((80091/500000),(680741/2000000))]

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
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,7) false,
   Bracket.fact (0,6,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,5,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) true, Bracket.fact (4,6,9) true, Bracket.fact (5,6,8) true,
   Bracket.fact (5,8,9) false, Bracket.fact (6,7,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,3,6) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(424577131/500000000)⟩, ⟨areaIndex (1,3,5),false,(494850683/500000000)⟩, ⟨areaIndex (1,3,4),false,(444631/500000)⟩,
   ⟨areaIndex (1,2,8),false,(7741275043/16000000000)⟩, ⟨areaIndex (1,2,4),false,(46447/80000)⟩, ⟨areaIndex (1,2,3),false,(42127429/80000000)⟩,
   ⟨areaIndex (0,8,9),false,(673163/1000000)⟩, ⟨areaIndex (0,4,9),false,(419909/500000)⟩, ⟨areaIndex (0,3,9),false,(373409/500000)⟩,
   ⟨areaIndex (0,3,5),false,(419909/500000)⟩, ⟨areaIndex (0,3,4),false,(394129248969/500000000000)⟩, ⟨areaIndex (0,2,8),false,(4988247645791/8000000000000)⟩,
   ⟨areaIndex (0,2,5),false,(580587598759/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(625727206723/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(5644661696543/8000000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(221929181637/500000000000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(1392565128949/2000000000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(5288282827/12500000000)⟩,
   ⟨areaIndex (1,4,5),true,(55369/500000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(79061114967/100000000000)⟩, ⟨areaIndex (1,3,4),true,(11226889/15625000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(131837/500000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(844728023403/2000000000000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(361935357063/1000000000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(66184719579/500000000000)⟩, ⟨areaIndex (0,2,8),true,(91325812857/250000000000)⟩, ⟨areaIndex (0,2,7),true,(932375554727/8000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(864513659869/2000000000000)⟩, ⟨areaIndex (0,2,3),true,(103134630099/250000000000)⟩, ⟨areaIndex (0,1,9),true,(66184719579/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(41100143231/250000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(55369/500000)⟩, ⟨areaIndex (0,1,3),true,(105870751031/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (424577131/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (394129248969/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (4988247645791/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (625727206723/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (221929181637/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (1392565128949/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (5288282827/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (79061114967/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (11226889/15625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (131837/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (361935357063/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (91325812857/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (864513659869/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (103134630099/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (66184719579/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (41100143231/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (105870751031/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,6,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 3 2 4 5 6

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 4 2 3 5 6

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 4 2 5 6 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 6 1 2 3 4

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 8 1 3 5 6

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 9 2 4 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 2 4 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 2 5 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 2 6 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 0 3 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 7 1 3 4 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 8 1 3 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 3 4 1 2 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 3 7 0 1 2 4

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 6 1 2 3 4

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 0 1 3 4

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,3,4,6)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,3,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,6,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,4,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((-1),[(2,6,8),(1,2,8)]), ((1023/1000),[(2,6,8)]), ((-1023/1000),[(1,6,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 6) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (1,2,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,2,5) 6

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,2,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,5,7) 6

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨4,2,3,5,6⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 7 0 1 3 4

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 7 0 3 4 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 5 6 1 2 4 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,2,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (2,5,7,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,5,7,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((1),[(2,4,8),(2,6,8)]), ((1023/1000),[(2,4,8)]), ((1023/1000),[(4,6,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 6) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation48 : Relation := .fan (1,3,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 3 2 7 8 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 8 0 1 7 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,2,3,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 4 8 1 2 3 5

def clause52 : Clause := [(relation52.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 60, 22],⟨areaIndex (0,4,8),false,(602259/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 61, 22],⟨areaIndex (0,5,8),false,(326909/500000)⟩⟩,
   .regular ⟨.polynomial 2,[64, 55, 62, 60, 1],⟨areaIndex (0,3,6),true,(121527/1000000)⟩⟩, .regular ⟨.polynomial 3,[77, 24, 63, 48, 12],⟨areaIndex (1,3,8),true,(55499/500000)⟩⟩,
   .regular ⟨.polynomial 4,[71, 26, 64, 40, 14],⟨areaIndex (2,3,8),true,(130551/1000000)⟩⟩, .regular ⟨.polynomial 5,[71, 28, 64, 41, 15],⟨areaIndex (2,4,5),true,(132877/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 3, 24, 73, 36, 68, 15],⟨areaIndex (2,4,6),true,(35441/250000)⟩⟩, .regular ⟨.polynomial 7,[42, 65, 37, 69, 41, 66, 20],⟨areaIndex (3,5,6),true,(2481/10000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 65, 35, 67, 37, 66, 21],⟨areaIndex (5,6,8),true,(161229/1000000)⟩⟩, .regular ⟨.polynomial 9,[60, 67, 45, 80, 59, 6, 11],⟨areaIndex (0,2,6),true,(137791/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 63, 2, 79, 50, 70, 8],⟨areaIndex (1,3,6),true,(18807/100000)⟩⟩, .regular ⟨.polynomial 11,[5, 63, 28, 74, 43, 65, 18],⟨areaIndex (2,5,7),true,(4249/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(4249/40000)⟩, ⟨areaIndex (1,3,6),true,(18807/100000)⟩, ⟨areaIndex (0,2,6),true,(137791/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(161229/1000000)⟩, ⟨areaIndex (3,5,6),true,(2481/10000)⟩, ⟨areaIndex (2,4,6),true,(35441/250000)⟩,
   ⟨areaIndex (2,4,5),true,(132877/1000000)⟩, ⟨areaIndex (2,3,8),true,(130551/1000000)⟩, ⟨areaIndex (1,3,8),true,(55499/500000)⟩,
   ⟨areaIndex (0,3,6),true,(121527/1000000)⟩, ⟨areaIndex (0,5,8),false,(326909/500000)⟩, ⟨areaIndex (0,4,8),false,(602259/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 8, 38, 58, 43, 56, 17],⟨areaIndex (4,7,8),true,(48943/250000)⟩⟩, .regular ⟨.polynomial 13,[1, 9, 39, 58, 42, 57, 18],⟨areaIndex (5,7,8),true,(120203/500000)⟩⟩,
   .regular ⟨.polynomial 14,[42, 10, 40, 3, 41, 58, 19],⟨areaIndex (6,7,8),true,(10209/100000)⟩⟩, .regular ⟨.polynomial 15,[77, 41, 37, 80, 75, 47, 14],⟨areaIndex (2,3,7),true,(34881/250000)⟩⟩,
   .regular ⟨.polynomial 16,[39, 65, 58, 0, 61, 48, 18],⟨areaIndex (2,5,7),true,(109783/1000000)⟩⟩, .regular ⟨.polynomial 17,[61, 41, 54, 12, 60, 43, 20],⟨areaIndex (3,7,9),true,(48299/500000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 40, 44, 64, 56, 54, 21],⟨areaIndex (3,4,7),true,(57877/200000)⟩⟩, .regular ⟨.polynomial 19,[94, 0, 85, 63, 92, 3, 23],⟨areaIndex (0,3,7),true,(71103/500000)⟩⟩,
   .regular ⟨.polynomial 20,[71, 38, 56, 60, 66, 50, 24],⟨areaIndex (3,5,6),true,(33869/125000)⟩⟩, .regular ⟨.polynomial 21,[95, 8, 83, 59, 94, 41, 23],⟨areaIndex (0,7,8),true,(5231/40000)⟩⟩,
   .regular ⟨.polynomial 22,[32, 19, 80],⟨areaIndex (3,4,6),false,(143433/250000)⟩⟩, .regular ⟨.polynomial 23,[3, 75, 5],⟨areaIndex (0,3,9),true,(82951/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(82951/250000)⟩, ⟨areaIndex (3,4,6),false,(143433/250000)⟩, ⟨areaIndex (0,7,8),true,(5231/40000)⟩,
   ⟨areaIndex (3,5,6),true,(33869/125000)⟩, ⟨areaIndex (0,3,7),true,(71103/500000)⟩, ⟨areaIndex (3,4,7),true,(57877/200000)⟩,
   ⟨areaIndex (3,7,9),true,(48299/500000)⟩, ⟨areaIndex (2,5,7),true,(109783/1000000)⟩, ⟨areaIndex (2,3,7),true,(34881/250000)⟩,
   ⟨areaIndex (6,7,8),true,(10209/100000)⟩, ⟨areaIndex (5,7,8),true,(120203/500000)⟩, ⟨areaIndex (4,7,8),true,(48943/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[73, 68, 8],⟨areaIndex (1,2,3),true,(81381/250000)⟩⟩, .regular ⟨.polynomial 25,[69, 62, 7],⟨areaIndex (1,3,9),true,(141299/500000)⟩⟩,
   .regular ⟨.polynomial 26,[58, 52, 13],⟨areaIndex (2,4,8),true,(95443/250000)⟩⟩, .regular ⟨.polynomial 27,[55, 53, 12],⟨areaIndex (2,6,8),true,(28809/100000)⟩⟩,
   .regular ⟨.polynomial 28,[50, 48, 15],⟨areaIndex (3,4,7),true,(95443/250000)⟩⟩, .regular ⟨.polynomial 29,[50, 49, 15],⟨areaIndex (3,5,7),true,(213203/500000)⟩⟩,
   .support 30 ⟨areaIndex (2,6,8), areaIndex (1,2,8), areaIndex (1,6,8), (1023/1000)⟩ [2, 33] ⟨areaIndex (1,6,8),true,(151837/1000000)⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (1,2,5),true,(81381/250000)⟩⟩,
   .regular ⟨.polynomial 32,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 6,2,3, true⟩,[46, 26, 91, 23, 47, 33],⟨areaIndex (2,3,6),false,(34521/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[46, 64, 90, 24, 96, 70, 57],⟨areaIndex (3,4,6),true,(285539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[47, 65, 91, 25, 92, 8, 51],⟨areaIndex (4,6,8),true,(91167/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(91167/500000)⟩, ⟨areaIndex (3,4,6),true,(285539/1000000)⟩, ⟨areaIndex (2,3,6),false,(34521/50000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(81381/250000)⟩, ⟨areaIndex (1,6,8),true,(151837/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(213203/500000)⟩, ⟨areaIndex (3,4,7),true,(95443/250000)⟩, ⟨areaIndex (2,6,8),true,(28809/100000)⟩,
   ⟨areaIndex (2,4,8),true,(95443/250000)⟩, ⟨areaIndex (1,3,9),true,(141299/500000)⟩, ⟨areaIndex (1,2,3),true,(81381/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[47, 62, 14, 101, 12, 69, 55],⟨areaIndex (3,7,9),true,(128617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,5, true⟩,[47, 2, 95, 34, 98, 96],⟨areaIndex (0,5,6),true,(96217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[48, 60, 95, 98, 52, 51],⟨areaIndex (0,2,8),false,(153229/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[49, 61, 96, 99, 105, 39],⟨areaIndex (2,4,8),false,(597787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[49, 61, 95, 100, 112, 41],⟨areaIndex (1,5,8),false,(47513/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[50, 62, 96, 101, 111, 85, 80],⟨areaIndex (1,7,8),true,(113597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[50, 5, 94, 22, 117, 17, 89],⟨areaIndex (1,2,7),true,(24391/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,2,8, true⟩,[42, 7, 96, 101, 4, 3],⟨areaIndex (2,6,8),false,(103187/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[42, 35, 97, 6, 119, 12, 92],⟨areaIndex (1,2,6),true,(76723/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[43, 36, 98, 7, 115, 84, 3],⟨areaIndex (1,6,7),true,(122487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[51, 30, 90, 3, 115, 110, 106],⟨areaIndex (0,7,8),true,(20001/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[50, 73, 5, 4, 21, 80, 66],⟨areaIndex (3,7,9),true,(129443/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(129443/1000000)⟩, ⟨areaIndex (0,7,8),true,(20001/125000)⟩, ⟨areaIndex (1,6,7),true,(122487/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(76723/500000)⟩, ⟨areaIndex (2,6,8),false,(103187/200000)⟩, ⟨areaIndex (1,2,7),true,(24391/200000)⟩,
   ⟨areaIndex (1,7,8),true,(113597/1000000)⟩, ⟨areaIndex (1,5,8),false,(47513/62500)⟩, ⟨areaIndex (2,4,8),false,(597787/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(153229/250000)⟩, ⟨areaIndex (0,5,6),true,(96217/1000000)⟩, ⟨areaIndex (3,7,9),true,(128617/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[50, 70, 89, 44, 123, 62, 61],⟨areaIndex (0,2,8),false,(612099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,7, true⟩,[8, 40, 18, 89, 93, 19, 69],⟨areaIndex (3,6,7),true,(159591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[50, 21, 82, 34, 80, 29, 68],⟨areaIndex (5,6,7),true,(112489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[17, 1, 79, 35, 126, 125, 122],⟨areaIndex (0,1,7),true,(54497/500000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 96, 36],⟨areaIndex (1,2,3),true,(354479/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 93, 83],⟨areaIndex (1,2,5),true,(169723/500000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 12, 80],⟨areaIndex (1,2,8),true,(41069/125000)⟩⟩, .regular ⟨.polynomial 36,[95, 9, 4],⟨areaIndex (1,5,7),true,(40997/125000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 50, 2, 92, 23],⟨areaIndex (1,2,4),true,(155831/500000)⟩⟩, .regular ⟨.polynomial 38,[131, 93, 119, 4, 59],⟨areaIndex (0,2,3),true,(441891/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[132, 29, 120, 102, 60],⟨areaIndex (0,3,7),true,(81741/500000)⟩⟩, .regular ⟨.polynomial 40,[95, 77, 52, 82, 36],⟨areaIndex (2,4,5),true,(67737/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(67737/500000)⟩, ⟨areaIndex (0,3,7),true,(81741/500000)⟩, ⟨areaIndex (0,2,3),true,(441891/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(155831/500000)⟩, ⟨areaIndex (1,5,7),true,(40997/125000)⟩, ⟨areaIndex (1,2,8),true,(41069/125000)⟩,
   ⟨areaIndex (1,2,5),true,(169723/500000)⟩, ⟨areaIndex (1,2,3),true,(354479/1000000)⟩, ⟨areaIndex (0,1,7),true,(54497/500000)⟩,
   ⟨areaIndex (5,6,7),true,(112489/1000000)⟩, ⟨areaIndex (3,6,7),true,(159591/1000000)⟩, ⟨areaIndex (0,2,8),false,(612099/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 6,[0, 57, 78, 2, 90, 122, 69],⟨areaIndex (2,4,6),true,(14539/100000)⟩⟩, .regular ⟨.polynomial 9,[8, 119, 97, 132, 4, 58, 63],⟨areaIndex (0,2,6),true,(76121/500000)⟩⟩,
   .regular ⟨.polynomial 12,[94, 58, 88, 108, 35, 106, 67],⟨areaIndex (4,7,8),true,(106961/500000)⟩⟩, .regular ⟨.polynomial 13,[46, 59, 89, 108, 92, 107, 68],⟨areaIndex (5,7,8),true,(60289/250000)⟩⟩,
   .regular ⟨.polynomial 41,[138, 96, 126, 21, 137, 48, 66],⟨areaIndex (0,2,7),true,(26939/200000)⟩⟩, .regular ⟨.polynomial 42,[88, 0, 124, 49, 126, 97, 75],⟨areaIndex (2,5,7),true,(14279/125000)⟩⟩,
   .regular ⟨.polynomial 15,[128, 92, 88, 1, 126, 98, 65],⟨areaIndex (2,3,7),true,(71163/500000)⟩⟩, .regular ⟨.polynomial 20,[14, 85, 103, 107, 113, 97, 71],⟨areaIndex (3,5,6),true,(141521/500000)⟩⟩,
   .regular ⟨.polynomial 43,[41, 108, 109, 98, 13, 86, 72],⟨areaIndex (5,6,8),true,(45387/250000)⟩⟩, .regular ⟨.polynomial 44,[4, 22, 95],⟨areaIndex (0,2,8),true,(387703/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 122, 22],⟨areaIndex (0,3,9),true,(15437/40000)⟩⟩, .regular ⟨.polynomial 24,[28, 115, 4],⟨areaIndex (1,2,3),true,(357281/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(357281/1000000)⟩, ⟨areaIndex (0,3,9),true,(15437/40000)⟩, ⟨areaIndex (0,2,8),true,(387703/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(45387/250000)⟩, ⟨areaIndex (3,5,6),true,(141521/500000)⟩, ⟨areaIndex (2,3,7),true,(71163/500000)⟩,
   ⟨areaIndex (2,5,7),true,(14279/125000)⟩, ⟨areaIndex (0,2,7),true,(26939/200000)⟩, ⟨areaIndex (5,7,8),true,(60289/250000)⟩,
   ⟨areaIndex (4,7,8),true,(106961/500000)⟩, ⟨areaIndex (0,2,6),true,(76121/500000)⟩, ⟨areaIndex (2,4,6),true,(14539/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 26,[104, 98, 9],⟨areaIndex (2,4,8),true,(199961/500000)⟩⟩, .regular ⟨.polynomial 45,[7, 99, 9],⟨areaIndex (2,5,8),true,(112097/250000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 99, 89],⟨areaIndex (2,5,9),true,(37529/125000)⟩⟩, .regular ⟨.polynomial 28,[97, 95, 12],⟨areaIndex (3,4,7),true,(199961/500000)⟩⟩,
   .support 47 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [3, 32] ⟨areaIndex (4,6,8),true,(198227/1000000)⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (1,2,5),true,(357281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 6,2,3, true⟩,[91, 17, 136, 16, 92, 78],⟨areaIndex (2,3,6),false,(172397/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[30, 105, 32, 14, 8, 112, 98],⟨areaIndex (3,7,9),true,(27501/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[89, 101, 135, 140, 28, 124, 24],⟨areaIndex (1,7,8),true,(120791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[89, 1, 133, 22, 156, 9, 128],⟨areaIndex (1,2,7),true,(12591/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,2,8, true⟩,[81, 5, 135, 140, 33, 42],⟨areaIndex (2,6,8),false,(51537/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,3,7, true⟩,[82, 6, 136, 141, 24, 7, 103],⟨areaIndex (3,6,7),true,(20449/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(20449/125000)⟩, ⟨areaIndex (2,6,8),false,(51537/100000)⟩, ⟨areaIndex (1,2,7),true,(12591/100000)⟩,
   ⟨areaIndex (1,7,8),true,(120791/1000000)⟩, ⟨areaIndex (3,7,9),true,(27501/200000)⟩, ⟨areaIndex (2,3,6),false,(172397/250000)⟩,
   ⟨areaIndex (1,2,5),true,(357281/1000000)⟩, ⟨areaIndex (4,6,8),true,(198227/1000000)⟩, ⟨areaIndex (3,4,7),true,(199961/500000)⟩,
   ⟨areaIndex (2,5,9),true,(37529/125000)⟩, ⟨areaIndex (2,5,8),true,(112097/250000)⟩, ⟨areaIndex (2,4,8),true,(199961/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[82, 15, 137, 46, 32, 28, 3],⟨areaIndex (1,6,7),true,(70939/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[90, 18, 129, 3, 154, 15, 145],⟨areaIndex (0,7,8),true,(20543/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[86, 10, 118, 19, 53, 109],⟨areaIndex (3,5,7),false,(80007/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[87, 11, 119, 20, 117, 19, 105],⟨areaIndex (5,6,7),true,(113813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[9, 4, 116, 21, 163, 162, 159],⟨areaIndex (0,1,7),true,(109013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[2, 25, 109, 110, 122, 14, 114],⟨areaIndex (2,8,9),true,(12311/100000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 134, 23],⟨areaIndex (1,2,3),true,(90309/250000)⟩⟩, .regular ⟨.polynomial 35,[9, 10, 117],⟨areaIndex (1,2,8),true,(339701/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[136, 129, 12],⟨areaIndex (1,3,9),true,(64701/200000)⟩⟩, .regular ⟨.polynomial 36,[133, 8, 5],⟨areaIndex (1,5,7),true,(348691/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 34, 16, 130, 61],⟨areaIndex (1,2,4),true,(327333/1000000)⟩⟩, .regular ⟨.polynomial 38,[169, 131, 157, 4, 97],⟨areaIndex (0,2,3),true,(111791/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(111791/250000)⟩, ⟨areaIndex (1,2,4),true,(327333/1000000)⟩, ⟨areaIndex (1,5,7),true,(348691/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(64701/200000)⟩, ⟨areaIndex (1,2,8),true,(339701/1000000)⟩, ⟨areaIndex (1,2,3),true,(90309/250000)⟩,
   ⟨areaIndex (2,8,9),true,(12311/100000)⟩, ⟨areaIndex (0,1,7),true,(109013/1000000)⟩, ⟨areaIndex (5,6,7),true,(113813/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(80007/125000)⟩, ⟨areaIndex (0,7,8),true,(20543/125000)⟩, ⟨areaIndex (1,6,7),true,(70939/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 39,[170, 20, 158, 140, 98],⟨areaIndex (0,3,7),true,(41951/250000)⟩⟩, .regular ⟨.polynomial 40,[133, 115, 36, 120, 74],⟨areaIndex (2,4,5),true,(68031/500000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 95, 116, 2, 128, 160, 107],⟨areaIndex (2,4,6),true,(146059/1000000)⟩⟩, .regular ⟨.polynomial 9,[8, 157, 135, 170, 4, 96, 101],⟨areaIndex (0,2,6),true,(155091/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[132, 96, 126, 146, 27, 144, 105],⟨areaIndex (4,7,8),true,(217127/1000000)⟩⟩, .regular ⟨.polynomial 13,[35, 97, 127, 146, 27, 145, 106],⟨areaIndex (5,7,8),true,(121447/500000)⟩⟩,
   .regular ⟨.polynomial 49,[128, 9, 12, 146, 127, 98, 107],⟨areaIndex (7,8,9),true,(49239/500000)⟩⟩, .regular ⟨.polynomial 41,[177, 135, 165, 21, 176, 36, 105],⟨areaIndex (0,2,7),true,(13813/100000)⟩⟩,
   .regular ⟨.polynomial 42,[127, 0, 163, 37, 165, 136, 114],⟨areaIndex (2,5,7),true,(114967/1000000)⟩⟩, .regular ⟨.polynomial 15,[167, 131, 127, 1, 165, 137, 104],⟨areaIndex (2,3,7),true,(142857/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 16, 158, 14, 174, 132, 57],⟨areaIndex (1,7,9),true,(1873/20000)⟩⟩, .regular ⟨.polynomial 20,[16, 125, 143, 147, 153, 137, 111],⟨areaIndex (3,5,6),true,(71031/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(71031/250000)⟩, ⟨areaIndex (1,7,9),true,(1873/20000)⟩, ⟨areaIndex (2,3,7),true,(142857/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(114967/1000000)⟩, ⟨areaIndex (0,2,7),true,(13813/100000)⟩, ⟨areaIndex (7,8,9),true,(49239/500000)⟩,
   ⟨areaIndex (5,7,8),true,(121447/500000)⟩, ⟨areaIndex (4,7,8),true,(217127/1000000)⟩, ⟨areaIndex (0,2,6),true,(155091/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(146059/1000000)⟩, ⟨areaIndex (2,4,5),true,(68031/500000)⟩, ⟨areaIndex (0,3,7),true,(41951/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 43,[35, 148, 149, 138, 16, 126, 112],⟨areaIndex (5,6,8),true,(186241/1000000)⟩⟩, .regular ⟨.polynomial 51,[5, 12, 3],⟨areaIndex (0,2,3),true,(448791/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 24, 136],⟨areaIndex (0,2,8),true,(197737/500000)⟩⟩, .regular ⟨.polynomial 23,[14, 163, 31],⟨areaIndex (0,3,9),true,(398309/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[30, 156, 6],⟨areaIndex (1,2,3),true,(361767/1000000)⟩⟩, .regular ⟨.polynomial 26,[145, 139, 12],⟨areaIndex (2,4,8),true,(403127/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 140, 12],⟨areaIndex (2,5,8),true,(450861/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 140, 130],⟨areaIndex (2,5,9),true,(300967/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[138, 136, 15],⟨areaIndex (3,4,7),true,(403127/1000000)⟩⟩, .support 47 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [3, 34] ⟨areaIndex (4,6,8),true,(100019/500000)⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (1,2,5),true,(361767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 6,2,3, true⟩,[132, 20, 177, 19, 133, 119],⟨areaIndex (2,3,6),false,(137887/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,6),false,(137887/200000)⟩, ⟨areaIndex (1,2,5),true,(361767/1000000)⟩, ⟨areaIndex (4,6,8),true,(100019/500000)⟩,
   ⟨areaIndex (3,4,7),true,(403127/1000000)⟩, ⟨areaIndex (2,5,9),true,(300967/1000000)⟩, ⟨areaIndex (2,5,8),true,(450861/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(403127/1000000)⟩, ⟨areaIndex (1,2,3),true,(361767/1000000)⟩, ⟨areaIndex (0,3,9),true,(398309/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(197737/500000)⟩, ⟨areaIndex (0,2,3),true,(448791/1000000)⟩, ⟨areaIndex (5,6,8),true,(186241/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[71, 146, 34, 16, 8, 153, 139],⟨areaIndex (3,7,9),true,(139387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[130, 142, 176, 181, 32, 165, 27],⟨areaIndex (1,7,8),true,(7693/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,3,7, true⟩,[121, 4, 175, 180, 25, 5, 142],⟨areaIndex (3,6,7),true,(33147/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[121, 14, 176, 85, 34, 29, 1],⟨areaIndex (1,6,7),true,(18147/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[130, 21, 176, 38, 199, 32, 171],⟨areaIndex (1,2,7),true,(63541/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[130, 19, 169, 0, 194, 14, 185],⟨areaIndex (0,7,8),true,(41447/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[126, 9, 158, 20, 93, 149],⟨areaIndex (3,5,7),false,(639431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[127, 10, 159, 21, 157, 19, 145],⟨areaIndex (5,6,7),true,(28483/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[8, 5, 156, 22, 203, 202, 199],⟨areaIndex (0,1,7),true,(109017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[2, 27, 149, 150, 162, 13, 154],⟨areaIndex (2,8,9),true,(123247/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 174, 24],⟨areaIndex (1,2,3),true,(362939/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 9, 157],⟨areaIndex (1,2,8),true,(34317/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(34317/100000)⟩, ⟨areaIndex (1,2,3),true,(362939/1000000)⟩, ⟨areaIndex (2,8,9),true,(123247/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(109017/1000000)⟩, ⟨areaIndex (5,6,7),true,(28483/250000)⟩, ⟨areaIndex (3,5,7),false,(639431/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(41447/250000)⟩, ⟨areaIndex (1,2,7),true,(63541/500000)⟩, ⟨areaIndex (1,6,7),true,(18147/125000)⟩,
   ⟨areaIndex (3,6,7),true,(33147/200000)⟩, ⟨areaIndex (1,7,8),true,(7693/62500)⟩, ⟨areaIndex (3,7,9),true,(139387/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 48,[176, 25, 11],⟨areaIndex (1,3,9),true,(326037/1000000)⟩⟩, .regular ⟨.polynomial 36,[173, 9, 5],⟨areaIndex (1,5,7),true,(88027/250000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 36, 15, 170, 101],⟨areaIndex (1,2,4),true,(66251/200000)⟩⟩, .regular ⟨.polynomial 39,[209, 18, 197, 179, 137],⟨areaIndex (0,3,7),true,(168567/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[172, 154, 37, 159, 113],⟨areaIndex (2,4,5),true,(13617/100000)⟩⟩, .regular ⟨.polynomial 6,[0, 134, 155, 27, 167, 199, 146],⟨areaIndex (2,4,6),true,(29251/200000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 196, 174, 209, 3, 135, 140],⟨areaIndex (0,2,6),true,(31161/200000)⟩⟩, .regular ⟨.polynomial 12,[171, 135, 165, 185, 25, 183, 144],⟨areaIndex (4,7,8),true,(217693/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[35, 136, 166, 185, 25, 184, 145],⟨areaIndex (5,7,8),true,(121743/500000)⟩⟩, .regular ⟨.polynomial 49,[167, 8, 11, 185, 166, 137, 146],⟨areaIndex (7,8,9),true,(98949/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[216, 174, 204, 17, 215, 36, 144],⟨areaIndex (0,2,7),true,(139111/1000000)⟩⟩, .regular ⟨.polynomial 42,[166, 0, 202, 37, 204, 175, 153],⟨areaIndex (2,5,7),true,(57573/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(57573/500000)⟩, ⟨areaIndex (0,2,7),true,(139111/1000000)⟩, ⟨areaIndex (7,8,9),true,(98949/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(121743/500000)⟩, ⟨areaIndex (4,7,8),true,(217693/1000000)⟩, ⟨areaIndex (0,2,6),true,(31161/200000)⟩,
   ⟨areaIndex (2,4,6),true,(29251/200000)⟩, ⟨areaIndex (2,4,5),true,(13617/100000)⟩, ⟨areaIndex (0,3,7),true,(168567/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(66251/200000)⟩, ⟨areaIndex (1,5,7),true,(88027/250000)⟩, ⟨areaIndex (1,3,9),true,(326037/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 15,[206, 170, 166, 1, 204, 176, 143],⟨areaIndex (2,3,7),true,(4469/31250)⟩⟩, .regular ⟨.polynomial 50,[16, 15, 197, 13, 213, 171, 96],⟨areaIndex (1,7,9),true,(47101/500000)⟩⟩,
   .regular ⟨.polynomial 52,[15, 162, 191, 32, 27, 168, 113],⟨areaIndex (1,4,8),true,(53213/125000)⟩⟩, .regular ⟨.polynomial 20,[16, 165, 183, 187, 193, 177, 151],⟨areaIndex (3,5,6),true,(284397/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[34, 188, 1, 178, 16, 166, 152],⟨areaIndex (5,6,8),true,(93867/500000)⟩⟩, .regular ⟨.polynomial 51,[6, 13, 4],⟨areaIndex (0,2,3),true,(225343/500000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 24, 176],⟨areaIndex (0,2,8),true,(397899/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 203, 30],⟨areaIndex (0,3,9),true,(200477/500000)⟩⟩,
   .regular ⟨.polynomial 24,[27, 196, 7],⟨areaIndex (1,2,3),true,(36309/100000)⟩⟩, .regular ⟨.polynomial 26,[185, 179, 13],⟨areaIndex (2,4,8),true,(403693/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 180, 13],⟨areaIndex (2,5,8),true,(28227/62500)⟩⟩, .regular ⟨.polynomial 46,[11, 180, 170],⟨areaIndex (2,5,9),true,(150573/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(150573/500000)⟩, ⟨areaIndex (2,5,8),true,(28227/62500)⟩, ⟨areaIndex (2,4,8),true,(403693/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(36309/100000)⟩, ⟨areaIndex (0,3,9),true,(200477/500000)⟩, ⟨areaIndex (0,2,8),true,(397899/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(225343/500000)⟩, ⟨areaIndex (5,6,8),true,(93867/500000)⟩, ⟨areaIndex (3,5,6),true,(284397/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(53213/125000)⟩, ⟨areaIndex (1,7,9),true,(47101/500000)⟩, ⟨areaIndex (2,3,7),true,(4469/31250)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 28,[178, 176, 16],⟨areaIndex (3,4,7),true,(403693/1000000)⟩⟩, .support 47 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [3, 74] ⟨areaIndex (4,6,8),true,(200319/1000000)⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (1,2,5),true,(36309/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 6,2,3, true⟩,[172, 21, 217, 20, 173, 159],⟨areaIndex (2,3,6),false,(68939/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[111, 186, 34, 17, 8, 193, 179],⟨areaIndex (3,7,9),true,(139789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[170, 182, 216, 221, 32, 205, 27],⟨areaIndex (1,7,8),true,(61733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,3,7, true⟩,[161, 4, 215, 220, 26, 5, 182],⟨areaIndex (3,6,7),true,(166111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[161, 14, 216, 125, 34, 29, 1],⟨areaIndex (1,6,7),true,(3643/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[170, 22, 216, 38, 239, 32, 211],⟨areaIndex (1,2,7),true,(127561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[170, 20, 209, 0, 234, 14, 225],⟨areaIndex (0,7,8),true,(166237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[166, 9, 198, 21, 133, 189],⟨areaIndex (3,5,7),false,(639253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[167, 10, 199, 22, 197, 19, 185],⟨areaIndex (5,6,7),true,(113961/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(113961/1000000)⟩, ⟨areaIndex (3,5,7),false,(639253/1000000)⟩, ⟨areaIndex (0,7,8),true,(166237/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(127561/1000000)⟩, ⟨areaIndex (1,6,7),true,(3643/25000)⟩, ⟨areaIndex (3,6,7),true,(166111/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(61733/500000)⟩, ⟨areaIndex (3,7,9),true,(139789/1000000)⟩, ⟨areaIndex (2,3,6),false,(68939/100000)⟩,
   ⟨areaIndex (1,2,5),true,(36309/100000)⟩, ⟨areaIndex (4,6,8),true,(200319/1000000)⟩, ⟨areaIndex (3,4,7),true,(403693/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[8, 5, 196, 23, 243, 242, 239],⟨areaIndex (0,1,7),true,(54509/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[2, 28, 189, 190, 202, 13, 194],⟨areaIndex (2,8,9),true,(123281/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 214, 25],⟨areaIndex (1,2,3),true,(363569/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 9, 197],⟨areaIndex (1,2,8),true,(344027/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[216, 26, 11],⟨areaIndex (1,3,9),true,(326991/1000000)⟩⟩, .regular ⟨.polynomial 36,[213, 9, 5],⟨areaIndex (1,5,7),true,(352681/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 37, 15, 210, 141],⟨areaIndex (1,2,4),true,(66481/200000)⟩⟩, .regular ⟨.polynomial 39,[249, 18, 237, 219, 177],⟨areaIndex (0,3,7),true,(84351/500000)⟩⟩,
   .regular ⟨.polynomial 40,[212, 194, 38, 199, 153],⟨areaIndex (2,4,5),true,(68101/500000)⟩⟩, .regular ⟨.polynomial 6,[0, 174, 195, 27, 207, 239, 186],⟨areaIndex (2,4,6),true,(146469/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 236, 214, 249, 3, 175, 180],⟨areaIndex (0,2,6),true,(39007/250000)⟩⟩, .regular ⟨.polynomial 12,[211, 175, 205, 225, 25, 223, 184],⟨areaIndex (4,7,8),true,(217793/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(217793/1000000)⟩, ⟨areaIndex (0,2,6),true,(39007/250000)⟩, ⟨areaIndex (2,4,6),true,(146469/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(68101/500000)⟩, ⟨areaIndex (0,3,7),true,(84351/500000)⟩, ⟨areaIndex (1,2,4),true,(66481/200000)⟩,
   ⟨areaIndex (1,5,7),true,(352681/1000000)⟩, ⟨areaIndex (1,3,9),true,(326991/1000000)⟩, ⟨areaIndex (1,2,8),true,(344027/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(363569/1000000)⟩, ⟨areaIndex (2,8,9),true,(123281/1000000)⟩, ⟨areaIndex (0,1,7),true,(54509/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 13,[36, 176, 206, 225, 25, 224, 185],⟨areaIndex (5,7,8),true,(243659/1000000)⟩⟩, .regular ⟨.polynomial 49,[207, 8, 11, 225, 206, 177, 186],⟨areaIndex (7,8,9),true,(24781/250000)⟩⟩,
   .regular ⟨.polynomial 41,[256, 214, 244, 17, 255, 37, 184],⟨areaIndex (0,2,7),true,(8719/62500)⟩⟩, .regular ⟨.polynomial 42,[206, 0, 242, 38, 244, 215, 193],⟨areaIndex (2,5,7),true,(11521/100000)⟩⟩,
   .regular ⟨.polynomial 15,[246, 210, 206, 1, 244, 216, 183],⟨areaIndex (2,3,7),true,(143069/1000000)⟩⟩, .regular ⟨.polynomial 50,[16, 15, 237, 13, 253, 211, 136],⟨areaIndex (1,7,9),true,(47169/500000)⟩⟩,
   .regular ⟨.polynomial 52,[15, 202, 231, 32, 27, 208, 153],⟨areaIndex (1,4,8),true,(213199/500000)⟩⟩, .regular ⟨.polynomial 20,[16, 205, 223, 227, 233, 217, 191],⟨areaIndex (3,5,6),true,(142249/500000)⟩⟩,
   .regular ⟨.polynomial 43,[34, 228, 1, 218, 16, 206, 192],⟨areaIndex (5,6,8),true,(188073/1000000)⟩⟩, .regular ⟨.polynomial 51,[6, 13, 4],⟨areaIndex (0,2,3),true,(18051/40000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 24, 216],⟨areaIndex (0,2,8),true,(398741/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 243, 30],⟨areaIndex (0,3,9),true,(401491/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(401491/1000000)⟩, ⟨areaIndex (0,2,8),true,(398741/1000000)⟩, ⟨areaIndex (0,2,3),true,(18051/40000)⟩,
   ⟨areaIndex (5,6,8),true,(188073/1000000)⟩, ⟨areaIndex (3,5,6),true,(142249/500000)⟩, ⟨areaIndex (1,4,8),true,(213199/500000)⟩,
   ⟨areaIndex (1,7,9),true,(47169/500000)⟩, ⟨areaIndex (2,3,7),true,(143069/1000000)⟩, ⟨areaIndex (2,5,7),true,(11521/100000)⟩,
   ⟨areaIndex (0,2,7),true,(8719/62500)⟩, ⟨areaIndex (7,8,9),true,(24781/250000)⟩, ⟨areaIndex (5,7,8),true,(243659/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 24,[27, 236, 7],⟨areaIndex (1,2,3),true,(36363/100000)⟩⟩, .regular ⟨.polynomial 26,[225, 219, 13],⟨areaIndex (2,4,8),true,(403793/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 220, 13],⟨areaIndex (2,5,8),true,(451869/1000000)⟩⟩, .regular ⟨.polynomial 46,[11, 220, 210],⟨areaIndex (2,5,9),true,(30121/100000)⟩⟩,
   .regular ⟨.polynomial 28,[218, 216, 16],⟨areaIndex (3,4,7),true,(403793/1000000)⟩⟩, .support 47 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [3, 114] ⟨areaIndex (4,6,8),true,(12523/62500)⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (1,2,5),true,(36363/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 6,2,3, true⟩,[212, 21, 257, 20, 213, 199],⟨areaIndex (2,3,6),false,(689341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[151, 226, 34, 17, 8, 233, 219],⟨areaIndex (3,7,9),true,(13987/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[210, 222, 256, 261, 32, 245, 27],⟨areaIndex (1,7,8),true,(12353/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,3,7, true⟩,[201, 4, 255, 260, 26, 5, 222],⟨areaIndex (3,6,7),true,(166177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[201, 14, 256, 165, 34, 29, 1],⟨areaIndex (1,6,7),true,(36453/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(36453/250000)⟩, ⟨areaIndex (3,6,7),true,(166177/1000000)⟩, ⟨areaIndex (1,7,8),true,(12353/100000)⟩,
   ⟨areaIndex (3,7,9),true,(13987/100000)⟩, ⟨areaIndex (2,3,6),false,(689341/1000000)⟩, ⟨areaIndex (1,2,5),true,(36363/100000)⟩,
   ⟨areaIndex (4,6,8),true,(12523/62500)⟩, ⟨areaIndex (3,4,7),true,(403793/1000000)⟩, ⟨areaIndex (2,5,9),true,(30121/100000)⟩,
   ⟨areaIndex (2,5,8),true,(451869/1000000)⟩, ⟨areaIndex (2,4,8),true,(403793/1000000)⟩, ⟨areaIndex (1,2,3),true,(36363/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[210, 22, 256, 38, 279, 32, 251],⟨areaIndex (1,2,7),true,(399/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[210, 20, 249, 0, 274, 14, 265],⟨areaIndex (0,7,8),true,(83197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[206, 9, 238, 21, 173, 229],⟨areaIndex (3,5,7),false,(639181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[207, 10, 239, 22, 237, 19, 225],⟨areaIndex (5,6,7),true,(113973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[8, 5, 236, 23, 283, 282, 279],⟨areaIndex (0,1,7),true,(109019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[2, 28, 229, 230, 242, 13, 234],⟨areaIndex (2,8,9),true,(61647/500000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 254, 25],⟨areaIndex (1,2,3),true,(363749/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 9, 237],⟨areaIndex (1,2,8),true,(34421/100000)⟩⟩,
   .regular ⟨.polynomial 48,[256, 26, 11],⟨areaIndex (1,3,9),true,(40901/125000)⟩⟩, .regular ⟨.polynomial 36,[253, 9, 5],⟨areaIndex (1,5,7),true,(70557/200000)⟩⟩,
   .regular ⟨.polynomial 39,[288, 17, 276, 258, 216],⟨areaIndex (0,3,7),true,(84363/500000)⟩⟩, .regular ⟨.polynomial 40,[251, 233, 37, 238, 192],⟨areaIndex (2,4,5),true,(136237/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(136237/1000000)⟩, ⟨areaIndex (0,3,7),true,(84363/500000)⟩, ⟨areaIndex (1,5,7),true,(70557/200000)⟩,
   ⟨areaIndex (1,3,9),true,(40901/125000)⟩, ⟨areaIndex (1,2,8),true,(34421/100000)⟩, ⟨areaIndex (1,2,3),true,(363749/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(61647/500000)⟩, ⟨areaIndex (0,1,7),true,(109019/1000000)⟩, ⟨areaIndex (5,6,7),true,(113973/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(639181/1000000)⟩, ⟨areaIndex (0,7,8),true,(83197/500000)⟩, ⟨areaIndex (1,2,7),true,(399/3125)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 6,[0, 213, 234, 26, 246, 278, 225],⟨areaIndex (2,4,6),true,(7327/50000)⟩⟩, .regular ⟨.polynomial 12,[249, 213, 243, 263, 23, 261, 222],⟨areaIndex (4,7,8),true,(217811/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[34, 214, 244, 263, 23, 262, 223],⟨areaIndex (5,7,8),true,(48743/200000)⟩⟩, .regular ⟨.polynomial 49,[245, 6, 9, 263, 244, 215, 224],⟨areaIndex (7,8,9),true,(24791/250000)⟩⟩,
   .regular ⟨.polynomial 41,[294, 252, 282, 15, 293, 35, 222],⟨areaIndex (0,2,7),true,(34901/250000)⟩⟩, .regular ⟨.polynomial 42,[244, 0, 280, 36, 282, 253, 231],⟨areaIndex (2,5,7),true,(115229/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[284, 248, 244, 1, 282, 254, 221],⟨areaIndex (2,3,7),true,(35771/250000)⟩⟩, .regular ⟨.polynomial 50,[14, 13, 275, 11, 291, 249, 174],⟨areaIndex (1,7,9),true,(94369/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 240, 269, 30, 25, 246, 191],⟨areaIndex (1,4,8),true,(426559/1000000)⟩⟩, .regular ⟨.polynomial 20,[14, 243, 261, 265, 271, 255, 229],⟨areaIndex (3,5,6),true,(284527/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[32, 266, 1, 256, 14, 244, 230],⟨areaIndex (5,6,8),true,(11759/62500)⟩⟩, .regular ⟨.polynomial 51,[6, 12, 4],⟨areaIndex (0,2,3),true,(225707/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(225707/500000)⟩, ⟨areaIndex (5,6,8),true,(11759/62500)⟩, ⟨areaIndex (3,5,6),true,(284527/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(426559/1000000)⟩, ⟨areaIndex (1,7,9),true,(94369/1000000)⟩, ⟨areaIndex (2,3,7),true,(35771/250000)⟩,
   ⟨areaIndex (2,5,7),true,(115229/1000000)⟩, ⟨areaIndex (0,2,7),true,(34901/250000)⟩, ⟨areaIndex (7,8,9),true,(24791/250000)⟩,
   ⟨areaIndex (5,7,8),true,(48743/200000)⟩, ⟨areaIndex (4,7,8),true,(217811/1000000)⟩, ⟨areaIndex (2,4,6),true,(7327/50000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 44,[7, 22, 254],⟨areaIndex (0,2,8),true,(199499/500000)⟩⟩, .regular ⟨.polynomial 23,[14, 281, 28],⟨areaIndex (0,3,9),true,(100399/250000)⟩⟩,
   .regular ⟨.polynomial 24,[25, 274, 7],⟨areaIndex (1,2,3),true,(90941/250000)⟩⟩, .regular ⟨.polynomial 26,[263, 257, 13],⟨areaIndex (2,4,8),true,(403811/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 258, 13],⟨areaIndex (2,5,8),true,(56493/125000)⟩⟩, .regular ⟨.polynomial 46,[11, 258, 248],⟨areaIndex (2,5,9),true,(301229/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[256, 254, 16],⟨areaIndex (3,4,7),true,(403811/1000000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(90941/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[187, 262, 30, 15, 6, 269, 255],⟨areaIndex (3,7,9),true,(69943/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[246, 258, 292, 297, 28, 281, 23],⟨areaIndex (1,7,8),true,(61771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[236, 11, 291, 200, 29, 24, 0],⟨areaIndex (1,6,7),true,(145829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[245, 19, 291, 33, 314, 27, 286],⟨areaIndex (1,2,7),true,(25541/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(25541/200000)⟩, ⟨areaIndex (1,6,7),true,(145829/1000000)⟩, ⟨areaIndex (1,7,8),true,(61771/500000)⟩,
   ⟨areaIndex (3,7,9),true,(69943/500000)⟩, ⟨areaIndex (1,2,5),true,(90941/250000)⟩, ⟨areaIndex (3,4,7),true,(403811/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(301229/1000000)⟩, ⟨areaIndex (2,5,8),true,(56493/125000)⟩, ⟨areaIndex (2,4,8),true,(403811/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(90941/250000)⟩, ⟨areaIndex (0,3,9),true,(100399/250000)⟩, ⟨areaIndex (0,2,8),true,(199499/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[245, 17, 284, 0, 309, 11, 300],⟨areaIndex (0,7,8),true,(83221/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[241, 6, 273, 18, 208, 264],⟨areaIndex (3,5,7),false,(639163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[242, 7, 274, 19, 272, 16, 260],⟨areaIndex (5,6,7),true,(14247/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[1, 24, 263, 264, 276, 9, 268],⟨areaIndex (2,8,9),true,(123297/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 288, 21],⟨areaIndex (1,2,3),true,(363789/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 7, 271],⟨areaIndex (1,2,8),true,(344247/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[290, 22, 9],⟨areaIndex (1,3,9),true,(65451/200000)⟩⟩, .regular ⟨.polynomial 36,[287, 8, 4],⟨areaIndex (1,5,7),true,(70561/200000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 32, 12, 284, 215],⟨areaIndex (1,2,4),true,(16649/50000)⟩⟩, .regular ⟨.polynomial 39,[323, 14, 311, 293, 251],⟨areaIndex (0,3,7),true,(16873/100000)⟩⟩,
   .regular ⟨.polynomial 40,[286, 268, 33, 273, 227],⟨areaIndex (2,4,5),true,(17031/125000)⟩⟩, .regular ⟨.polynomial 6,[0, 248, 269, 23, 281, 313, 260],⟨areaIndex (2,4,6),true,(146557/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(146557/1000000)⟩, ⟨areaIndex (2,4,5),true,(17031/125000)⟩, ⟨areaIndex (0,3,7),true,(16873/100000)⟩,
   ⟨areaIndex (1,2,4),true,(16649/50000)⟩, ⟨areaIndex (1,5,7),true,(70561/200000)⟩, ⟨areaIndex (1,3,9),true,(65451/200000)⟩,
   ⟨areaIndex (1,2,8),true,(344247/1000000)⟩, ⟨areaIndex (1,2,3),true,(363789/1000000)⟩, ⟨areaIndex (2,8,9),true,(123297/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(14247/125000)⟩, ⟨areaIndex (3,5,7),false,(639163/1000000)⟩, ⟨areaIndex (0,7,8),true,(83221/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 9,[7, 310, 288, 323, 3, 249, 254],⟨areaIndex (0,2,6),true,(156129/1000000)⟩⟩, .regular ⟨.polynomial 12,[285, 249, 279, 299, 21, 297, 258],⟨areaIndex (4,7,8),true,(108907/500000)⟩⟩,
   .regular ⟨.polynomial 13,[32, 250, 280, 299, 21, 298, 259],⟨areaIndex (5,7,8),true,(60933/250000)⟩⟩, .regular ⟨.polynomial 49,[281, 8, 11, 299, 280, 251, 260],⟨areaIndex (7,8,9),true,(99173/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[330, 288, 318, 16, 329, 33, 258],⟨areaIndex (0,2,7),true,(1117/8000)⟩⟩, .regular ⟨.polynomial 42,[280, 0, 316, 34, 318, 289, 267],⟨areaIndex (2,5,7),true,(115233/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[320, 284, 280, 1, 318, 290, 257],⟨areaIndex (2,3,7),true,(8943/62500)⟩⟩, .regular ⟨.polynomial 50,[50, 15, 311, 13, 327, 285, 210],⟨areaIndex (1,7,9),true,(151/1600)⟩⟩,
   .regular ⟨.polynomial 52,[15, 276, 305, 28, 24, 282, 227],⟨areaIndex (1,4,8),true,(426593/1000000)⟩⟩, .regular ⟨.polynomial 43,[29, 301, 0, 291, 15, 279, 265],⟨areaIndex (5,6,8),true,(94079/500000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 21, 288],⟨areaIndex (0,2,8),true,(399067/1000000)⟩⟩, .regular ⟨.polynomial 23,[13, 315, 26],⟨areaIndex (0,3,9),true,(25101/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(25101/62500)⟩, ⟨areaIndex (0,2,8),true,(399067/1000000)⟩, ⟨areaIndex (5,6,8),true,(94079/500000)⟩,
   ⟨areaIndex (1,4,8),true,(426593/1000000)⟩, ⟨areaIndex (1,7,9),true,(151/1600)⟩, ⟨areaIndex (2,3,7),true,(8943/62500)⟩,
   ⟨areaIndex (2,5,7),true,(115233/1000000)⟩, ⟨areaIndex (0,2,7),true,(1117/8000)⟩, ⟨areaIndex (7,8,9),true,(99173/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(60933/250000)⟩, ⟨areaIndex (4,7,8),true,(108907/500000)⟩, ⟨areaIndex (0,2,6),true,(156129/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 24,[24, 308, 5],⟨areaIndex (1,2,3),true,(363793/1000000)⟩⟩, .regular ⟨.polynomial 26,[297, 291, 11],⟨areaIndex (2,4,8),true,(201907/500000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 291, 281],⟨areaIndex (2,5,9),true,(301233/1000000)⟩⟩, .regular ⟨.polynomial 28,[289, 287, 13],⟨areaIndex (3,4,7),true,(201907/500000)⟩⟩,
   .support 47 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [2, 185] ⟨areaIndex (4,6,8),true,(200379/1000000)⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(363793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 6,2,3, true⟩,[283, 18, 328, 17, 284, 270],⟨areaIndex (2,3,6),false,(17233/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[222, 297, 30, 14, 7, 304, 290],⟨areaIndex (3,7,9),true,(139889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[281, 293, 327, 332, 63, 316, 24],⟨areaIndex (1,7,8),true,(15443/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,3,7, true⟩,[272, 4, 326, 331, 23, 5, 293],⟨areaIndex (3,6,7),true,(166191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[272, 12, 327, 236, 65, 26, 1],⟨areaIndex (1,6,7),true,(18229/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[281, 19, 327, 34, 350, 29, 322],⟨areaIndex (1,2,7),true,(12771/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(12771/100000)⟩, ⟨areaIndex (1,6,7),true,(18229/125000)⟩, ⟨areaIndex (3,6,7),true,(166191/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(15443/125000)⟩, ⟨areaIndex (3,7,9),true,(139889/1000000)⟩, ⟨areaIndex (2,3,6),false,(17233/25000)⟩,
   ⟨areaIndex (1,2,5),true,(363793/1000000)⟩, ⟨areaIndex (4,6,8),true,(200379/1000000)⟩, ⟨areaIndex (3,4,7),true,(201907/500000)⟩,
   ⟨areaIndex (2,5,9),true,(301233/1000000)⟩, ⟨areaIndex (2,4,8),true,(201907/500000)⟩, ⟨areaIndex (1,2,3),true,(363793/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[281, 17, 320, 0, 345, 13, 336],⟨areaIndex (0,7,8),true,(83227/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[277, 9, 309, 18, 244, 300],⟨areaIndex (3,5,7),false,(639159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[7, 4, 306, 19, 353, 352, 349],⟨areaIndex (0,1,7),true,(5451/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[1, 24, 299, 300, 312, 12, 304],⟨areaIndex (2,8,9),true,(61649/500000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 324, 21],⟨areaIndex (1,2,3),true,(181899/500000)⟩⟩, .regular ⟨.polynomial 35,[5, 8, 307],⟨areaIndex (1,2,8),true,(172127/500000)⟩⟩,
   .regular ⟨.polynomial 48,[326, 22, 10],⟨areaIndex (1,3,9),true,(10227/31250)⟩⟩, .regular ⟨.polynomial 36,[323, 8, 40],⟨areaIndex (1,5,7),true,(44101/125000)⟩⟩,
   .regular ⟨.polynomial 12,[316, 280, 310, 330, 18, 328, 289],⟨areaIndex (4,7,8),true,(43563/200000)⟩⟩, .regular ⟨.polynomial 49,[311, 2, 5, 329, 310, 281, 290],⟨areaIndex (7,8,9),true,(3967/40000)⟩⟩,
   .regular ⟨.polynomial 52,[5, 302, 331, 20, 16, 308, 253],⟨areaIndex (1,4,8),true,(426599/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 305, 323, 327, 333, 317, 291],⟨areaIndex (3,5,6),true,(56907/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(56907/200000)⟩, ⟨areaIndex (1,4,8),true,(426599/1000000)⟩, ⟨areaIndex (7,8,9),true,(3967/40000)⟩,
   ⟨areaIndex (4,7,8),true,(43563/200000)⟩, ⟨areaIndex (1,5,7),true,(44101/125000)⟩, ⟨areaIndex (1,3,9),true,(10227/31250)⟩,
   ⟨areaIndex (1,2,8),true,(172127/500000)⟩, ⟨areaIndex (1,2,3),true,(181899/500000)⟩, ⟨areaIndex (2,8,9),true,(61649/500000)⟩,
   ⟨areaIndex (0,1,7),true,(5451/50000)⟩, ⟨areaIndex (3,5,7),false,(639159/1000000)⟩, ⟨areaIndex (0,7,8),true,(83227/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 43,[22, 328, 1, 318, 6, 306, 292],⟨areaIndex (5,6,8),true,(188161/1000000)⟩⟩, .regular ⟨.polynomial 28,[311, 309, 4],⟨areaIndex (3,4,7),true,(80763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[288, 1, 343, 252, 11, 6, 17],⟨areaIndex (1,6,7),true,(72917/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[297, 5, 343, 14, 366, 9, 338],⟨areaIndex (1,2,7),true,(127711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[292, 2, 324, 33, 322, 4, 310],⟨areaIndex (5,6,7),true,(113977/1000000)⟩⟩, .regular ⟨.polynomial 36,[333, 2, 0],⟨areaIndex (1,5,7),true,(352811/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[368, 326, 356, 2, 367, 35, 296],⟨areaIndex (0,2,7),true,(139631/1000000)⟩⟩, .regular ⟨.polynomial 15,[357, 321, 317, 0, 355, 327, 294],⟨areaIndex (2,3,7),true,(143089/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 340, 0],⟨areaIndex (1,2,3),true,(1819/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[306, 318, 352, 357, 18, 341, 3],⟨areaIndex (1,7,8),true,(24709/200000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 0, 324],⟨areaIndex (1,2,8),true,(5379/15625)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(5379/15625)⟩, ⟨areaIndex (1,7,8),true,(24709/200000)⟩, ⟨areaIndex (1,2,3),true,(1819/5000)⟩,
   ⟨areaIndex (2,3,7),true,(143089/1000000)⟩, ⟨areaIndex (0,2,7),true,(139631/1000000)⟩, ⟨areaIndex (1,5,7),true,(352811/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(113977/1000000)⟩, ⟨areaIndex (1,2,7),true,(127711/1000000)⟩, ⟨areaIndex (1,6,7),true,(72917/500000)⟩,
   ⟨areaIndex (3,4,7),true,(80763/200000)⟩, ⟨areaIndex (5,6,8),true,(188161/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(121527/1000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(1819/5000)⟩,
   ⟨areaIndex (1,2,4),false,(46447/80000)⟩, ⟨areaIndex (1,2,8),true,(5379/15625)⟩, ⟨areaIndex (1,7,8),true,(24709/200000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhllStage1
