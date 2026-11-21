module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppmmpmHp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((756997/2000000),(318567/500000)), ((149637/1000000),(57867/100000)), ((78003/125000),(880739/1000000)), ((254817/500000),(907/1000)), ((78003/125000),(880739/1000000)), ((363709/500000),(1)), ((149637/1000000),(675709/1000000)), ((127201/1000000),(26569/50000)), ((356969/1000000),(787739/1000000)), ((241011/1000000),(644421/1000000)), ((149637/1000000),(57959/100000)), ((589679/1000000),(223271/250000)), ((779289/1000000),(1)), ((127201/1000000),(551901/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (0,4,6) false,
   Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true,
   Bracket.fact (3,5,7) true, Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) false,
   Bracket.fact (5,6,9) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (0,3,6) false, Bracket.fact (0,6,9) true, Bracket.fact (1,4,6) true,
   Bracket.fact (0,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,6),false,(768708118461/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(800325123/1000000000)⟩, ⟨areaIndex (3,5,7),false,(725790883/1000000000)⟩,
   ⟨areaIndex (2,5,9),false,(90046933703/125000000000)⟩, ⟨areaIndex (2,4,5),false,(880739/1000000)⟩, ⟨areaIndex (2,3,9),false,(36648213603/125000000000)⟩,
   ⟨areaIndex (2,3,5),false,(117745721/125000000)⟩, ⟨areaIndex (1,8,9),false,(189861397373/250000000000)⟩, ⟨areaIndex (1,4,9),false,(790020499213/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(880739/1000000)⟩, ⟨areaIndex (1,3,8),false,(9567700159/12500000000)⟩, ⟨areaIndex (1,3,5),false,(986083759/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(304299627821/500000000000)⟩, ⟨areaIndex (0,5,9),false,(1243003/2000000)⟩, ⟨areaIndex (0,4,9),false,(337131603541/400000000000)⟩,
   ⟨areaIndex (0,4,5),false,(1094761219217/2000000000000)⟩, ⟨areaIndex (0,3,9),false,(779799/1000000)⟩, ⟨areaIndex (0,3,5),false,(1243003/2000000)⟩,
   ⟨areaIndex (0,2,4),false,(880739/1000000)⟩, ⟨areaIndex (0,2,3),false,(437407755487/500000000000)⟩, ⟨areaIndex (0,1,9),false,(624379989579/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(385564215123/500000000000)⟩, ⟨areaIndex (0,1,3),false,(39664867911/50000000000)⟩, ⟨areaIndex (0,1,2),false,(116452485417/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(119261/1000000)⟩, ⟨areaIndex (1,6,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(247357321383/500000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(165803468993/500000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(78003/125000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,6) true false
      [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6])] (768708118461/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (800325123/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (725790883/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (90046933703/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (880739/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (36648213603/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (117745721/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (189861397373/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (790020499213/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (880739/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (9567700159/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (986083759/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (304299627821/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (1243003/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (337131603541/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (1094761219217/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (779799/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (1243003/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (880739/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (437407755487/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (624379989579/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (385564215123/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (39664867911/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (116452485417/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (119261/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (247357321383/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (165803468993/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (78003/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,2,4,6⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,0,1,5,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 1 3 5 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 4 3 5 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 4 3 5 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 8 1 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 3 2 5 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 4 0 5 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 7 0 2 4 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 5 0 4 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 4 7 0 1 3 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 8 0 1 3 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 0 2 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,3,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,4,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,5,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,7,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,3,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,5,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (4,5,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[(0,1,7),(0,1,2)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,2,7)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 2) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[(0,1,7),(1,7,8)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def relation38 : Relation := .fan (0,4,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (0,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,4) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,4,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,5,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,8,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (3,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (3,5,9) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (4,5,7) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 5 8 1 3 4 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 7 9 0 1 2 3

def clause52 : Clause := [(relation52.index facts false).getD []]

def terms53 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation54 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,3,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 28],⟨areaIndex (1,7,8),false,(193117/500000)⟩⟩, .regular ⟨.polynomial 1,[14, 66, 28],⟨areaIndex (0,5,7),false,(217751/500000)⟩⟩,
   .regular ⟨.polynomial 2,[85, 58, 84, 62, 22],⟨areaIndex (1,2,3),true,(117221/1000000)⟩⟩, .regular ⟨.polynomial 3,[85, 58, 84, 62, 14],⟨areaIndex (0,1,4),true,(37449/100000)⟩⟩,
   .regular ⟨.polynomial 4,[85, 58, 83, 59, 25],⟨areaIndex (1,5,7),true,(190207/1000000)⟩⟩, .regular ⟨.polynomial 5,[57, 49, 55, 54, 11],⟨areaIndex (2,4,9),true,(51921/500000)⟩⟩,
   .regular ⟨.polynomial 6,[88, 56, 80, 3, 25],⟨areaIndex (1,3,9),true,(55581/500000)⟩⟩, .regular ⟨.polynomial 7,[89, 48, 83, 66, 18],⟨areaIndex (0,3,4),true,(18049/125000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 45, 65, 59, 19],⟨areaIndex (2,3,7),true,(98619/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 42, 82, 63, 18],⟨areaIndex (0,4,7),true,(148091/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[83, 55, 80, 59, 10],⟨areaIndex (0,2,5),true,(23543/200000)⟩⟩, .regular ⟨.polynomial 11,[62, 37, 55, 47, 12],⟨areaIndex (2,5,8),true,(22613/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(22613/200000)⟩, ⟨areaIndex (0,2,5),true,(23543/200000)⟩, ⟨areaIndex (0,4,7),true,(148091/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(98619/1000000)⟩, ⟨areaIndex (0,3,4),true,(18049/125000)⟩, ⟨areaIndex (1,3,9),true,(55581/500000)⟩,
   ⟨areaIndex (2,4,9),true,(51921/500000)⟩, ⟨areaIndex (1,5,7),true,(190207/1000000)⟩, ⟨areaIndex (0,1,4),true,(37449/100000)⟩,
   ⟨areaIndex (1,2,3),true,(117221/1000000)⟩, ⟨areaIndex (0,5,7),false,(217751/500000)⟩, ⟨areaIndex (1,7,8),false,(193117/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[91, 39, 77, 7, 10],⟨areaIndex (1,7,9),true,(100197/1000000)⟩⟩, .regular ⟨.polynomial 13,[41, 95, 47, 94, 49, 92, 15],⟨areaIndex (0,1,8),true,(136593/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 86, 42, 6, 50, 4, 29],⟨areaIndex (3,7,8),true,(48547/500000)⟩⟩, .regular ⟨.polynomial 15,[51, 86, 41, 7, 50, 87, 30],⟨areaIndex (3,8,9),true,(64137/500000)⟩⟩,
   .regular ⟨.polynomial 16,[75, 85, 57, 2, 74, 88, 25],⟨areaIndex (0,3,8),true,(23433/200000)⟩⟩, .regular ⟨.polynomial 17,[45, 14, 60, 75, 5, 74, 27],⟨areaIndex (2,5,7),true,(112303/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[45, 14, 83, 73, 86, 72, 26],⟨areaIndex (0,5,7),true,(33791/250000)⟩⟩, .regular ⟨.polynomial 19,[68, 98, 92, 80, 8, 73, 37],⟨areaIndex (1,5,7),true,(52347/200000)⟩⟩,
   .regular ⟨.polynomial 20,[92, 55, 84, 61, 91, 56, 37],⟨areaIndex (4,8,9),true,(66559/500000)⟩⟩, .regular ⟨.polynomial 21,[103, 54, 97, 75, 102, 61, 32],⟨areaIndex (0,4,7),true,(115721/500000)⟩⟩,
   .regular ⟨.polynomial 22,[104, 48, 15, 91, 100, 58, 38],⟨areaIndex (1,5,8),true,(64649/500000)⟩⟩, .regular ⟨.polynomial 23,[100, 51, 96, 66, 12, 53, 27],⟨areaIndex (0,7,8),true,(107783/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(107783/1000000)⟩, ⟨areaIndex (1,5,8),true,(64649/500000)⟩, ⟨areaIndex (0,4,7),true,(115721/500000)⟩,
   ⟨areaIndex (4,8,9),true,(66559/500000)⟩, ⟨areaIndex (1,5,7),true,(52347/200000)⟩, ⟨areaIndex (0,5,7),true,(33791/250000)⟩,
   ⟨areaIndex (2,5,7),true,(112303/1000000)⟩, ⟨areaIndex (0,3,8),true,(23433/200000)⟩, ⟨areaIndex (3,8,9),true,(64137/500000)⟩,
   ⟨areaIndex (3,7,8),true,(48547/500000)⟩, ⟨areaIndex (0,1,8),true,(136593/1000000)⟩, ⟨areaIndex (1,7,9),true,(100197/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[7, 93, 60],⟨areaIndex (0,3,5),true,(60633/200000)⟩⟩, .regular ⟨.polynomial 25,[3, 90, 54],⟨areaIndex (0,4,9),true,(208721/500000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 91, 53],⟨areaIndex (0,5,9),true,(80291/250000)⟩⟩, .regular ⟨.polynomial 27,[3, 92, 51],⟨areaIndex (0,8,9),true,(293783/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[39, 5, 64],⟨areaIndex (1,3,8),false,(381893/500000)⟩⟩, .regular ⟨.polynomial 29,[9, 16, 56],⟨areaIndex (1,5,9),true,(113733/250000)⟩⟩,
   .regular ⟨.polynomial 30,[66, 15, 58],⟨areaIndex (3,5,7),true,(141547/500000)⟩⟩, .regular ⟨.polynomial 31,[67, 15, 57],⟨areaIndex (3,5,9),true,(157137/500000)⟩⟩,
   .regular ⟨.polynomial 32,[64, 11, 58],⟨areaIndex (4,5,9),true,(159559/500000)⟩⟩, .support 33 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [112, 56] ⟨areaIndex (0,2,7),true,(3799/25000)⟩,
   .support 34 ⟨areaIndex (0,1,7), areaIndex (1,7,8), areaIndex (0,1,8), (1023/1000)⟩ [113, 33] ⟨areaIndex (0,1,8),true,(173663/1000000)⟩, .regular ⟨.polynomial 35,[108],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(173663/1000000)⟩, ⟨areaIndex (0,2,7),true,(3799/25000)⟩,
   ⟨areaIndex (4,5,9),true,(159559/500000)⟩, ⟨areaIndex (3,5,9),true,(157137/500000)⟩, ⟨areaIndex (3,5,7),true,(141547/500000)⟩,
   ⟨areaIndex (1,5,9),true,(113733/250000)⟩, ⟨areaIndex (1,3,8),false,(381893/500000)⟩, ⟨areaIndex (0,8,9),true,(293783/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(80291/250000)⟩, ⟨areaIndex (0,4,9),true,(208721/500000)⟩, ⟨areaIndex (0,3,5),true,(60633/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[77],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 36,[88],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 37,[87],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, true⟩,[61, 96, 114, 118, 56, 50],⟨areaIndex (3,5,7),false,(596541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,4,9, false⟩,[60, 93, 106, 120, 54, 48],⟨areaIndex (4,6,9),false,(354713/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[60, 32, 116, 7, 113, 87, 80],⟨areaIndex (4,7,8),true,(112773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[57, 74, 111, 114, 124, 101, 100],⟨areaIndex (1,3,8),true,(420017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[58, 75, 112, 115, 122, 97, 23],⟨areaIndex (1,7,8),true,(153269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[59, 76, 113, 116, 119, 84, 13],⟨areaIndex (3,7,8),true,(7831/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[58, 72, 110, 26, 123, 15],⟨areaIndex (1,7,9),true,(109823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[59, 73, 111, 27, 38, 87, 84],⟨areaIndex (3,4,7),true,(10069/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[60, 74, 112, 28, 21, 14],⟨areaIndex (4,7,9),true,(110217/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(110217/1000000)⟩, ⟨areaIndex (3,4,7),true,(10069/100000)⟩, ⟨areaIndex (1,7,9),true,(109823/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(7831/62500)⟩, ⟨areaIndex (1,7,8),true,(153269/1000000)⟩, ⟨areaIndex (1,3,8),true,(420017/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(112773/1000000)⟩, ⟨areaIndex (4,6,9),false,(354713/500000)⟩, ⟨areaIndex (3,5,7),false,(596541/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[60, 1, 102, 105, 60],⟨areaIndex (1,3,7),false,(41491/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[60, 85, 26, 6, 46, 100],⟨areaIndex (2,3,8),true,(15333/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[21, 5, 6, 107, 110, 100, 92],⟨areaIndex (2,7,9),true,(115647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[59, 3, 5, 105, 16, 123, 23],⟨areaIndex (0,7,8),true,(127889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[59, 76, 6, 8, 111, 91, 90],⟨areaIndex (3,4,7),true,(115777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[16, 89, 41, 3, 105, 57],⟨areaIndex (2,4,8),false,(332887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[17, 90, 42, 4, 59, 57],⟨areaIndex (2,8,9),false,(593259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[59, 88, 37, 102, 105, 93, 23],⟨areaIndex (3,7,9),true,(23273/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[60, 88, 44, 102, 17, 18],⟨areaIndex (3,4,8),false,(133359/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[61, 89, 45, 103, 107, 95, 25],⟨areaIndex (3,8,9),true,(32619/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 16, 101, 105, 107, 46],⟨areaIndex (2,5,7),true,(3523/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[5, 17, 102, 106, 20, 2],⟨areaIndex (3,4,7),false,(257769/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(257769/1000000)⟩, ⟨areaIndex (2,5,7),true,(3523/31250)⟩, ⟨areaIndex (3,8,9),true,(32619/200000)⟩,
   ⟨areaIndex (3,4,8),false,(133359/500000)⟩, ⟨areaIndex (3,7,9),true,(23273/200000)⟩, ⟨areaIndex (2,8,9),false,(593259/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(332887/500000)⟩, ⟨areaIndex (3,4,7),true,(115777/1000000)⟩, ⟨areaIndex (0,7,8),true,(127889/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(115647/1000000)⟩, ⟨areaIndex (2,3,8),true,(15333/50000)⟩, ⟨areaIndex (1,3,7),false,(41491/100000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[5, 84, 9, 103, 24, 129, 33],⟨areaIndex (0,5,7),true,(39481/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[21, 89, 16, 97, 143, 142, 140],⟨areaIndex (0,1,8),true,(53923/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[22, 90, 17, 98, 73, 13],⟨areaIndex (1,3,8),false,(74331/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[23, 91, 18, 99, 114, 4],⟨areaIndex (2,5,8),true,(125769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[24, 92, 19, 100, 26, 4],⟨areaIndex (3,4,8),false,(31347/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[66, 91, 7, 101, 117, 69, 59],⟨areaIndex (2,4,8),false,(325063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[25, 91, 18, 97, 129, 128, 126],⟨areaIndex (1,2,7),true,(117383/1000000)⟩⟩, .regular ⟨.polynomial 0,[23, 95],⟨areaIndex (1,3,5),true,(753119/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[46, 133, 20],⟨areaIndex (0,4,9),true,(434659/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 134, 96],⟨areaIndex (0,5,9),true,(85981/250000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 135, 94],⟨areaIndex (0,8,9),true,(313889/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 125, 118],⟨areaIndex (1,2,4),true,(303383/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(303383/1000000)⟩, ⟨areaIndex (0,8,9),true,(313889/1000000)⟩, ⟨areaIndex (0,5,9),true,(85981/250000)⟩,
   ⟨areaIndex (0,4,9),true,(434659/1000000)⟩, ⟨areaIndex (1,3,5),true,(753119/1000000)⟩, ⟨areaIndex (1,2,7),true,(117383/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(325063/500000)⟩, ⟨areaIndex (3,4,8),false,(31347/125000)⟩, ⟨areaIndex (2,5,8),true,(125769/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(74331/100000)⟩, ⟨areaIndex (0,1,8),true,(53923/250000)⟩, ⟨areaIndex (0,5,7),true,(39481/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 41,[129, 126, 19],⟨areaIndex (1,3,4),true,(301777/1000000)⟩⟩, .regular ⟨.polynomial 42,[120, 116, 31],⟨areaIndex (2,4,8),true,(298773/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 23, 101],⟨areaIndex (2,5,9),true,(321383/1000000)⟩⟩, .regular ⟨.polynomial 44,[118, 24, 99],⟨areaIndex (2,8,9),true,(301647/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[112, 31, 104],⟨areaIndex (3,5,7),true,(4864/15625)⟩⟩, .regular ⟨.polynomial 46,[113, 19, 103],⟨areaIndex (3,5,9),true,(69819/200000)⟩⟩,
   .regular ⟨.polynomial 47,[110, 36, 106],⟨areaIndex (4,5,7),true,(298773/1000000)⟩⟩, .regular ⟨.polynomial 2,[162, 72, 161, 139, 99],⟨areaIndex (1,2,3),true,(119927/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[132, 5, 130, 129, 43],⟨areaIndex (2,4,9),true,(56709/500000)⟩⟩, .regular ⟨.polynomial 48,[130, 124, 128, 17, 15],⟨areaIndex (2,5,7),true,(117267/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 5, 139, 133, 93],⟨areaIndex (2,3,7),true,(6457/62500)⟩⟩, .regular ⟨.polynomial 49,[134, 111, 1, 119, 43],⟨areaIndex (2,5,8),true,(5059/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(5059/40000)⟩, ⟨areaIndex (2,3,7),true,(6457/62500)⟩, ⟨areaIndex (2,5,7),true,(117267/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(56709/500000)⟩, ⟨areaIndex (1,2,3),true,(119927/1000000)⟩, ⟨areaIndex (4,5,7),true,(298773/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(69819/200000)⟩, ⟨areaIndex (3,5,7),true,(4864/15625)⟩, ⟨areaIndex (2,8,9),true,(301647/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(321383/1000000)⟩, ⟨areaIndex (2,4,8),true,(298773/1000000)⟩, ⟨areaIndex (1,3,4),true,(301777/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 50,[62, 111, 149, 5, 82],⟨areaIndex (4,7,9),true,(4529/40000)⟩⟩, .regular ⟨.polynomial 16,[12, 154, 126, 23, 17, 157, 94],⟨areaIndex (0,3,8),true,(26833/200000)⟩⟩,
   .regular ⟨.polynomial 17,[114, 6, 129, 18, 2, 143, 23],⟨areaIndex (2,5,7),true,(1954/15625)⟩⟩, .regular ⟨.polynomial 19,[136, 166, 160, 20, 51, 141, 105],⟨areaIndex (1,5,7),true,(286489/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[160, 10, 17, 129, 19, 124, 105],⟨areaIndex (4,8,9),true,(20531/125000)⟩⟩, .regular ⟨.polynomial 21,[171, 10, 64, 143, 170, 36, 100],⟨areaIndex (0,4,7),true,(124893/500000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 118, 144, 126, 147, 122, 30],⟨areaIndex (1,5,8),true,(10999/62500)⟩⟩, .regular ⟨.polynomial 23,[168, 119, 164, 134, 55, 49, 95],⟨areaIndex (0,7,8),true,(131077/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[175, 36, 12, 157, 174, 41, 111],⟨areaIndex (1,7,9),true,(116863/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 162, 129],⟨areaIndex (0,3,5),true,(64033/200000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 159, 9],⟨areaIndex (0,4,9),true,(456011/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 160, 119],⟨areaIndex (0,8,9),true,(317077/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(317077/1000000)⟩, ⟨areaIndex (0,4,9),true,(456011/1000000)⟩, ⟨areaIndex (0,3,5),true,(64033/200000)⟩,
   ⟨areaIndex (1,7,9),true,(116863/1000000)⟩, ⟨areaIndex (0,7,8),true,(131077/1000000)⟩, ⟨areaIndex (1,5,8),true,(10999/62500)⟩,
   ⟨areaIndex (0,4,7),true,(124893/500000)⟩, ⟨areaIndex (4,8,9),true,(20531/125000)⟩, ⟨areaIndex (1,5,7),true,(286489/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(1954/15625)⟩, ⟨areaIndex (0,3,8),true,(26833/200000)⟩, ⟨areaIndex (4,7,9),true,(4529/40000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[107, 5, 132],⟨areaIndex (1,3,8),false,(7171/10000)⟩⟩, .regular ⟨.polynomial 32,[129, 8, 123],⟨areaIndex (4,5,9),true,(43781/125000)⟩⟩,
   .support 53 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [26, 110] ⟨areaIndex (1,2,3),true,(24579/200000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[118, 16, 174, 65, 171, 25, 138],⟨areaIndex (4,7,8),true,(919/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[115, 132, 169, 172, 182, 27, 32],⟨areaIndex (1,3,8),true,(222549/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[116, 133, 170, 173, 180, 155, 13],⟨areaIndex (1,7,8),true,(6299/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[117, 134, 171, 174, 177, 49, 25],⟨areaIndex (3,7,8),true,(66979/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[116, 130, 168, 42, 8, 5],⟨areaIndex (4,7,9),true,(60323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[115, 140, 13, 3, 5, 155],⟨areaIndex (2,3,8),true,(324847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 2, 3, 162, 165, 155, 29],⟨areaIndex (2,7,9),true,(120059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[114, 2, 13, 160, 44, 178, 10],⟨areaIndex (0,7,8),true,(69057/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[114, 131, 14, 5, 34, 146, 145],⟨areaIndex (3,4,7),true,(59283/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(59283/500000)⟩, ⟨areaIndex (0,7,8),true,(69057/500000)⟩, ⟨areaIndex (2,7,9),true,(120059/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(324847/1000000)⟩, ⟨areaIndex (4,7,9),true,(60323/500000)⟩, ⟨areaIndex (3,7,8),true,(66979/500000)⟩,
   ⟨areaIndex (1,7,8),true,(6299/40000)⟩, ⟨areaIndex (1,3,8),true,(222549/500000)⟩, ⟨areaIndex (4,7,8),true,(919/8000)⟩,
   ⟨areaIndex (1,2,3),true,(24579/200000)⟩, ⟨areaIndex (4,5,9),true,(43781/125000)⟩, ⟨areaIndex (1,3,8),false,(7171/10000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[71, 144, 24, 3, 113, 111],⟨areaIndex (2,8,9),false,(586943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[113, 30, 22, 156, 159, 147, 31],⟨areaIndex (3,7,9),true,(120041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[114, 142, 26, 36, 160, 148, 32],⟨areaIndex (3,8,9),true,(1439/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[45, 11, 154, 158, 72, 46],⟨areaIndex (3,4,7),false,(31791/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 136, 6, 155, 76, 181, 42],⟨areaIndex (0,5,7),true,(162229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[73, 141, 10, 149, 164, 26],⟨areaIndex (2,5,8),true,(127689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[74, 142, 11, 150, 76, 2],⟨areaIndex (3,4,8),false,(782/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[116, 141, 4, 151, 167, 119, 34],⟨areaIndex (2,4,8),false,(649013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[75, 141, 12, 147, 44, 178, 176],⟨areaIndex (1,2,7),true,(120579/1000000)⟩⟩, .regular ⟨.polynomial 0,[15, 145],⟨areaIndex (1,3,5),true,(30293/40000)⟩⟩,
   .regular ⟨.polynomial 38,[28, 183, 14],⟨areaIndex (0,4,9),true,(57929/125000)⟩⟩, .regular ⟨.polynomial 1,[6, 184, 146],⟨areaIndex (0,5,9),true,(348229/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(348229/1000000)⟩, ⟨areaIndex (0,4,9),true,(57929/125000)⟩, ⟨areaIndex (1,3,5),true,(30293/40000)⟩,
   ⟨areaIndex (1,2,7),true,(120579/1000000)⟩, ⟨areaIndex (2,4,8),false,(649013/1000000)⟩, ⟨areaIndex (3,4,8),false,(782/3125)⟩,
   ⟨areaIndex (2,5,8),true,(127689/1000000)⟩, ⟨areaIndex (0,5,7),true,(162229/1000000)⟩, ⟨areaIndex (3,4,7),false,(31791/125000)⟩,
   ⟨areaIndex (3,8,9),true,(1439/8000)⟩, ⟨areaIndex (3,7,9),true,(120041/1000000)⟩, ⟨areaIndex (2,8,9),false,(586943/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 39,[13, 185, 144],⟨areaIndex (0,8,9),true,(162057/500000)⟩⟩, .regular ⟨.polynomial 40,[4, 175, 168],⟨areaIndex (1,2,4),true,(306579/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[179, 176, 14],⟨areaIndex (1,3,4),true,(152283/500000)⟩⟩, .regular ⟨.polynomial 42,[170, 166, 23],⟨areaIndex (2,4,8),true,(2407/8000)⟩⟩,
   .regular ⟨.polynomial 44,[167, 18, 148],⟨areaIndex (2,8,9),true,(306059/1000000)⟩⟩, .regular ⟨.polynomial 45,[161, 22, 153],⟨areaIndex (3,5,7),true,(159979/500000)⟩⟩,
   .regular ⟨.polynomial 46,[162, 15, 152],⟨areaIndex (3,5,9),true,(2927/8000)⟩⟩, .regular ⟨.polynomial 47,[159, 27, 155],⟨areaIndex (4,5,7),true,(2407/8000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 2, 185, 179, 139],⟨areaIndex (2,3,7),true,(105329/1000000)⟩⟩, .regular ⟨.polynomial 54,[10, 156, 194, 31, 142],⟨areaIndex (4,7,9),true,(121757/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 199, 171, 68, 12, 202, 139],⟨areaIndex (0,3,8),true,(16863/125000)⟩⟩, .regular ⟨.polynomial 17,[159, 32, 174, 13, 17, 188, 34],⟨areaIndex (2,5,7),true,(65357/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(65357/500000)⟩, ⟨areaIndex (0,3,8),true,(16863/125000)⟩, ⟨areaIndex (4,7,9),true,(121757/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(105329/1000000)⟩, ⟨areaIndex (4,5,7),true,(2407/8000)⟩, ⟨areaIndex (3,5,9),true,(2927/8000)⟩,
   ⟨areaIndex (3,5,7),true,(159979/500000)⟩, ⟨areaIndex (2,8,9),true,(306059/1000000)⟩, ⟨areaIndex (2,4,8),true,(2407/8000)⟩,
   ⟨areaIndex (1,3,4),true,(152283/500000)⟩, ⟨areaIndex (1,2,4),true,(306579/1000000)⟩, ⟨areaIndex (0,8,9),true,(162057/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 19,[181, 211, 205, 15, 96, 186, 150],⟨areaIndex (1,5,7),true,(143751/500000)⟩⟩, .regular ⟨.polynomial 20,[205, 6, 12, 174, 14, 169, 150],⟨areaIndex (4,8,9),true,(34519/200000)⟩⟩,
   .regular ⟨.polynomial 21,[216, 6, 40, 188, 215, 26, 145],⟨areaIndex (0,4,7),true,(253131/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 163, 189, 171, 192, 167, 23],⟨areaIndex (1,5,8),true,(35877/200000)⟩⟩,
   .regular ⟨.polynomial 52,[219, 26, 37, 201, 218, 30, 155],⟨areaIndex (1,7,9),true,(12107/100000)⟩⟩, .regular ⟨.polynomial 24,[6, 206, 173],⟨areaIndex (0,3,5),true,(40113/125000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 203, 8],⟨areaIndex (0,4,9),true,(29243/62500)⟩⟩, .regular ⟨.polynomial 28,[150, 3, 175],⟨areaIndex (1,3,8),false,(713699/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 183, 37],⟨areaIndex (2,3,8),true,(332287/1000000)⟩⟩, .regular ⟨.polynomial 32,[173, 7, 167],⟨areaIndex (4,5,9),true,(71719/200000)⟩⟩,
   .support 53 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [20, 154] ⟨areaIndex (1,2,3),true,(12419/100000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[162, 14, 218, 109, 215, 19, 182],⟨areaIndex (4,7,8),true,(57549/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(57549/500000)⟩, ⟨areaIndex (1,2,3),true,(12419/100000)⟩, ⟨areaIndex (4,5,9),true,(71719/200000)⟩,
   ⟨areaIndex (2,3,8),true,(332287/1000000)⟩, ⟨areaIndex (1,3,8),false,(713699/1000000)⟩, ⟨areaIndex (0,4,9),true,(29243/62500)⟩,
   ⟨areaIndex (0,3,5),true,(40113/125000)⟩, ⟨areaIndex (1,7,9),true,(12107/100000)⟩, ⟨areaIndex (1,5,8),true,(35877/200000)⟩,
   ⟨areaIndex (0,4,7),true,(253131/1000000)⟩, ⟨areaIndex (4,8,9),true,(34519/200000)⟩, ⟨areaIndex (1,5,7),true,(143751/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[159, 176, 213, 216, 223, 198, 11],⟨areaIndex (1,7,8),true,(157647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[160, 177, 214, 217, 220, 37, 19],⟨areaIndex (3,7,8),true,(135903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[159, 173, 211, 33, 7, 4],⟨areaIndex (4,7,9),true,(15459/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 1, 2, 204, 207, 197, 22],⟨areaIndex (2,7,9),true,(120763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[156, 1, 11, 202, 86, 220, 27],⟨areaIndex (0,7,8),true,(34853/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[156, 173, 12, 4, 26, 188, 187],⟨areaIndex (3,4,7),true,(118907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[113, 186, 36, 9, 155, 153],⟨areaIndex (2,8,9),false,(586371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[155, 23, 19, 198, 201, 189, 24],⟨areaIndex (3,7,9),true,(121813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[156, 184, 38, 28, 202, 190, 25],⟨areaIndex (3,8,9),true,(93109/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[37, 9, 196, 200, 114, 38],⟨areaIndex (3,4,7),false,(127081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 178, 6, 197, 118, 223, 34],⟨areaIndex (0,5,7),true,(8149/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[115, 183, 9, 191, 206, 23],⟨areaIndex (2,5,8),true,(128571/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(128571/1000000)⟩, ⟨areaIndex (0,5,7),true,(8149/50000)⟩, ⟨areaIndex (3,4,7),false,(127081/500000)⟩,
   ⟨areaIndex (3,8,9),true,(93109/500000)⟩, ⟨areaIndex (3,7,9),true,(121813/1000000)⟩, ⟨areaIndex (2,8,9),false,(586371/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(118907/1000000)⟩, ⟨areaIndex (0,7,8),true,(34853/250000)⟩, ⟨areaIndex (2,7,9),true,(120763/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(15459/125000)⟩, ⟨areaIndex (3,7,8),true,(135903/1000000)⟩, ⟨areaIndex (1,7,8),true,(157647/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[116, 184, 10, 192, 118, 2],⟨areaIndex (3,4,8),false,(125107/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[116, 182, 10, 188, 35, 219, 217],⟨areaIndex (1,2,7),true,(60499/500000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 186],⟨areaIndex (1,3,5),true,(757497/1000000)⟩⟩, .regular ⟨.polynomial 38,[24, 224, 12],⟨areaIndex (0,4,9),true,(469803/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 225, 187],⟨areaIndex (0,5,9),true,(17449/50000)⟩⟩, .regular ⟨.polynomial 39,[12, 226, 185],⟨areaIndex (0,8,9),true,(81353/250000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 216, 209],⟨areaIndex (1,2,4),true,(153499/500000)⟩⟩, .regular ⟨.polynomial 41,[220, 217, 13],⟨areaIndex (1,3,4),true,(304907/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[211, 207, 20],⟨areaIndex (2,4,8),true,(150549/500000)⟩⟩, .regular ⟨.polynomial 44,[208, 17, 189],⟨areaIndex (2,8,9),true,(306763/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[202, 20, 194],⟨areaIndex (3,5,7),true,(321903/1000000)⟩⟩, .regular ⟨.polynomial 46,[203, 14, 193],⟨areaIndex (3,5,9),true,(186109/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(186109/500000)⟩, ⟨areaIndex (3,5,7),true,(321903/1000000)⟩, ⟨areaIndex (2,8,9),true,(306763/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(150549/500000)⟩, ⟨areaIndex (1,3,4),true,(304907/1000000)⟩, ⟨areaIndex (1,2,4),true,(153499/500000)⟩,
   ⟨areaIndex (0,8,9),true,(81353/250000)⟩, ⟨areaIndex (0,5,9),true,(17449/50000)⟩, ⟨areaIndex (0,4,9),true,(469803/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(757497/1000000)⟩, ⟨areaIndex (1,2,7),true,(60499/500000)⟩, ⟨areaIndex (3,4,8),false,(125107/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 47,[200, 24, 196],⟨areaIndex (4,5,7),true,(150549/500000)⟩⟩, .regular ⟨.polynomial 8,[26, 2, 226, 220, 180],⟨areaIndex (2,3,7),true,(52997/500000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 197, 235, 28, 183],⟨areaIndex (4,7,9),true,(123959/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 240, 212, 109, 12, 243, 180],⟨areaIndex (0,3,8),true,(67479/500000)⟩⟩,
   .regular ⟨.polynomial 17,[200, 29, 215, 13, 16, 229, 32],⟨areaIndex (2,5,7),true,(131643/1000000)⟩⟩, .regular ⟨.polynomial 19,[222, 252, 246, 15, 137, 227, 191],⟨areaIndex (1,5,7),true,(57527/200000)⟩⟩,
   .regular ⟨.polynomial 20,[246, 6, 12, 215, 14, 210, 191],⟨areaIndex (4,8,9),true,(174691/1000000)⟩⟩, .regular ⟨.polynomial 21,[257, 6, 37, 229, 256, 25, 186],⟨areaIndex (0,4,7),true,(25339/100000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 204, 230, 212, 233, 208, 22],⟨areaIndex (1,5,8),true,(89813/500000)⟩⟩, .regular ⟨.polynomial 52,[260, 25, 34, 242, 259, 29, 196],⟨areaIndex (1,7,9),true,(60977/500000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 247, 214],⟨areaIndex (0,3,5),true,(160479/500000)⟩⟩, .regular ⟨.polynomial 25,[3, 244, 8],⟨areaIndex (0,4,9),true,(470349/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(470349/1000000)⟩, ⟨areaIndex (0,3,5),true,(160479/500000)⟩, ⟨areaIndex (1,7,9),true,(60977/500000)⟩,
   ⟨areaIndex (1,5,8),true,(89813/500000)⟩, ⟨areaIndex (0,4,7),true,(25339/100000)⟩, ⟨areaIndex (4,8,9),true,(174691/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(57527/200000)⟩, ⟨areaIndex (2,5,7),true,(131643/1000000)⟩, ⟨areaIndex (0,3,8),true,(67479/500000)⟩,
   ⟨areaIndex (4,7,9),true,(123959/1000000)⟩, ⟨areaIndex (2,3,7),true,(52997/500000)⟩, ⟨areaIndex (4,5,7),true,(150549/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[191, 3, 216],⟨areaIndex (1,3,8),false,(356729/500000)⟩⟩, .regular ⟨.polynomial 55,[11, 224, 35],⟨areaIndex (2,3,8),true,(334897/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[214, 7, 208],⟨areaIndex (4,5,9),true,(360691/1000000)⟩⟩, .support 53 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [20, 195] ⟨areaIndex (1,2,3),true,(124359/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[203, 14, 259, 150, 256, 19, 223],⟨areaIndex (4,7,8),true,(57561/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[200, 217, 254, 257, 264, 239, 11],⟨areaIndex (1,7,8),true,(157669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[201, 218, 255, 258, 261, 36, 19],⟨areaIndex (3,7,8),true,(34073/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[200, 214, 252, 32, 7, 4],⟨areaIndex (4,7,9),true,(62177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 1, 2, 245, 248, 238, 22],⟨areaIndex (2,7,9),true,(3777/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[197, 1, 11, 243, 127, 261, 27],⟨areaIndex (0,7,8),true,(139671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[197, 214, 12, 4, 26, 229, 228],⟨areaIndex (3,4,7),true,(118949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[154, 227, 35, 9, 243, 195],⟨areaIndex (2,4,8),false,(324339/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(324339/500000)⟩, ⟨areaIndex (3,4,7),true,(118949/1000000)⟩, ⟨areaIndex (0,7,8),true,(139671/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(3777/31250)⟩, ⟨areaIndex (4,7,9),true,(62177/500000)⟩, ⟨areaIndex (3,7,8),true,(34073/250000)⟩,
   ⟨areaIndex (1,7,8),true,(157669/1000000)⟩, ⟨areaIndex (4,7,8),true,(57561/500000)⟩, ⟨areaIndex (1,2,3),true,(124359/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(360691/1000000)⟩, ⟨areaIndex (2,3,8),true,(334897/1000000)⟩, ⟨areaIndex (1,3,8),false,(356729/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[155, 228, 36, 10, 197, 195],⟨areaIndex (2,8,9),false,(146489/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[197, 24, 20, 240, 243, 231, 25],⟨areaIndex (3,7,9),true,(122483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[198, 226, 38, 29, 244, 232, 26],⟨areaIndex (3,8,9),true,(23557/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 10, 238, 242, 156, 38],⟨areaIndex (3,4,7),false,(63533/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 220, 7, 239, 160, 265, 35],⟨areaIndex (0,5,7),true,(40787/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[157, 225, 10, 233, 248, 24],⟨areaIndex (2,5,8),true,(32179/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[158, 226, 11, 234, 160, 2],⟨areaIndex (3,4,8),false,(250209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[158, 224, 11, 230, 36, 261, 259],⟨areaIndex (1,2,7),true,(121053/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 228],⟨areaIndex (1,3,5),true,(757519/1000000)⟩⟩, .regular ⟨.polynomial 38,[25, 266, 13],⟨areaIndex (0,4,9),true,(58843/125000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 267, 229],⟨areaIndex (0,5,9),true,(87287/250000)⟩⟩, .regular ⟨.polynomial 39,[13, 268, 227],⟨areaIndex (0,8,9),true,(325671/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(325671/1000000)⟩, ⟨areaIndex (0,5,9),true,(87287/250000)⟩, ⟨areaIndex (0,4,9),true,(58843/125000)⟩,
   ⟨areaIndex (1,3,5),true,(757519/1000000)⟩, ⟨areaIndex (1,2,7),true,(121053/1000000)⟩, ⟨areaIndex (3,4,8),false,(250209/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(32179/250000)⟩, ⟨areaIndex (0,5,7),true,(40787/250000)⟩, ⟨areaIndex (3,4,7),false,(63533/250000)⟩,
   ⟨areaIndex (3,8,9),true,(23557/125000)⟩, ⟨areaIndex (3,7,9),true,(122483/1000000)⟩, ⟨areaIndex (2,8,9),false,(146489/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 40,[4, 258, 251],⟨areaIndex (1,2,4),true,(307053/1000000)⟩⟩, .regular ⟨.polynomial 41,[262, 259, 14],⟨areaIndex (1,3,4),true,(304949/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[253, 249, 21],⟨areaIndex (2,4,8),true,(150561/500000)⟩⟩, .regular ⟨.polynomial 44,[250, 18, 231],⟨areaIndex (2,8,9),true,(19179/62500)⟩⟩,
   .regular ⟨.polynomial 45,[244, 21, 236],⟨areaIndex (3,5,7),true,(80573/250000)⟩⟩, .regular ⟨.polynomial 46,[245, 14, 235],⟨areaIndex (3,5,9),true,(46807/125000)⟩⟩,
   .regular ⟨.polynomial 47,[242, 25, 238],⟨areaIndex (4,5,7),true,(150561/500000)⟩⟩, .regular ⟨.polynomial 8,[27, 2, 268, 262, 222],⟨areaIndex (2,3,7),true,(53049/500000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 239, 277, 29, 225],⟨areaIndex (4,7,9),true,(124413/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 282, 254, 151, 12, 285, 222],⟨areaIndex (0,3,8),true,(33741/250000)⟩⟩,
   .regular ⟨.polynomial 17,[242, 30, 257, 13, 16, 271, 33],⟨areaIndex (2,5,7),true,(131731/1000000)⟩⟩, .regular ⟨.polynomial 19,[264, 294, 288, 15, 179, 269, 233],⟨areaIndex (1,5,7),true,(71913/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(71913/250000)⟩, ⟨areaIndex (2,5,7),true,(131731/1000000)⟩, ⟨areaIndex (0,3,8),true,(33741/250000)⟩,
   ⟨areaIndex (4,7,9),true,(124413/1000000)⟩, ⟨areaIndex (2,3,7),true,(53049/500000)⟩, ⟨areaIndex (4,5,7),true,(150561/500000)⟩,
   ⟨areaIndex (3,5,9),true,(46807/125000)⟩, ⟨areaIndex (3,5,7),true,(80573/250000)⟩, ⟨areaIndex (2,8,9),true,(19179/62500)⟩,
   ⟨areaIndex (2,4,8),true,(150561/500000)⟩, ⟨areaIndex (1,3,4),true,(304949/1000000)⟩, ⟨areaIndex (1,2,4),true,(307053/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 20,[288, 6, 12, 257, 14, 252, 233],⟨areaIndex (4,8,9),true,(87603/500000)⟩⟩, .regular ⟨.polynomial 21,[299, 6, 38, 271, 298, 26, 228],⟨areaIndex (0,4,7),true,(31677/125000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 246, 272, 254, 275, 250, 22],⟨areaIndex (1,5,8),true,(179663/1000000)⟩⟩, .regular ⟨.polynomial 52,[302, 25, 35, 284, 301, 30, 238],⟨areaIndex (1,7,9),true,(122123/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 289, 256],⟨areaIndex (0,3,5),true,(80241/250000)⟩⟩, .regular ⟨.polynomial 25,[3, 286, 8],⟨areaIndex (0,4,9),true,(470829/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[233, 3, 258],⟨areaIndex (1,3,8),false,(713421/1000000)⟩⟩, .regular ⟨.polynomial 55,[11, 266, 36],⟨areaIndex (2,3,8),true,(33539/100000)⟩⟩,
   .regular ⟨.polynomial 32,[256, 7, 250],⟨areaIndex (4,5,9),true,(180603/500000)⟩⟩, .support 53 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [20, 237] ⟨areaIndex (1,2,3),true,(62191/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[245, 14, 301, 192, 298, 19, 265],⟨areaIndex (4,7,8),true,(921/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[242, 259, 296, 299, 306, 281, 11],⟨areaIndex (1,7,8),true,(19709/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(19709/125000)⟩, ⟨areaIndex (4,7,8),true,(921/8000)⟩, ⟨areaIndex (1,2,3),true,(62191/500000)⟩,
   ⟨areaIndex (4,5,9),true,(180603/500000)⟩, ⟨areaIndex (2,3,8),true,(33539/100000)⟩, ⟨areaIndex (1,3,8),false,(713421/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(470829/1000000)⟩, ⟨areaIndex (0,3,5),true,(80241/250000)⟩, ⟨areaIndex (1,7,9),true,(122123/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(179663/1000000)⟩, ⟨areaIndex (0,4,7),true,(31677/125000)⟩, ⟨areaIndex (4,8,9),true,(87603/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[243, 260, 297, 300, 303, 37, 19],⟨areaIndex (3,7,8),true,(27273/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[242, 256, 294, 32, 7, 4],⟨areaIndex (4,7,9),true,(124503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 1, 2, 287, 290, 280, 22],⟨areaIndex (2,7,9),true,(60439/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[239, 1, 11, 285, 169, 303, 27],⟨areaIndex (0,7,8),true,(5589/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[239, 256, 12, 4, 26, 271, 270],⟨areaIndex (3,4,7),true,(59477/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[196, 269, 35, 9, 285, 237],⟨areaIndex (2,4,8),false,(324259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[197, 270, 36, 10, 239, 237],⟨areaIndex (2,8,9),false,(585887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[239, 24, 20, 282, 285, 273, 25],⟨areaIndex (3,7,9),true,(122719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[240, 268, 38, 29, 286, 274, 26],⟨areaIndex (3,8,9),true,(47307/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 10, 280, 284, 198, 38],⟨areaIndex (3,4,7),false,(127059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 262, 7, 281, 202, 307, 35],⟨areaIndex (0,5,7),true,(163183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[199, 267, 10, 275, 290, 24],⟨areaIndex (2,5,8),true,(12873/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(12873/100000)⟩, ⟨areaIndex (0,5,7),true,(163183/1000000)⟩, ⟨areaIndex (3,4,7),false,(127059/500000)⟩,
   ⟨areaIndex (3,8,9),true,(47307/250000)⟩, ⟨areaIndex (3,7,9),true,(122719/1000000)⟩, ⟨areaIndex (2,8,9),false,(585887/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(324259/500000)⟩, ⟨areaIndex (3,4,7),true,(59477/500000)⟩, ⟨areaIndex (0,7,8),true,(5589/40000)⟩,
   ⟨areaIndex (2,7,9),true,(60439/500000)⟩, ⟨areaIndex (4,7,9),true,(124503/1000000)⟩, ⟨areaIndex (3,7,8),true,(27273/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[199, 265, 10, 271, 35, 302, 300],⟨areaIndex (1,2,7),true,(6053/50000)⟩⟩, .regular ⟨.polynomial 0,[13, 269],⟨areaIndex (1,3,5),true,(378761/500000)⟩⟩,
   .regular ⟨.polynomial 38,[24, 307, 12],⟨areaIndex (0,4,9),true,(470919/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 308, 270],⟨areaIndex (0,5,9),true,(349183/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 309, 268],⟨areaIndex (0,8,9),true,(13029/40000)⟩⟩, .regular ⟨.polynomial 40,[4, 299, 292],⟨areaIndex (1,2,4),true,(15353/50000)⟩⟩,
   .regular ⟨.polynomial 41,[303, 300, 13],⟨areaIndex (1,3,4),true,(152477/500000)⟩⟩, .regular ⟨.polynomial 42,[294, 290, 20],⟨areaIndex (2,4,8),true,(2409/8000)⟩⟩,
   .regular ⟨.polynomial 44,[291, 17, 272],⟨areaIndex (2,8,9),true,(153439/500000)⟩⟩, .regular ⟨.polynomial 45,[285, 20, 277],⟨areaIndex (3,5,7),true,(64473/200000)⟩⟩,
   .regular ⟨.polynomial 46,[286, 13, 276],⟨areaIndex (3,5,9),true,(93807/250000)⟩⟩, .regular ⟨.polynomial 47,[283, 24, 279],⟨areaIndex (4,5,7),true,(2409/8000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(2409/8000)⟩, ⟨areaIndex (3,5,9),true,(93807/250000)⟩, ⟨areaIndex (3,5,7),true,(64473/200000)⟩,
   ⟨areaIndex (2,8,9),true,(153439/500000)⟩, ⟨areaIndex (2,4,8),true,(2409/8000)⟩, ⟨areaIndex (1,3,4),true,(152477/500000)⟩,
   ⟨areaIndex (1,2,4),true,(15353/50000)⟩, ⟨areaIndex (0,8,9),true,(13029/40000)⟩, ⟨areaIndex (0,5,9),true,(349183/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(470919/1000000)⟩, ⟨areaIndex (1,3,5),true,(378761/500000)⟩, ⟨areaIndex (1,2,7),true,(6053/50000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 8,[26, 2, 309, 303, 263],⟨areaIndex (2,3,7),true,(21223/200000)⟩⟩, .regular ⟨.polynomial 54,[10, 280, 318, 28, 266],⟨areaIndex (4,7,9),true,(124517/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[282, 28, 297, 12, 14, 311, 31],⟨areaIndex (2,5,7),true,(4117/31250)⟩⟩, .regular ⟨.polynomial 19,[304, 334, 328, 14, 219, 309, 273],⟨areaIndex (1,5,7),true,(143827/500000)⟩⟩,
   .regular ⟨.polynomial 20,[328, 5, 11, 297, 13, 292, 273],⟨areaIndex (4,8,9),true,(43839/250000)⟩⟩, .regular ⟨.polynomial 21,[339, 5, 36, 311, 338, 24, 268],⟨areaIndex (0,4,7),true,(253419/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 286, 312, 294, 315, 290, 20],⟨areaIndex (1,5,8),true,(7187/40000)⟩⟩, .regular ⟨.polynomial 52,[342, 23, 33, 324, 341, 28, 278],⟨areaIndex (1,7,9),true,(61081/500000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 325, 6],⟨areaIndex (0,4,9),true,(58867/125000)⟩⟩, .regular ⟨.polynomial 28,[272, 2, 297],⟨areaIndex (1,3,8),false,(713409/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 305, 33],⟨areaIndex (2,3,8),true,(8387/25000)⟩⟩, .regular ⟨.polynomial 32,[295, 6, 289],⟨areaIndex (4,5,9),true,(90339/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(90339/250000)⟩, ⟨areaIndex (2,3,8),true,(8387/25000)⟩, ⟨areaIndex (1,3,8),false,(713409/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(58867/125000)⟩, ⟨areaIndex (1,7,9),true,(61081/500000)⟩, ⟨areaIndex (1,5,8),true,(7187/40000)⟩,
   ⟨areaIndex (0,4,7),true,(253419/1000000)⟩, ⟨areaIndex (4,8,9),true,(43839/250000)⟩, ⟨areaIndex (1,5,7),true,(143827/500000)⟩,
   ⟨areaIndex (2,5,7),true,(4117/31250)⟩, ⟨areaIndex (4,7,9),true,(124517/1000000)⟩, ⟨areaIndex (2,3,7),true,(21223/200000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.support 53 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [18, 276] ⟨areaIndex (1,2,3),true,(24877/200000)⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[280, 297, 334, 337, 344, 319, 9],⟨areaIndex (1,7,8),true,(157673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[281, 298, 335, 338, 341, 33, 16],⟨areaIndex (3,7,8),true,(68189/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[280, 294, 332, 28, 6, 3],⟨areaIndex (4,7,9),true,(62271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 1, 2, 325, 328, 318, 19],⟨areaIndex (2,7,9),true,(120881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[276, 293, 9, 3, 22, 308, 307],⟨areaIndex (3,4,7),true,(23791/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[233, 306, 30, 7, 275, 273],⟨areaIndex (2,8,9),false,(585881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[275, 303, 31, 23, 321, 309, 20],⟨areaIndex (3,8,9),true,(189493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[1, 296, 3, 315, 236, 341, 28],⟨areaIndex (0,5,7),true,(16319/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[233, 301, 6, 309, 324, 18],⟨areaIndex (2,5,8),true,(32183/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[233, 299, 6, 305, 28, 336, 334],⟨areaIndex (1,2,7),true,(121061/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 340, 302],⟨areaIndex (0,5,9),true,(34919/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(34919/100000)⟩, ⟨areaIndex (1,2,7),true,(121061/1000000)⟩, ⟨areaIndex (2,5,8),true,(32183/250000)⟩,
   ⟨areaIndex (0,5,7),true,(16319/100000)⟩, ⟨areaIndex (3,8,9),true,(189493/1000000)⟩, ⟨areaIndex (2,8,9),false,(585881/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(23791/200000)⟩, ⟨areaIndex (2,7,9),true,(120881/1000000)⟩, ⟨areaIndex (4,7,9),true,(62271/500000)⟩,
   ⟨areaIndex (3,7,8),true,(68189/500000)⟩, ⟨areaIndex (1,7,8),true,(157673/1000000)⟩, ⟨areaIndex (1,2,3),true,(24877/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 40,[1, 330, 323],⟨areaIndex (1,2,4),true,(307061/1000000)⟩⟩, .regular ⟨.polynomial 41,[334, 331, 7],⟨areaIndex (1,3,4),true,(60991/200000)⟩⟩,
   .regular ⟨.polynomial 45,[314, 11, 306],⟨areaIndex (3,5,7),true,(161189/500000)⟩⟩, .regular ⟨.polynomial 46,[315, 7, 305],⟨areaIndex (3,5,9),true,(375493/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 1, 337, 331, 291],⟨areaIndex (2,3,7),true,(106117/1000000)⟩⟩, .regular ⟨.polynomial 19,[330, 360, 354, 6, 245, 335, 299],⟨areaIndex (1,5,7),true,(57531/200000)⟩⟩,
   .regular ⟨.polynomial 55,[1, 325, 15],⟨areaIndex (2,3,8),true,(67099/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[298, 315, 352, 355, 358, 13, 4],⟨areaIndex (3,7,8),true,(136381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[247, 320, 10, 1, 289, 287],⟨areaIndex (2,8,9),false,(14647/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[289, 317, 11, 37, 335, 323, 5],⟨areaIndex (3,8,9),true,(11849/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[1, 310, 17, 329, 250, 355, 10],⟨areaIndex (0,5,7),true,(163191/1000000)⟩⟩, .regular ⟨.polynomial 1,[0, 352, 314],⟨areaIndex (0,5,9),true,(349191/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(349191/1000000)⟩, ⟨areaIndex (0,5,7),true,(163191/1000000)⟩, ⟨areaIndex (3,8,9),true,(11849/62500)⟩,
   ⟨areaIndex (2,8,9),false,(14647/25000)⟩, ⟨areaIndex (3,7,8),true,(136381/1000000)⟩, ⟨areaIndex (2,3,8),true,(67099/200000)⟩,
   ⟨areaIndex (1,5,7),true,(57531/200000)⟩, ⟨areaIndex (2,3,7),true,(106117/1000000)⟩, ⟨areaIndex (3,5,9),true,(375493/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(161189/500000)⟩, ⟨areaIndex (1,3,4),true,(60991/200000)⟩, ⟨areaIndex (1,2,4),true,(307061/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 45,[324, 4, 316],⟨areaIndex (3,5,7),true,(322381/1000000)⟩⟩, .regular ⟨.polynomial 46,[325, 3, 315],⟨areaIndex (3,5,9),true,(11737/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[294, 322, 16, 42, 340, 328, 0],⟨areaIndex (3,8,9),true,(37923/200000)⟩⟩, .regular ⟨.polynomial 46,[327, 0, 317],⟨areaIndex (3,5,9),true,(75123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[296, 324, 18, 44, 342, 330, 0],⟨areaIndex (3,8,9),true,(94813/500000)⟩⟩, .regular ⟨.polynomial 46,[329, 0, 319],⟨areaIndex (3,5,9),true,(187813/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(187813/500000)⟩, ⟨areaIndex (3,8,9),true,(94813/500000)⟩, ⟨areaIndex (3,5,9),true,(75123/200000)⟩,
   ⟨areaIndex (3,8,9),true,(37923/200000)⟩, ⟨areaIndex (3,5,9),true,(11737/31250)⟩, ⟨areaIndex (3,5,7),true,(322381/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(349191/1000000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(307061/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(60991/200000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(57531/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(322381/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(187813/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhpStage0
