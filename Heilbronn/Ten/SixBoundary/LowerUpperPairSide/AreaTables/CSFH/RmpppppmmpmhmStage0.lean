module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppmmpmHm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhmStage0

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
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) false, Bracket.fact (0,4,6) false,
   Bracket.fact (0,3,6) false, Bracket.fact (1,4,6) false, Bracket.fact (1,5,6) false,
   Bracket.fact (3,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,6,9) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false,
   Bracket.fact (5,6,9) true, Bracket.fact (1,6,8) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,7) true,
   Bracket.fact (1,6,7) true, Bracket.fact (3,6,7) false, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,6),false,(768708118461/1000000000000)⟩, ⟨areaIndex (3,6,8),false,(658599383481/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(800325123/1000000000)⟩,
   ⟨areaIndex (2,4,5),false,(880739/1000000)⟩, ⟨areaIndex (1,8,9),false,(189861397373/250000000000)⟩, ⟨areaIndex (1,5,9),false,(932947809937/1000000000000)⟩,
   ⟨areaIndex (1,4,9),false,(790020499213/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(880739/1000000)⟩, ⟨areaIndex (1,3,5),false,(986083759/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(304299627821/500000000000)⟩, ⟨areaIndex (1,2,9),false,(201747962451/500000000000)⟩, ⟨areaIndex (1,2,7),false,(235568740971/500000000000)⟩,
   ⟨areaIndex (1,2,5),false,(365551/500000)⟩, ⟨areaIndex (1,2,4),false,(365551/500000)⟩, ⟨areaIndex (1,2,3),false,(331554757/500000000)⟩,
   ⟨areaIndex (0,4,5),false,(1094761219217/2000000000000)⟩, ⟨areaIndex (0,2,4),false,(880739/1000000)⟩, ⟨areaIndex (0,2,3),false,(437407755487/500000000000)⟩,
   ⟨areaIndex (0,1,2),false,(116452485417/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,6),true,(347/500)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(119261/1000000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(247357321383/500000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(279/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(165803468993/500000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(62592244513/500000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(658383535839/2000000000000)⟩, ⟨areaIndex (0,1,3),true,(796242445627/2000000000000)⟩]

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
   box_seed hbox hs (3,6,8) false false
      [((-1),[6, 11]), ((1),[3, 6]), ((1),[11]), ((1),[7, 10]), ((-1),[7]), ((-1),[3, 10])] (658599383481/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (880739/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (932947809937/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (201747962451/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (235568740971/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (365551/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (365551/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (331554757/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (116452485417/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (119261/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (247357321383/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (165803468993/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (62592244513/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (658383535839/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (796242445627/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,5) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,5,6⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,2,4,6,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,4,5,6⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,3,6⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,3,6,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨6,1,2,3,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 4 3 5 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 4 3 5 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 3 6 2 5 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 5 6 0 3 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 1 2 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,1,2,4)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,3,6)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,5,6)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (3,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,5,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[(1,2,7),(0,1,2)]), ((-1023/1000),[(1,2,7)]), ((1023/1000),[(0,2,7)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 7) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((1),[(1,2,7),(1,2,9)]), ((-1023/1000),[(1,2,7)]), ((-1023/1000),[(1,7,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,6)]), ((-1),[(5,7,8)]), ((-1),[(6,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 6 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,5,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (1,3,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,3,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,5,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,8,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (3,5,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (3,5,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,1,5,6,7⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,3,6,7,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 1 3 2 5 7 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 4 1 3 5 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 7 0 1 3 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 8 1 3 5 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 5 9 1 2 3 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,3,5,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,4,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (3,5,6,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (3,6,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 1 7 2 3 5 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 2 6 1 3 5 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def terms59 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation60 : Relation := .fan (2,4,8) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (3,6,8) 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (1,2,7) 6

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,5,7,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 56, 51],⟨areaIndex (2,3,6),false,(47711/100000)⟩⟩, .regular ⟨.polynomial 1,[14, 56, 49],⟨areaIndex (2,4,7),false,(179551/500000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 58, 42],⟨areaIndex (1,5,6),false,(272551/500000)⟩⟩, .regular ⟨.polynomial 3,[14, 12, 62, 51, 61],⟨areaIndex (1,3,7),false,(187887/500000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 55, 60, 56, 18],⟨areaIndex (1,5,6),true,(136461/1000000)⟩⟩, .regular ⟨.polynomial 5,[63, 52, 61, 53, 16],⟨areaIndex (1,4,6),true,(155349/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[64, 50, 60, 52, 20],⟨areaIndex (2,4,9),true,(57029/500000)⟩⟩, .regular ⟨.polynomial 7,[65, 47, 63, 50, 19],⟨areaIndex (2,4,6),true,(2207/12500)⟩⟩,
   .regular ⟨.polynomial 8,[67, 37, 58, 53, 16],⟨areaIndex (2,3,7),true,(18049/125000)⟩⟩, .regular ⟨.polynomial 9,[79, 50, 72, 67, 25],⟨areaIndex (1,4,8),true,(88781/500000)⟩⟩,
   .regular ⟨.polynomial 10,[68, 41, 63, 3, 16],⟨areaIndex (2,3,4),true,(15247/125000)⟩⟩, .regular ⟨.polynomial 11,[80, 41, 77, 6, 19],⟨areaIndex (0,5,6),true,(52031/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(52031/500000)⟩, ⟨areaIndex (2,3,4),true,(15247/125000)⟩, ⟨areaIndex (1,4,8),true,(88781/500000)⟩,
   ⟨areaIndex (2,3,7),true,(18049/125000)⟩, ⟨areaIndex (2,4,6),true,(2207/12500)⟩, ⟨areaIndex (2,4,9),true,(57029/500000)⟩,
   ⟨areaIndex (1,4,6),true,(155349/1000000)⟩, ⟨areaIndex (1,5,6),true,(136461/1000000)⟩, ⟨areaIndex (1,3,7),false,(187887/500000)⟩,
   ⟨areaIndex (1,5,6),false,(272551/500000)⟩, ⟨areaIndex (2,4,7),false,(179551/500000)⟩, ⟨areaIndex (2,3,6),false,(47711/100000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[57, 32, 51, 40, 14],⟨areaIndex (2,5,8),true,(22613/200000)⟩⟩, .regular ⟨.polynomial 13,[43, 33, 41, 36, 15],⟨areaIndex (5,6,8),true,(22613/200000)⟩⟩,
   .regular ⟨.polynomial 14,[70, 44, 65, 54, 13],⟨areaIndex (1,5,6),true,(38351/250000)⟩⟩, .regular ⟨.polynomial 14,[71, 45, 66, 55, 12],⟨areaIndex (2,3,6),true,(13427/100000)⟩⟩,
   .regular ⟨.polynomial 15,[44, 78, 36, 83, 43, 79, 31],⟨areaIndex (3,8,9),true,(125011/1000000)⟩⟩, .regular ⟨.polynomial 16,[46, 7, 39, 70, 45, 65, 24],⟨areaIndex (3,7,8),true,(11941/125000)⟩⟩,
   .regular ⟨.polynomial 17,[40, 2, 54, 48, 5, 44, 19],⟨areaIndex (2,5,7),true,(33231/250000)⟩⟩, .regular ⟨.polynomial 18,[86, 5, 51, 7, 82, 49, 19],⟨areaIndex (0,3,8),true,(114963/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[78, 42, 69, 56, 77, 44, 23],⟨areaIndex (1,7,8),true,(7749/50000)⟩⟩, .regular ⟨.polynomial 20,[91, 37, 79],⟨areaIndex (0,1,2),true,(35613/250000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 83, 50],⟨areaIndex (0,3,5),true,(300963/1000000)⟩⟩, .regular ⟨.polynomial 22,[79, 74, 7],⟨areaIndex (1,2,3),true,(32027/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(32027/100000)⟩, ⟨areaIndex (0,3,5),true,(300963/1000000)⟩, ⟨areaIndex (0,1,2),true,(35613/250000)⟩,
   ⟨areaIndex (1,7,8),true,(7749/50000)⟩, ⟨areaIndex (0,3,8),true,(114963/1000000)⟩, ⟨areaIndex (2,5,7),true,(33231/250000)⟩,
   ⟨areaIndex (3,7,8),true,(11941/125000)⟩, ⟨areaIndex (3,8,9),true,(125011/1000000)⟩, ⟨areaIndex (2,3,6),true,(13427/100000)⟩,
   ⟨areaIndex (1,5,6),true,(38351/250000)⟩, ⟨areaIndex (5,6,8),true,(22613/200000)⟩, ⟨areaIndex (2,5,8),true,(22613/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[80, 9, 64],⟨areaIndex (1,2,5),true,(84851/250000)⟩⟩, .regular ⟨.polynomial 24,[16, 61, 7],⟨areaIndex (2,3,8),true,(8323/25000)⟩⟩,
   .regular ⟨.polynomial 25,[54, 8, 48],⟨areaIndex (3,5,7),true,(35191/125000)⟩⟩, .regular ⟨.polynomial 26,[55, 10, 47],⟨areaIndex (3,5,9),true,(311011/1000000)⟩⟩,
   .support 27 ⟨areaIndex (1,2,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [83, 46] ⟨areaIndex (0,2,7),true,(3799/25000)⟩, .support 28 ⟨areaIndex (1,2,7), areaIndex (1,2,9), areaIndex (1,7,9), (1023/1000)⟩ [84, 39] ⟨areaIndex (1,7,9),true,(33791/200000)⟩,
   .regular ⟨.polynomial 29,[94],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 30,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 31,[21],⟨areaIndex (2,4,5),false,(109753/125000)⟩⟩, .regular ⟨.polynomial 31,[76],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[51, 25, 99, 5, 97, 75, 66],⟨areaIndex (4,7,8),true,(112773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[50, 60, 96, 98, 100, 68, 8],⟨areaIndex (3,7,8),true,(12503/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(12503/100000)⟩, ⟨areaIndex (4,7,8),true,(112773/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(109753/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(33791/200000)⟩, ⟨areaIndex (0,2,7),true,(3799/25000)⟩, ⟨areaIndex (3,5,9),true,(311011/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(35191/125000)⟩, ⟨areaIndex (2,3,8),true,(8323/25000)⟩, ⟨areaIndex (1,2,5),true,(84851/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 6,0,5, true⟩,[49, 28, 30, 92, 105, 5, 100],⟨areaIndex (0,5,6),true,(78091/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[50, 29, 31, 93, 51, 3],⟨areaIndex (2,3,6),false,(238391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[51, 30, 32, 94, 46, 6, 72],⟨areaIndex (3,5,6),false,(166403/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,4,5, true⟩,[52, 31, 33, 95, 46, 6],⟨areaIndex (4,5,6),false,(12002/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[53, 82, 88, 95, 109, 9, 104],⟨areaIndex (0,5,7),true,(4691/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,5, true⟩,[54, 83, 89, 96, 16, 90],⟨areaIndex (1,5,7),true,(57991/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,3, true⟩,[55, 84, 90, 97, 56, 8],⟨areaIndex (2,3,7),false,(5531/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,4,5, true⟩,[56, 85, 91, 98, 50, 10],⟨areaIndex (4,5,7),false,(54429/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,7, true⟩,[56, 84, 29, 100, 40, 1, 17],⟨areaIndex (3,6,7),false,(170949/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[57, 85, 30, 101, 24, 81, 67],⟨areaIndex (6,7,8),true,(25221/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[54, 19, 4, 96, 54],⟨areaIndex (1,5,7),false,(152889/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[55, 20, 5, 97, 23, 92],⟨areaIndex (2,3,7),true,(15689/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(15689/100000)⟩, ⟨areaIndex (1,5,7),false,(152889/250000)⟩, ⟨areaIndex (6,7,8),true,(25221/250000)⟩,
   ⟨areaIndex (3,6,7),false,(170949/500000)⟩, ⟨areaIndex (4,5,7),false,(54429/100000)⟩, ⟨areaIndex (2,3,7),false,(5531/12500)⟩,
   ⟨areaIndex (1,5,7),true,(57991/250000)⟩, ⟨areaIndex (0,5,7),true,(4691/25000)⟩, ⟨areaIndex (4,5,6),false,(12002/15625)⟩,
   ⟨areaIndex (3,5,6),false,(166403/200000)⟩, ⟨areaIndex (2,3,6),false,(238391/500000)⟩, ⟨areaIndex (0,5,6),true,(78091/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[52, 67, 18, 27, 101, 80, 79],⟨areaIndex (3,4,7),true,(115777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[17, 77, 36, 23, 27, 120, 118],⟨areaIndex (0,1,8),true,(68053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[18, 78, 37, 24, 18],⟨areaIndex (2,3,8),false,(140187/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[0, 15, 87, 3, 29, 122, 1],⟨areaIndex (0,1,7),true,(86001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[1, 16, 88, 4, 92, 82, 38],⟨areaIndex (5,6,7),true,(177231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[20, 78, 40, 94, 97, 84, 25],⟨areaIndex (3,8,9),true,(81137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[15, 1, 80, 27, 15],⟨areaIndex (3,5,7),false,(70223/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 77, 19, 83, 126, 124, 3],⟨areaIndex (0,1,8),true,(156589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[1, 78, 20, 84, 64, 52],⟨areaIndex (1,3,8),false,(721811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,6, false⟩,[2, 79, 21, 85, 18, 12],⟨areaIndex (3,6,8),false,(76643/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,2,9, false⟩,[0, 12, 22, 84, 102, 95, 93],⟨areaIndex (2,7,9),true,(121211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[15, 81, 24, 84, 117, 34, 114],⟨areaIndex (1,2,8),true,(45303/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(45303/125000)⟩, ⟨areaIndex (2,7,9),true,(121211/1000000)⟩, ⟨areaIndex (3,6,8),false,(76643/125000)⟩,
   ⟨areaIndex (1,3,8),false,(721811/1000000)⟩, ⟨areaIndex (0,1,8),true,(156589/1000000)⟩, ⟨areaIndex (3,5,7),false,(70223/125000)⟩,
   ⟨areaIndex (3,8,9),true,(81137/500000)⟩, ⟨areaIndex (5,6,7),true,(177231/1000000)⟩, ⟨areaIndex (0,1,7),true,(86001/500000)⟩,
   ⟨areaIndex (2,3,8),false,(140187/200000)⟩, ⟨areaIndex (0,1,8),true,(68053/500000)⟩, ⟨areaIndex (3,4,7),true,(115777/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[16, 82, 25, 85, 103, 41],⟨areaIndex (2,5,8),true,(35323/250000)⟩⟩, .regular ⟨.polynomial 32,[40, 83],⟨areaIndex (1,3,5),true,(75483/100000)⟩⟩,
   .regular ⟨.polynomial 33,[84, 16],⟨areaIndex (3,5,6),true,(350367/500000)⟩⟩, .regular ⟨.polynomial 34,[22, 123, 84],⟨areaIndex (0,5,9),true,(9341/25000)⟩⟩,
   .regular ⟨.polynomial 35,[114, 112, 15],⟨areaIndex (1,3,4),true,(301777/1000000)⟩⟩, .regular ⟨.polynomial 36,[33, 4, 93],⟨areaIndex (2,3,8),false,(168177/250000)⟩⟩,
   .regular ⟨.polynomial 37,[47, 7, 87],⟨areaIndex (2,5,9),true,(69427/200000)⟩⟩, .regular ⟨.polynomial 38,[103, 8, 86],⟨areaIndex (2,8,9),true,(307211/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[96, 32, 90],⟨areaIndex (3,5,7),true,(31103/100000)⟩⟩, .regular ⟨.polynomial 40,[97, 15, 89],⟨areaIndex (3,5,9),true,(174137/500000)⟩⟩,
   .regular ⟨.polynomial 41,[59, 3, 114, 113, 38],⟨areaIndex (2,4,9),true,(117843/1000000)⟩⟩, .regular ⟨.polynomial 8,[47, 2, 121, 116, 79],⟨areaIndex (2,3,7),true,(20809/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(20809/125000)⟩, ⟨areaIndex (2,4,9),true,(117843/1000000)⟩, ⟨areaIndex (3,5,9),true,(174137/500000)⟩,
   ⟨areaIndex (3,5,7),true,(31103/100000)⟩, ⟨areaIndex (2,8,9),true,(307211/1000000)⟩, ⟨areaIndex (2,5,9),true,(69427/200000)⟩,
   ⟨areaIndex (2,3,8),false,(168177/250000)⟩, ⟨areaIndex (1,3,4),true,(301777/1000000)⟩, ⟨areaIndex (0,5,9),true,(9341/25000)⟩,
   ⟨areaIndex (3,5,6),true,(350367/500000)⟩, ⟨areaIndex (1,3,5),true,(75483/100000)⟩, ⟨areaIndex (2,5,8),true,(35323/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[123, 3, 122, 9, 80],⟨areaIndex (3,6,7),true,(95421/1000000)⟩⟩, .regular ⟨.polynomial 43,[143, 107, 137, 8, 80],⟨areaIndex (0,3,4),true,(130357/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[132, 105, 9, 3, 80],⟨areaIndex (2,3,4),true,(126711/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 97, 103, 22, 20],⟨areaIndex (5,6,8),true,(145341/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[132, 13, 127, 116, 38],⟨areaIndex (1,5,6),true,(154823/1000000)⟩⟩, .regular ⟨.polynomial 14,[133, 14, 128, 117, 74],⟨areaIndex (2,3,6),true,(135419/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[100, 54, 114, 16, 17, 128, 21],⟨areaIndex (2,5,7),true,(156723/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 137, 129, 122, 32, 45, 87],⟨areaIndex (2,4,7),true,(5911/62500)⟩⟩,
   .regular ⟨.polynomial 47,[151, 1, 57, 135, 149, 8, 88],⟨areaIndex (0,2,7),true,(164129/1000000)⟩⟩, .regular ⟨.polynomial 48,[19, 117, 12, 21, 131, 20, 15],⟨areaIndex (1,5,7),true,(145727/500000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 6, 114, 45, 145, 19, 42],⟨areaIndex (0,3,8),true,(25683/200000)⟩⟩, .regular ⟨.polynomial 49,[59, 104, 133, 16, 138, 13, 88],⟨areaIndex (2,3,7),true,(170681/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(170681/1000000)⟩, ⟨areaIndex (0,3,8),true,(25683/200000)⟩, ⟨areaIndex (1,5,7),true,(145727/500000)⟩,
   ⟨areaIndex (0,2,7),true,(164129/1000000)⟩, ⟨areaIndex (2,4,7),true,(5911/62500)⟩, ⟨areaIndex (2,5,7),true,(156723/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(135419/1000000)⟩, ⟨areaIndex (1,5,6),true,(154823/1000000)⟩, ⟨areaIndex (5,6,8),true,(145341/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(126711/1000000)⟩, ⟨areaIndex (0,3,4),true,(130357/1000000)⟩, ⟨areaIndex (3,6,7),true,(95421/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[142, 106, 133, 120, 59, 49, 51],⟨areaIndex (1,7,8),true,(169501/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 146, 113],⟨areaIndex (0,3,5),true,(62883/200000)⟩⟩,
   .regular ⟨.polynomial 22,[142, 137, 8],⟨areaIndex (1,2,3),true,(321419/1000000)⟩⟩, .regular ⟨.polynomial 23,[143, 10, 127],⟨areaIndex (1,2,5),true,(340823/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[96, 138, 19],⟨areaIndex (1,5,7),false,(291027/500000)⟩⟩, .regular ⟨.polynomial 51,[9, 125, 54],⟨areaIndex (2,4,8),true,(300349/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[51, 118, 14],⟨areaIndex (3,6,8),false,(296837/500000)⟩⟩, .regular ⟨.polynomial 53,[18, 55, 45],⟨areaIndex (3,6,8),true,(64267/200000)⟩⟩,
   .regular ⟨.polynomial 31,[17],⟨areaIndex (2,4,5),false,(873289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[110, 9, 158, 12, 156, 3, 125],⟨areaIndex (4,7,8),true,(57521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[109, 119, 155, 157, 159, 45, 25],⟨areaIndex (3,7,8),true,(133913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,4,5, true⟩,[108, 87, 89, 151, 102, 2],⟨areaIndex (4,5,6),false,(383561/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,6),false,(383561/500000)⟩, ⟨areaIndex (3,7,8),true,(133913/1000000)⟩, ⟨areaIndex (4,7,8),true,(57521/500000)⟩,
   ⟨areaIndex (2,4,5),false,(873289/1000000)⟩, ⟨areaIndex (3,6,8),true,(64267/200000)⟩, ⟨areaIndex (3,6,8),false,(296837/500000)⟩,
   ⟨areaIndex (2,4,8),true,(300349/1000000)⟩, ⟨areaIndex (1,5,7),false,(291027/500000)⟩, ⟨areaIndex (1,2,5),true,(340823/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(321419/1000000)⟩, ⟨areaIndex (0,3,5),true,(62883/200000)⟩, ⟨areaIndex (1,7,8),true,(169501/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,4,5, true⟩,[109, 16, 144, 151, 103, 3],⟨areaIndex (4,5,7),false,(67961/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[109, 137, 20, 153, 12, 133, 119],⟨areaIndex (6,7,8),true,(102731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[102, 117, 68, 13, 33, 130, 129],⟨areaIndex (3,4,7),true,(59283/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[67, 30, 20, 15, 113, 111],⟨areaIndex (1,2,7),false,(468643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[34, 5, 136, 16, 78, 171, 44],⟨areaIndex (0,1,7),true,(22673/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[35, 6, 137, 17, 141, 38, 25],⟨areaIndex (5,6,7),true,(190297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[9, 127, 41, 12, 146, 133, 32],⟨areaIndex (3,8,9),true,(45199/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[64, 1, 30, 34, 64],⟨areaIndex (3,5,7),false,(546297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, true⟩,[65, 28, 12, 132, 112, 155],⟨areaIndex (1,3,8),false,(693213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 127, 10, 133, 176, 174, 4],⟨areaIndex (0,1,8),true,(159989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,2,9, false⟩,[15, 8, 11, 33, 150, 143, 38],⟨areaIndex (2,7,9),true,(12743/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[10, 129, 13, 132, 165, 19, 162],⟨areaIndex (1,2,8),true,(90767/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(90767/250000)⟩, ⟨areaIndex (2,7,9),true,(12743/100000)⟩, ⟨areaIndex (0,1,8),true,(159989/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(693213/1000000)⟩, ⟨areaIndex (3,5,7),false,(546297/1000000)⟩, ⟨areaIndex (3,8,9),true,(45199/250000)⟩,
   ⟨areaIndex (5,6,7),true,(190297/1000000)⟩, ⟨areaIndex (0,1,7),true,(22673/125000)⟩, ⟨areaIndex (1,2,7),false,(468643/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(59283/500000)⟩, ⟨areaIndex (6,7,8),true,(102731/1000000)⟩, ⟨areaIndex (4,5,7),false,(67961/125000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[11, 130, 14, 133, 151, 29],⟨areaIndex (2,5,8),true,(145519/1000000)⟩⟩, .regular ⟨.polynomial 32,[24, 131],⟨areaIndex (1,3,5),true,(769351/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[132, 12],⟨areaIndex (3,5,6),true,(702581/1000000)⟩⟩, .regular ⟨.polynomial 35,[161, 159, 12],⟨areaIndex (1,3,4),true,(152283/500000)⟩⟩,
   .regular ⟨.polynomial 36,[80, 3, 140],⟨areaIndex (2,3,8),false,(668481/1000000)⟩⟩, .regular ⟨.polynomial 37,[34, 6, 134],⟨areaIndex (2,5,9),true,(377153/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[150, 7, 133],⟨areaIndex (2,8,9),true,(31343/100000)⟩⟩, .regular ⟨.polynomial 39,[143, 20, 137],⟨areaIndex (3,5,7),true,(319913/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[144, 13, 136],⟨areaIndex (3,5,9),true,(91699/250000)⟩⟩, .regular ⟨.polynomial 4,[29, 168, 173, 7, 131],⟨areaIndex (1,5,6),true,(1557/10000)⟩⟩,
   .regular ⟨.polynomial 5,[176, 165, 174, 166, 18],⟨areaIndex (1,4,6),true,(9761/62500)⟩⟩, .regular ⟨.polynomial 41,[44, 5, 163, 162, 87],⟨areaIndex (2,4,9),true,(123849/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(123849/1000000)⟩, ⟨areaIndex (1,4,6),true,(9761/62500)⟩, ⟨areaIndex (1,5,6),true,(1557/10000)⟩,
   ⟨areaIndex (3,5,9),true,(91699/250000)⟩, ⟨areaIndex (3,5,7),true,(319913/1000000)⟩, ⟨areaIndex (2,8,9),true,(31343/100000)⟩,
   ⟨areaIndex (2,5,9),true,(377153/1000000)⟩, ⟨areaIndex (2,3,8),false,(668481/1000000)⟩, ⟨areaIndex (1,3,4),true,(152283/500000)⟩,
   ⟨areaIndex (3,5,6),true,(702581/1000000)⟩, ⟨areaIndex (1,3,5),true,(769351/1000000)⟩, ⟨areaIndex (2,5,8),true,(145519/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 54,[191, 154, 34, 8, 128],⟨areaIndex (0,3,4),true,(134659/1000000)⟩⟩, .regular ⟨.polynomial 42,[172, 5, 171, 10, 129],⟨areaIndex (3,6,7),true,(96433/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[180, 153, 10, 2, 128],⟨areaIndex (2,3,4),true,(64721/500000)⟩⟩, .regular ⟨.polynomial 44,[12, 145, 151, 21, 19],⟨areaIndex (5,6,8),true,(19/125)⟩⟩,
   .regular ⟨.polynomial 14,[180, 13, 175, 164, 121],⟨areaIndex (2,3,6),true,(67867/500000)⟩⟩, .regular ⟨.polynomial 55,[180, 9, 175, 46, 36],⟨areaIndex (2,3,7),true,(178387/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[148, 39, 162, 16, 17, 176, 21],⟨areaIndex (2,5,7),true,(165857/1000000)⟩⟩, .regular ⟨.polynomial 56,[10, 182, 13, 177, 171, 45, 95],⟨areaIndex (1,7,9),true,(36277/200000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 186, 178, 171, 39, 94, 136],⟨areaIndex (2,4,7),true,(109983/1000000)⟩⟩, .regular ⟨.polynomial 47,[200, 2, 43, 184, 198, 3, 137],⟨areaIndex (0,2,7),true,(86373/500000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 166, 14, 22, 180, 21, 17],⟨areaIndex (1,5,7),true,(30103/100000)⟩⟩, .regular ⟨.polynomial 18,[10, 7, 163, 94, 194, 20, 35],⟨areaIndex (0,3,8),true,(130791/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(130791/1000000)⟩, ⟨areaIndex (1,5,7),true,(30103/100000)⟩, ⟨areaIndex (0,2,7),true,(86373/500000)⟩,
   ⟨areaIndex (2,4,7),true,(109983/1000000)⟩, ⟨areaIndex (1,7,9),true,(36277/200000)⟩, ⟨areaIndex (2,5,7),true,(165857/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(178387/1000000)⟩, ⟨areaIndex (2,3,6),true,(67867/500000)⟩, ⟨areaIndex (5,6,8),true,(19/125)⟩,
   ⟨areaIndex (2,3,4),true,(64721/500000)⟩, ⟨areaIndex (3,6,7),true,(96433/1000000)⟩, ⟨areaIndex (0,3,4),true,(134659/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 49,[45, 153, 182, 18, 187, 15, 137],⟨areaIndex (2,3,7),true,(179327/1000000)⟩⟩, .regular ⟨.polynomial 19,[191, 155, 182, 169, 45, 39, 40],⟨areaIndex (1,7,8),true,(5359/31250)⟩⟩,
   .regular ⟨.polynomial 21,[2, 195, 162],⟨areaIndex (0,3,5),true,(316791/1000000)⟩⟩, .regular ⟨.polynomial 22,[191, 186, 10],⟨areaIndex (1,2,3),true,(160867/500000)⟩⟩,
   .regular ⟨.polynomial 23,[192, 18, 176],⟨areaIndex (1,2,5),true,(3417/10000)⟩⟩, .regular ⟨.polynomial 50,[145, 187, 21],⟨areaIndex (1,5,7),false,(573171/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 174, 44],⟨areaIndex (2,4,8),true,(12721/40000)⟩⟩, .regular ⟨.polynomial 53,[17, 44, 41],⟨areaIndex (3,6,8),true,(333077/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[17],⟨areaIndex (2,4,5),false,(435279/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[158, 8, 206, 11, 204, 2, 173],⟨areaIndex (4,7,8),true,(116921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[157, 167, 203, 205, 207, 43, 26],⟨areaIndex (3,7,8),true,(16987/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,1,5, true⟩,[157, 18, 194, 199, 6, 33],⟨areaIndex (1,5,6),true,(155823/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,6),true,(155823/1000000)⟩, ⟨areaIndex (3,7,8),true,(16987/125000)⟩, ⟨areaIndex (4,7,8),true,(116921/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(435279/500000)⟩, ⟨areaIndex (3,6,8),true,(333077/1000000)⟩, ⟨areaIndex (2,4,8),true,(12721/40000)⟩,
   ⟨areaIndex (1,5,7),false,(573171/1000000)⟩, ⟨areaIndex (1,2,5),true,(3417/10000)⟩, ⟨areaIndex (1,2,3),true,(160867/500000)⟩,
   ⟨areaIndex (0,3,5),true,(316791/1000000)⟩, ⟨areaIndex (1,7,8),true,(5359/31250)⟩, ⟨areaIndex (2,3,7),true,(179327/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 6,0,5, true⟩,[157, 136, 25, 200, 213, 113, 208],⟨areaIndex (0,5,6),true,(19549/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[158, 137, 26, 201, 153, 113, 179],⟨areaIndex (3,5,6),false,(415963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,4,5, true⟩,[159, 138, 27, 202, 153, 5],⟨areaIndex (4,5,6),false,(76653/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,4,5, true⟩,[160, 18, 195, 202, 154, 6],⟨areaIndex (4,5,7),false,(543341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[160, 188, 4, 204, 14, 184, 170],⟨areaIndex (6,7,8),true,(12873/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[153, 168, 21, 15, 37, 181, 180],⟨areaIndex (3,4,7),true,(118907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[118, 34, 23, 17, 164, 162],⟨areaIndex (1,2,7),false,(230399/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[38, 8, 187, 18, 129, 222, 45],⟨areaIndex (0,1,7),true,(7309/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[39, 9, 188, 19, 192, 41, 28],⟨areaIndex (5,6,7),true,(193633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[12, 178, 44, 14, 197, 184, 36],⟨areaIndex (3,8,9),true,(9651/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[8, 1, 32, 38, 8],⟨areaIndex (3,5,7),false,(27093/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, true⟩,[9, 31, 15, 183, 163, 206],⟨areaIndex (1,3,8),false,(685289/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(685289/1000000)⟩, ⟨areaIndex (3,5,7),false,(27093/50000)⟩, ⟨areaIndex (3,8,9),true,(9651/50000)⟩,
   ⟨areaIndex (5,6,7),true,(193633/1000000)⟩, ⟨areaIndex (0,1,7),true,(7309/40000)⟩, ⟨areaIndex (1,2,7),false,(230399/500000)⟩,
   ⟨areaIndex (3,4,7),true,(118907/1000000)⟩, ⟨areaIndex (6,7,8),true,(12873/125000)⟩, ⟨areaIndex (4,5,7),false,(543341/1000000)⟩,
   ⟨areaIndex (4,5,6),false,(76653/100000)⟩, ⟨areaIndex (3,5,6),false,(415963/500000)⟩, ⟨areaIndex (0,5,6),true,(19549/125000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,3,6, false⟩,[10, 32, 16, 184, 10],⟨areaIndex (3,6,8),false,(293463/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 179, 14, 185, 228, 226, 5],⟨areaIndex (0,1,8),true,(160767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 180, 15, 186, 203, 31],⟨areaIndex (2,5,8),true,(73789/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,2,9, false⟩,[2, 10, 16, 37, 203, 196, 44],⟨areaIndex (2,7,9),true,(129217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[12, 182, 18, 185, 218, 23, 215],⟨areaIndex (1,2,8),true,(14541/40000)⟩⟩, .regular ⟨.polynomial 32,[27, 183],⟨areaIndex (1,3,5),true,(385669/500000)⟩⟩,
   .regular ⟨.polynomial 33,[184, 13],⟨areaIndex (3,5,6),true,(351417/500000)⟩⟩, .regular ⟨.polynomial 2,[219, 19, 203],⟨areaIndex (1,2,5),true,(341823/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[214, 212, 14],⟨areaIndex (1,3,4),true,(304907/1000000)⟩⟩, .regular ⟨.polynomial 36,[133, 6, 193],⟨areaIndex (2,3,8),false,(333211/500000)⟩⟩,
   .regular ⟨.polynomial 37,[39, 6, 187],⟨areaIndex (2,5,9),true,(194037/500000)⟩⟩, .regular ⟨.polynomial 38,[203, 7, 186],⟨areaIndex (2,8,9),true,(315217/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(315217/1000000)⟩, ⟨areaIndex (2,5,9),true,(194037/500000)⟩, ⟨areaIndex (2,3,8),false,(333211/500000)⟩,
   ⟨areaIndex (1,3,4),true,(304907/1000000)⟩, ⟨areaIndex (1,2,5),true,(341823/1000000)⟩, ⟨areaIndex (3,5,6),true,(351417/500000)⟩,
   ⟨areaIndex (1,3,5),true,(385669/500000)⟩, ⟨areaIndex (1,2,8),true,(14541/40000)⟩, ⟨areaIndex (2,7,9),true,(129217/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(73789/500000)⟩, ⟨areaIndex (0,1,8),true,(160767/1000000)⟩, ⟨areaIndex (3,6,8),false,(293463/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[196, 25, 190],⟨areaIndex (3,5,7),true,(40237/125000)⟩⟩, .regular ⟨.polynomial 40,[197, 15, 189],⟨areaIndex (3,5,9),true,(18951/50000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 221, 226, 8, 184],⟨areaIndex (1,5,6),true,(78059/500000)⟩⟩, .regular ⟨.polynomial 5,[229, 218, 227, 219, 20],⟨areaIndex (1,4,6),true,(31767/200000)⟩⟩,
   .regular ⟨.polynomial 41,[49, 5, 216, 215, 140],⟨areaIndex (2,4,9),true,(126543/1000000)⟩⟩, .regular ⟨.polynomial 54,[244, 207, 38, 8, 181],⟨areaIndex (0,3,4),true,(67751/500000)⟩⟩,
   .regular ⟨.polynomial 57,[38, 4, 12, 218, 142],⟨areaIndex (1,3,9),true,(6673/31250)⟩⟩, .regular ⟨.polynomial 42,[226, 6, 225, 12, 183],⟨areaIndex (3,6,7),true,(24161/250000)⟩⟩,
   .regular ⟨.polynomial 10,[234, 207, 11, 3, 182],⟨areaIndex (2,3,4),true,(26107/200000)⟩⟩, .regular ⟨.polynomial 44,[14, 199, 205, 24, 22],⟨areaIndex (5,6,8),true,(153861/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[233, 9, 228, 51, 40],⟨areaIndex (2,3,7),true,(183599/1000000)⟩⟩, .regular ⟨.polynomial 45,[201, 43, 215, 17, 20, 229, 23],⟨areaIndex (2,5,7),true,(168367/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(168367/1000000)⟩, ⟨areaIndex (2,3,7),true,(183599/1000000)⟩, ⟨areaIndex (5,6,8),true,(153861/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(26107/200000)⟩, ⟨areaIndex (3,6,7),true,(24161/250000)⟩, ⟨areaIndex (1,3,9),true,(6673/31250)⟩,
   ⟨areaIndex (0,3,4),true,(67751/500000)⟩, ⟨areaIndex (2,4,9),true,(126543/1000000)⟩, ⟨areaIndex (1,4,6),true,(31767/200000)⟩,
   ⟨areaIndex (1,5,6),true,(78059/500000)⟩, ⟨areaIndex (3,5,9),true,(18951/50000)⟩, ⟨areaIndex (3,5,7),true,(40237/125000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 56,[10, 235, 13, 230, 224, 49, 148],⟨areaIndex (1,7,9),true,(187247/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 239, 231, 224, 43, 147, 189],⟨areaIndex (2,4,7),true,(22827/200000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 219, 12, 238, 7, 222, 187],⟨areaIndex (2,3,6),true,(67979/500000)⟩⟩, .regular ⟨.polynomial 47,[254, 3, 48, 238, 252, 4, 191],⟨areaIndex (0,2,7),true,(43731/250000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 220, 15, 23, 234, 25, 18],⟨areaIndex (1,5,7),true,(151913/500000)⟩⟩, .regular ⟨.polynomial 18,[11, 7, 217, 40, 248, 22, 38],⟨areaIndex (0,3,8),true,(32861/250000)⟩⟩,
   .regular ⟨.polynomial 49,[50, 207, 236, 19, 241, 16, 191],⟨areaIndex (2,3,7),true,(184103/1000000)⟩⟩, .regular ⟨.polynomial 19,[245, 209, 236, 223, 23, 45, 46],⟨areaIndex (1,7,8),true,(5403/31250)⟩⟩,
   .regular ⟨.polynomial 21,[2, 249, 216],⟨areaIndex (0,3,5),true,(79361/250000)⟩⟩, .regular ⟨.polynomial 22,[245, 240, 6],⟨areaIndex (1,2,3),true,(160979/500000)⟩⟩,
   .regular ⟨.polynomial 23,[246, 19, 230],⟨areaIndex (1,2,5),true,(171059/500000)⟩⟩, .regular ⟨.polynomial 50,[199, 241, 22],⟨areaIndex (1,5,7),false,(142797/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(142797/250000)⟩, ⟨areaIndex (1,2,5),true,(171059/500000)⟩, ⟨areaIndex (1,2,3),true,(160979/500000)⟩,
   ⟨areaIndex (0,3,5),true,(79361/250000)⟩, ⟨areaIndex (1,7,8),true,(5403/31250)⟩, ⟨areaIndex (2,3,7),true,(184103/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(32861/250000)⟩, ⟨areaIndex (1,5,7),true,(151913/500000)⟩, ⟨areaIndex (0,2,7),true,(43731/250000)⟩,
   ⟨areaIndex (2,3,6),true,(67979/500000)⟩, ⟨areaIndex (2,4,7),true,(22827/200000)⟩, ⟨areaIndex (1,7,9),true,(187247/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 51,[10, 228, 50],⟨areaIndex (2,4,8),true,(40507/125000)⟩⟩, .regular ⟨.polynomial 53,[17, 50, 44],⟨areaIndex (3,6,8),true,(83881/250000)⟩⟩,
   .regular ⟨.polynomial 31,[17],⟨areaIndex (2,4,5),false,(173893/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[212, 8, 260, 11, 258, 2, 227],⟨areaIndex (4,7,8),true,(117563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[211, 221, 257, 259, 261, 46, 27],⟨areaIndex (3,7,8),true,(136291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,1,5, true⟩,[211, 14, 248, 253, 6, 35],⟨areaIndex (1,5,6),true,(488/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,0,5, true⟩,[211, 190, 26, 254, 267, 167, 262],⟨areaIndex (0,5,6),true,(157069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[212, 191, 27, 255, 207, 167, 233],⟨areaIndex (3,5,6),false,(415819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,3,8, true⟩,[213, 192, 28, 256, 44, 34, 232],⟨areaIndex (3,6,8),false,(145547/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,4,5, true⟩,[214, 193, 29, 257, 208, 6],⟨areaIndex (4,5,6),false,(47891/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,4,5, true⟩,[215, 20, 250, 257, 209, 7],⟨areaIndex (4,5,7),false,(271601/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[215, 243, 5, 259, 15, 239, 225],⟨areaIndex (6,7,8),true,(103163/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(103163/1000000)⟩, ⟨areaIndex (4,5,7),false,(271601/500000)⟩, ⟨areaIndex (4,5,6),false,(47891/62500)⟩,
   ⟨areaIndex (3,6,8),false,(145547/250000)⟩, ⟨areaIndex (3,5,6),false,(415819/500000)⟩, ⟨areaIndex (0,5,6),true,(157069/1000000)⟩,
   ⟨areaIndex (1,5,6),true,(488/3125)⟩, ⟨areaIndex (3,7,8),true,(136291/1000000)⟩, ⟨areaIndex (4,7,8),true,(117563/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(173893/200000)⟩, ⟨areaIndex (3,6,8),true,(83881/250000)⟩, ⟨areaIndex (2,4,8),true,(40507/125000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[208, 223, 23, 16, 39, 236, 235],⟨areaIndex (3,4,7),true,(118949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[173, 36, 25, 18, 219, 217],⟨areaIndex (1,2,7),false,(114753/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[40, 9, 242, 19, 184, 277, 48],⟨areaIndex (0,1,7),true,(18319/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[41, 10, 243, 20, 247, 44, 29],⟨areaIndex (5,6,7),true,(48729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[13, 233, 49, 15, 252, 239, 38],⟨areaIndex (3,8,9),true,(199601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[9, 1, 33, 40, 9],⟨areaIndex (3,5,7),false,(270039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, true⟩,[10, 32, 16, 238, 218, 261],⟨areaIndex (1,3,8),false,(341489/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 233, 14, 239, 282, 280, 4],⟨areaIndex (0,1,8),true,(161071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 234, 15, 240, 257, 32],⟨areaIndex (2,5,8),true,(148497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,2,9, false⟩,[12, 9, 16, 37, 257, 250, 45],⟨areaIndex (2,7,9),true,(4059/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[11, 236, 18, 239, 272, 23, 269],⟨areaIndex (1,2,8),true,(363711/1000000)⟩⟩, .regular ⟨.polynomial 32,[27, 237],⟨areaIndex (1,3,5),true,(386373/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(386373/500000)⟩, ⟨areaIndex (1,2,8),true,(363711/1000000)⟩, ⟨areaIndex (2,7,9),true,(4059/31250)⟩,
   ⟨areaIndex (2,5,8),true,(148497/1000000)⟩, ⟨areaIndex (0,1,8),true,(161071/1000000)⟩, ⟨areaIndex (1,3,8),false,(341489/500000)⟩,
   ⟨areaIndex (3,5,7),false,(270039/500000)⟩, ⟨areaIndex (3,8,9),true,(199601/1000000)⟩, ⟨areaIndex (5,6,7),true,(48729/250000)⟩,
   ⟨areaIndex (0,1,7),true,(18319/100000)⟩, ⟨areaIndex (1,2,7),false,(114753/250000)⟩, ⟨areaIndex (3,4,7),true,(118949/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 33,[238, 12],⟨areaIndex (3,5,6),true,(703013/1000000)⟩⟩, .regular ⟨.polynomial 2,[273, 19, 257],⟨areaIndex (1,2,5),true,(4277/12500)⟩⟩,
   .regular ⟨.polynomial 35,[268, 266, 13],⟨areaIndex (1,3,4),true,(304949/1000000)⟩⟩, .regular ⟨.polynomial 36,[187, 6, 247],⟨areaIndex (2,3,8),false,(665503/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[40, 6, 241],⟨areaIndex (2,5,9),true,(78251/200000)⟩⟩, .regular ⟨.polynomial 38,[257, 7, 240],⟨areaIndex (2,8,9),true,(19743/62500)⟩⟩,
   .regular ⟨.polynomial 39,[250, 25, 244],⟨areaIndex (3,5,7),true,(322291/1000000)⟩⟩, .regular ⟨.polynomial 40,[251, 14, 243],⟨areaIndex (3,5,9),true,(385601/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 275, 280, 8, 238],⟨areaIndex (1,5,6),true,(156363/1000000)⟩⟩, .regular ⟨.polynomial 5,[283, 272, 281, 273, 19],⟨areaIndex (1,4,6),true,(159453/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[49, 5, 270, 269, 194],⟨areaIndex (2,4,9),true,(127469/1000000)⟩⟩, .regular ⟨.polynomial 54,[298, 261, 38, 8, 235],⟨areaIndex (0,3,4),true,(67859/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(67859/500000)⟩, ⟨areaIndex (2,4,9),true,(127469/1000000)⟩, ⟨areaIndex (1,4,6),true,(159453/1000000)⟩,
   ⟨areaIndex (1,5,6),true,(156363/1000000)⟩, ⟨areaIndex (3,5,9),true,(385601/1000000)⟩, ⟨areaIndex (3,5,7),true,(322291/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(19743/62500)⟩, ⟨areaIndex (2,5,9),true,(78251/200000)⟩, ⟨areaIndex (2,3,8),false,(665503/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(304949/1000000)⟩, ⟨areaIndex (1,2,5),true,(4277/12500)⟩, ⟨areaIndex (3,5,6),true,(703013/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 57,[38, 4, 12, 272, 196],⟨areaIndex (1,3,9),true,(216111/1000000)⟩⟩, .regular ⟨.polynomial 42,[280, 6, 279, 12, 237],⟨areaIndex (3,6,7),true,(48349/500000)⟩⟩,
   .regular ⟨.polynomial 10,[288, 261, 11, 3, 236],⟨areaIndex (2,3,4),true,(130899/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 253, 259, 23, 21],⟨areaIndex (5,6,8),true,(7731/50000)⟩⟩,
   .regular ⟨.polynomial 55,[287, 9, 282, 52, 40],⟨areaIndex (2,3,7),true,(92419/500000)⟩⟩, .regular ⟨.polynomial 45,[255, 43, 269, 17, 20, 283, 22],⟨areaIndex (2,5,7),true,(42321/250000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 289, 13, 284, 278, 49, 202],⟨areaIndex (1,7,9),true,(47471/250000)⟩⟩, .regular ⟨.polynomial 46,[12, 293, 285, 278, 43, 201, 243],⟨areaIndex (2,4,7),true,(115029/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 273, 12, 292, 7, 276, 241],⟨areaIndex (2,3,6),true,(137011/1000000)⟩⟩, .regular ⟨.polynomial 47,[308, 3, 48, 292, 306, 4, 245],⟨areaIndex (0,2,7),true,(35119/200000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 274, 15, 23, 288, 25, 18],⟨areaIndex (1,5,7),true,(76219/250000)⟩⟩, .regular ⟨.polynomial 18,[11, 7, 271, 40, 302, 22, 37],⟨areaIndex (0,3,8),true,(131773/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(131773/1000000)⟩, ⟨areaIndex (1,5,7),true,(76219/250000)⟩, ⟨areaIndex (0,2,7),true,(35119/200000)⟩,
   ⟨areaIndex (2,3,6),true,(137011/1000000)⟩, ⟨areaIndex (2,4,7),true,(115029/1000000)⟩, ⟨areaIndex (1,7,9),true,(47471/250000)⟩,
   ⟨areaIndex (2,5,7),true,(42321/250000)⟩, ⟨areaIndex (2,3,7),true,(92419/500000)⟩, ⟨areaIndex (5,6,8),true,(7731/50000)⟩,
   ⟨areaIndex (2,3,4),true,(130899/1000000)⟩, ⟨areaIndex (3,6,7),true,(48349/500000)⟩, ⟨areaIndex (1,3,9),true,(216111/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 49,[50, 261, 290, 19, 295, 16, 245],⟨areaIndex (2,3,7),true,(18641/100000)⟩⟩, .regular ⟨.polynomial 19,[299, 263, 290, 277, 23, 45, 46],⟨areaIndex (1,7,8),true,(43353/250000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 303, 270],⟨areaIndex (0,3,5),true,(317773/1000000)⟩⟩, .regular ⟨.polynomial 22,[299, 294, 6],⟨areaIndex (1,2,3),true,(323011/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[300, 19, 284],⟨areaIndex (1,2,5),true,(342363/1000000)⟩⟩, .regular ⟨.polynomial 50,[253, 295, 22],⟨areaIndex (1,5,7),false,(570793/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 282, 50],⟨areaIndex (2,4,8),true,(40699/125000)⟩⟩, .regular ⟨.polynomial 53,[17, 50, 43],⟨areaIndex (3,6,8),true,(42019/125000)⟩⟩,
   .regular ⟨.polynomial 31,[17],⟨areaIndex (2,4,5),false,(869101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[266, 8, 314, 11, 312, 2, 281],⟨areaIndex (4,7,8),true,(58863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[265, 275, 311, 313, 315, 45, 27],⟨areaIndex (3,7,8),true,(27273/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,1,5, true⟩,[265, 14, 302, 307, 6, 35],⟨areaIndex (1,5,6),true,(19549/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,6),true,(19549/125000)⟩, ⟨areaIndex (3,7,8),true,(27273/200000)⟩, ⟨areaIndex (4,7,8),true,(58863/500000)⟩,
   ⟨areaIndex (2,4,5),false,(869101/1000000)⟩, ⟨areaIndex (3,6,8),true,(42019/125000)⟩, ⟨areaIndex (2,4,8),true,(40699/125000)⟩,
   ⟨areaIndex (1,5,7),false,(570793/1000000)⟩, ⟨areaIndex (1,2,5),true,(342363/1000000)⟩, ⟨areaIndex (1,2,3),true,(323011/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(317773/1000000)⟩, ⟨areaIndex (1,7,8),true,(43353/250000)⟩, ⟨areaIndex (2,3,7),true,(18641/100000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 6,0,5, true⟩,[265, 244, 26, 308, 321, 221, 316],⟨areaIndex (0,5,6),true,(78613/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[266, 245, 27, 309, 267, 219],⟨areaIndex (2,3,6),false,(23653/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[267, 246, 28, 310, 262, 222, 288],⟨areaIndex (3,5,6),false,(831571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,8, true⟩,[268, 247, 29, 311, 44, 35, 287],⟨areaIndex (3,6,8),false,(580459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,4,5, true⟩,[269, 248, 30, 312, 263, 7],⟨areaIndex (4,5,6),false,(766167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[269, 297, 5, 313, 15, 293, 279],⟨areaIndex (6,7,8),true,(25807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[262, 277, 23, 16, 39, 290, 289],⟨areaIndex (3,4,7),true,(59477/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[227, 36, 25, 18, 273, 271],⟨areaIndex (1,2,7),false,(7166/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[40, 9, 296, 19, 238, 331, 48],⟨areaIndex (0,1,7),true,(36679/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[41, 10, 297, 20, 301, 44, 29],⟨areaIndex (5,6,7),true,(39101/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[13, 287, 49, 15, 306, 293, 38],⟨areaIndex (3,8,9),true,(202617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[8, 1, 33, 40, 8],⟨areaIndex (3,5,7),false,(67421/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(67421/125000)⟩, ⟨areaIndex (3,8,9),true,(202617/1000000)⟩, ⟨areaIndex (5,6,7),true,(39101/200000)⟩,
   ⟨areaIndex (0,1,7),true,(36679/200000)⟩, ⟨areaIndex (1,2,7),false,(7166/15625)⟩, ⟨areaIndex (3,4,7),true,(59477/500000)⟩,
   ⟨areaIndex (6,7,8),true,(25807/250000)⟩, ⟨areaIndex (4,5,6),false,(766167/1000000)⟩, ⟨areaIndex (3,6,8),false,(580459/1000000)⟩,
   ⟨areaIndex (3,5,6),false,(831571/1000000)⟩, ⟨areaIndex (2,3,6),false,(23653/50000)⟩, ⟨areaIndex (0,5,6),true,(78613/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,1,3, true⟩,[9, 32, 16, 292, 272, 315],⟨areaIndex (1,3,8),false,(341027/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 287, 14, 293, 336, 334, 4],⟨areaIndex (0,1,8),true,(40299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[2, 288, 15, 294, 35, 17, 264],⟨areaIndex (2,4,8),false,(608741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 289, 16, 295, 312, 33],⟨areaIndex (2,5,8),true,(2977/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,2,9, false⟩,[12, 10, 17, 38, 312, 305, 46],⟨areaIndex (2,7,9),true,(13013/100000)⟩⟩, .regular ⟨.polynomial 32,[27, 291],⟨areaIndex (1,3,5),true,(386631/500000)⟩⟩,
   .regular ⟨.polynomial 33,[292, 12],⟨areaIndex (3,5,6),true,(351539/500000)⟩⟩, .regular ⟨.polynomial 2,[327, 19, 311],⟨areaIndex (1,2,5),true,(42799/125000)⟩⟩,
   .regular ⟨.polynomial 35,[322, 320, 13],⟨areaIndex (1,3,4),true,(152477/500000)⟩⟩, .regular ⟨.polynomial 36,[241, 5, 301],⟨areaIndex (2,3,8),false,(13303/20000)⟩⟩,
   .regular ⟨.polynomial 37,[40, 5, 295],⟨areaIndex (2,5,9),true,(196207/500000)⟩⟩, .regular ⟨.polynomial 38,[311, 6, 294],⟨areaIndex (2,8,9),true,(31613/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(31613/100000)⟩, ⟨areaIndex (2,5,9),true,(196207/500000)⟩, ⟨areaIndex (2,3,8),false,(13303/20000)⟩,
   ⟨areaIndex (1,3,4),true,(152477/500000)⟩, ⟨areaIndex (1,2,5),true,(42799/125000)⟩, ⟨areaIndex (3,5,6),true,(351539/500000)⟩,
   ⟨areaIndex (1,3,5),true,(386631/500000)⟩, ⟨areaIndex (2,7,9),true,(13013/100000)⟩, ⟨areaIndex (2,5,8),true,(2977/20000)⟩,
   ⟨areaIndex (2,4,8),false,(608741/1000000)⟩, ⟨areaIndex (0,1,8),true,(40299/250000)⟩, ⟨areaIndex (1,3,8),false,(341027/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 39,[304, 25, 298],⟨areaIndex (3,5,7),true,(64473/200000)⟩⟩, .regular ⟨.polynomial 40,[305, 14, 297],⟨areaIndex (3,5,9),true,(388617/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[336, 325, 334, 326, 18],⟨areaIndex (1,4,6),true,(39897/250000)⟩⟩, .regular ⟨.polynomial 41,[48, 4, 323, 322, 247],⟨areaIndex (2,4,9),true,(127793/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[351, 314, 37, 7, 288],⟨areaIndex (0,3,4),true,(135821/1000000)⟩⟩, .regular ⟨.polynomial 57,[37, 3, 11, 325, 249],⟨areaIndex (1,3,9),true,(43537/200000)⟩⟩,
   .regular ⟨.polynomial 42,[333, 5, 332, 11, 290],⟨areaIndex (3,6,7),true,(12089/125000)⟩⟩, .regular ⟨.polynomial 10,[341, 314, 10, 3, 289],⟨areaIndex (2,3,4),true,(5241/40000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 306, 312, 22, 20],⟨areaIndex (5,6,8),true,(154937/1000000)⟩⟩, .regular ⟨.polynomial 14,[341, 14, 336, 325, 31],⟨areaIndex (1,5,6),true,(78251/500000)⟩⟩,
   .regular ⟨.polynomial 45,[308, 42, 322, 16, 18, 336, 21],⟨areaIndex (2,5,7),true,(10611/62500)⟩⟩, .regular ⟨.polynomial 56,[9, 342, 12, 337, 331, 48, 255],⟨areaIndex (1,7,9),true,(95519/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(95519/500000)⟩, ⟨areaIndex (2,5,7),true,(10611/62500)⟩, ⟨areaIndex (1,5,6),true,(78251/500000)⟩,
   ⟨areaIndex (5,6,8),true,(154937/1000000)⟩, ⟨areaIndex (2,3,4),true,(5241/40000)⟩, ⟨areaIndex (3,6,7),true,(12089/125000)⟩,
   ⟨areaIndex (1,3,9),true,(43537/200000)⟩, ⟨areaIndex (0,3,4),true,(135821/1000000)⟩, ⟨areaIndex (2,4,9),true,(127793/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(39897/250000)⟩, ⟨areaIndex (3,5,9),true,(388617/1000000)⟩, ⟨areaIndex (3,5,7),true,(64473/200000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 46,[11, 346, 338, 331, 42, 254, 296],⟨areaIndex (2,4,7),true,(115203/1000000)⟩⟩, .regular ⟨.polynomial 58,[19, 326, 11, 345, 7, 329, 294],⟨areaIndex (2,3,6),true,(1719/12500)⟩⟩,
   .regular ⟨.polynomial 47,[361, 3, 47, 345, 359, 49, 298],⟨areaIndex (0,2,7),true,(35207/200000)⟩⟩, .regular ⟨.polynomial 18,[10, 6, 323, 38, 354, 20, 34],⟨areaIndex (0,3,8),true,(32973/250000)⟩⟩,
   .regular ⟨.polynomial 49,[48, 313, 342, 17, 347, 14, 297],⟨areaIndex (2,3,7),true,(187533/1000000)⟩⟩, .regular ⟨.polynomial 19,[351, 315, 342, 329, 21, 43, 44],⟨areaIndex (1,7,8),true,(8679/50000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 355, 322],⟨areaIndex (0,3,5),true,(79473/250000)⟩⟩, .regular ⟨.polynomial 22,[351, 346, 5],⟨areaIndex (1,2,3),true,(1011/3125)⟩⟩,
   .regular ⟨.polynomial 23,[352, 10, 336],⟨areaIndex (1,2,5),true,(171251/500000)⟩⟩, .regular ⟨.polynomial 50,[305, 347, 20],⟨areaIndex (1,5,7),false,(570719/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 334, 48],⟨areaIndex (2,4,8),true,(325929/1000000)⟩⟩, .regular ⟨.polynomial 53,[16, 48, 41],⟨areaIndex (3,6,8),true,(67261/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(67261/200000)⟩, ⟨areaIndex (2,4,8),true,(325929/1000000)⟩, ⟨areaIndex (1,5,7),false,(570719/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(171251/500000)⟩, ⟨areaIndex (1,2,3),true,(1011/3125)⟩, ⟨areaIndex (0,3,5),true,(79473/250000)⟩,
   ⟨areaIndex (1,7,8),true,(8679/50000)⟩, ⟨areaIndex (2,3,7),true,(187533/1000000)⟩, ⟨areaIndex (0,3,8),true,(32973/250000)⟩,
   ⟨areaIndex (0,2,7),true,(35207/200000)⟩, ⟨areaIndex (2,3,6),true,(1719/12500)⟩, ⟨areaIndex (2,4,7),true,(115203/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.support 59 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [24, 33] ⟨areaIndex (2,4,9),true,(25603/200000)⟩, .regular ⟨.polynomial 31,[17],⟨areaIndex (2,4,5),false,(34759/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[319, 9, 367, 11, 365, 3, 334],⟨areaIndex (4,7,8),true,(58881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[318, 328, 364, 366, 368, 44, 26],⟨areaIndex (3,7,8),true,(68189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,0,5, true⟩,[317, 296, 25, 360, 373, 273, 368],⟨areaIndex (0,5,6),true,(157261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[318, 297, 26, 361, 319, 271],⟨areaIndex (2,3,6),false,(472937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[319, 298, 27, 362, 314, 274, 340],⟨areaIndex (3,5,6),false,(207889/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,8, true⟩,[320, 299, 28, 363, 42, 33, 339],⟨areaIndex (3,6,8),false,(289887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,4,5, true⟩,[321, 300, 29, 364, 315, 6],⟨areaIndex (4,5,6),false,(766137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[321, 349, 23, 365, 15, 345, 331],⟨areaIndex (6,7,8),true,(413/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[314, 329, 22, 16, 37, 342, 341],⟨areaIndex (3,4,7),true,(23791/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[279, 34, 24, 18, 325, 323],⟨areaIndex (1,2,7),false,(14329/31250)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(14329/31250)⟩, ⟨areaIndex (3,4,7),true,(23791/200000)⟩, ⟨areaIndex (6,7,8),true,(413/4000)⟩,
   ⟨areaIndex (4,5,6),false,(766137/1000000)⟩, ⟨areaIndex (3,6,8),false,(289887/500000)⟩, ⟨areaIndex (3,5,6),false,(207889/250000)⟩,
   ⟨areaIndex (2,3,6),false,(472937/1000000)⟩, ⟨areaIndex (0,5,6),true,(157261/1000000)⟩, ⟨areaIndex (3,7,8),true,(68189/500000)⟩,
   ⟨areaIndex (4,7,8),true,(58881/500000)⟩, ⟨areaIndex (2,4,5),false,(34759/40000)⟩, ⟨areaIndex (2,4,9),true,(25603/200000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[38, 8, 348, 19, 290, 383, 46],⟨areaIndex (0,1,7),true,(183483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[39, 9, 349, 20, 353, 42, 28],⟨areaIndex (5,6,7),true,(97881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[12, 339, 46, 15, 358, 345, 36],⟨areaIndex (3,8,9),true,(203877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[8, 1, 32, 38, 8],⟨areaIndex (3,5,7),false,(269541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, true⟩,[9, 31, 16, 344, 324, 367],⟨areaIndex (1,3,8),false,(85209/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 339, 13, 345, 388, 386, 4],⟨areaIndex (0,1,8),true,(161247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[2, 340, 14, 346, 34, 16, 316],⟨areaIndex (2,4,8),false,(608499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 341, 15, 347, 364, 32],⟨areaIndex (2,5,8),true,(74507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,2,9, false⟩,[12, 10, 16, 37, 364, 357, 44],⟨areaIndex (2,7,9),true,(6511/50000)⟩⟩, .regular ⟨.polynomial 32,[27, 343],⟨areaIndex (1,3,5),true,(77343/100000)⟩⟩,
   .regular ⟨.polynomial 33,[344, 12],⟨areaIndex (3,5,6),true,(7031/10000)⟩⟩, .regular ⟨.polynomial 35,[373, 371, 12],⟨areaIndex (1,3,4),true,(60991/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(60991/200000)⟩, ⟨areaIndex (3,5,6),true,(7031/10000)⟩, ⟨areaIndex (1,3,5),true,(77343/100000)⟩,
   ⟨areaIndex (2,7,9),true,(6511/50000)⟩, ⟨areaIndex (2,5,8),true,(74507/500000)⟩, ⟨areaIndex (2,4,8),false,(608499/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(161247/1000000)⟩, ⟨areaIndex (1,3,8),false,(85209/125000)⟩, ⟨areaIndex (3,5,7),false,(269541/500000)⟩,
   ⟨areaIndex (3,8,9),true,(203877/1000000)⟩, ⟨areaIndex (5,6,7),true,(97881/500000)⟩, ⟨areaIndex (0,1,7),true,(183483/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 36,[292, 4, 352],⟨areaIndex (2,3,8),false,(332493/500000)⟩⟩, .regular ⟨.polynomial 37,[38, 4, 346],⟨areaIndex (2,5,9),true,(98249/250000)⟩⟩,
   .regular ⟨.polynomial 38,[362, 5, 345],⟨areaIndex (2,8,9),true,(15811/50000)⟩⟩, .regular ⟨.polynomial 39,[355, 23, 349],⟨areaIndex (3,5,7),true,(161189/500000)⟩⟩,
   .regular ⟨.polynomial 40,[356, 13, 348],⟨areaIndex (3,5,9),true,(389877/1000000)⟩⟩, .regular ⟨.polynomial 5,[387, 376, 385, 377, 17],⟨areaIndex (1,4,6),true,(159621/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[401, 364, 35, 6, 338],⟨areaIndex (0,3,4),true,(67929/500000)⟩⟩, .regular ⟨.polynomial 57,[35, 2, 9, 375, 299],⟨areaIndex (1,3,9),true,(21837/100000)⟩⟩,
   .regular ⟨.polynomial 42,[383, 4, 382, 9, 340],⟨areaIndex (3,6,7),true,(19343/200000)⟩⟩, .regular ⟨.polynomial 10,[391, 364, 9, 32, 339],⟨areaIndex (2,3,4),true,(131111/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 356, 362, 20, 18],⟨areaIndex (5,6,8),true,(155067/1000000)⟩⟩, .regular ⟨.polynomial 14,[391, 12, 386, 375, 29],⟨areaIndex (1,5,6),true,(156547/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,6),true,(156547/1000000)⟩, ⟨areaIndex (5,6,8),true,(155067/1000000)⟩, ⟨areaIndex (2,3,4),true,(131111/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(19343/200000)⟩, ⟨areaIndex (1,3,9),true,(21837/100000)⟩, ⟨areaIndex (0,3,4),true,(67929/500000)⟩,
   ⟨areaIndex (1,4,6),true,(159621/1000000)⟩, ⟨areaIndex (3,5,9),true,(389877/1000000)⟩, ⟨areaIndex (3,5,7),true,(161189/500000)⟩,
   ⟨areaIndex (2,8,9),true,(15811/50000)⟩, ⟨areaIndex (2,5,9),true,(98249/250000)⟩, ⟨areaIndex (2,3,8),false,(332493/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 45,[358, 40, 372, 14, 16, 386, 19],⟨areaIndex (2,5,7),true,(33997/200000)⟩⟩, .regular ⟨.polynomial 46,[9, 395, 387, 380, 39, 303, 345],⟨areaIndex (2,4,7),true,(23047/200000)⟩⟩,
   .regular ⟨.polynomial 58,[16, 375, 9, 394, 6, 378, 343],⟨areaIndex (2,3,6),true,(137731/1000000)⟩⟩, .regular ⟨.polynomial 47,[410, 2, 44, 394, 408, 46, 347],⟨areaIndex (0,2,7),true,(176259/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 5, 372, 35, 403, 17, 31],⟨areaIndex (0,3,8),true,(26387/200000)⟩⟩, .regular ⟨.polynomial 49,[45, 362, 391, 15, 396, 12, 346],⟨areaIndex (2,3,7),true,(94009/500000)⟩⟩,
   .regular ⟨.polynomial 19,[400, 364, 391, 378, 45, 39, 40],⟨areaIndex (1,7,8),true,(86817/500000)⟩⟩, .regular ⟨.polynomial 21,[2, 404, 371],⟨areaIndex (0,3,5),true,(63587/200000)⟩⟩,
   .regular ⟨.polynomial 22,[400, 395, 5],⟨areaIndex (1,2,3),true,(323731/1000000)⟩⟩, .regular ⟨.polynomial 23,[401, 9, 385],⟨areaIndex (1,2,5),true,(342547/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[354, 396, 18],⟨areaIndex (1,5,7),false,(285353/500000)⟩⟩, .regular ⟨.polynomial 51,[9, 383, 44],⟨areaIndex (2,4,8),true,(325997/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(325997/1000000)⟩, ⟨areaIndex (1,5,7),false,(285353/500000)⟩, ⟨areaIndex (1,2,5),true,(342547/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(323731/1000000)⟩, ⟨areaIndex (0,3,5),true,(63587/200000)⟩, ⟨areaIndex (1,7,8),true,(86817/500000)⟩,
   ⟨areaIndex (2,3,7),true,(94009/500000)⟩, ⟨areaIndex (0,3,8),true,(26387/200000)⟩, ⟨areaIndex (0,2,7),true,(176259/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(137731/1000000)⟩, ⟨areaIndex (2,4,7),true,(23047/200000)⟩, ⟨areaIndex (2,5,7),true,(33997/200000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 53,[15, 44, 38],⟨areaIndex (3,6,8),true,(336343/1000000)⟩⟩, .support 59 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [22, 30] ⟨areaIndex (2,4,9),true,(64063/500000)⟩,
   .regular ⟨.polynomial 31,[16],⟨areaIndex (2,4,5),false,(868889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[368, 9, 416, 11, 414, 3, 383],⟨areaIndex (4,7,8),true,(117769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[367, 377, 413, 415, 417, 41, 24],⟨areaIndex (3,7,8),true,(136381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,0,5, true⟩,[366, 345, 23, 409, 422, 322, 417],⟨areaIndex (0,5,6),true,(157269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[367, 346, 24, 410, 368, 320],⟨areaIndex (2,3,6),false,(118227/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[368, 347, 25, 411, 363, 323, 389],⟨areaIndex (3,5,6),false,(831553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,3,8, true⟩,[369, 348, 26, 412, 39, 31, 388],⟨areaIndex (3,6,8),false,(579487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,4,5, true⟩,[370, 349, 27, 413, 364, 6],⟨areaIndex (4,5,6),false,(383059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,4,5, true⟩,[371, 20, 406, 413, 365, 7],⟨areaIndex (4,5,7),false,(67891/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[371, 399, 23, 415, 16, 395, 381],⟨areaIndex (6,7,8),true,(103257/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(103257/1000000)⟩, ⟨areaIndex (4,5,7),false,(67891/125000)⟩, ⟨areaIndex (4,5,6),false,(383059/500000)⟩,
   ⟨areaIndex (3,6,8),false,(579487/1000000)⟩, ⟨areaIndex (3,5,6),false,(831553/1000000)⟩, ⟨areaIndex (2,3,6),false,(118227/250000)⟩,
   ⟨areaIndex (0,5,6),true,(157269/1000000)⟩, ⟨areaIndex (3,7,8),true,(136381/1000000)⟩, ⟨areaIndex (4,7,8),true,(117769/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(868889/1000000)⟩, ⟨areaIndex (2,4,9),true,(64063/500000)⟩, ⟨areaIndex (3,6,8),true,(336343/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[328, 32, 23, 18, 374, 372],⟨areaIndex (1,2,7),false,(229251/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[36, 8, 397, 19, 339, 432, 43],⟨areaIndex (0,1,7),true,(91761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[37, 9, 398, 20, 402, 39, 27],⟨areaIndex (5,6,7),true,(6121/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[12, 388, 43, 15, 407, 394, 34],⟨areaIndex (3,8,9),true,(6387/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[8, 1, 31, 36, 8],⟨areaIndex (3,5,7),false,(269483/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, true⟩,[9, 30, 16, 393, 373, 416],⟨areaIndex (1,3,8),false,(681517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 388, 13, 394, 437, 435, 4],⟨areaIndex (0,1,8),true,(161269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[2, 389, 14, 395, 33, 16, 365],⟨areaIndex (2,4,8),false,(152093/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 390, 15, 396, 413, 31],⟨areaIndex (2,5,8),true,(74541/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,2,9, false⟩,[12, 9, 16, 36, 413, 406, 42],⟨areaIndex (2,7,9),true,(65127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[11, 392, 18, 395, 428, 24, 425],⟨areaIndex (1,2,8),true,(363839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[12, 393, 19, 396, 363, 411, 409],⟨areaIndex (2,6,8),true,(26827/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(26827/250000)⟩, ⟨areaIndex (1,2,8),true,(363839/1000000)⟩, ⟨areaIndex (2,7,9),true,(65127/500000)⟩,
   ⟨areaIndex (2,5,8),true,(74541/500000)⟩, ⟨areaIndex (2,4,8),false,(152093/250000)⟩, ⟨areaIndex (0,1,8),true,(161269/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(681517/1000000)⟩, ⟨areaIndex (3,5,7),false,(269483/500000)⟩, ⟨areaIndex (3,8,9),true,(6387/31250)⟩,
   ⟨areaIndex (5,6,7),true,(6121/31250)⟩, ⟨areaIndex (0,1,7),true,(91761/500000)⟩, ⟨areaIndex (1,2,7),false,(229251/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 32,[29, 394],⟨areaIndex (1,3,5),true,(193371/250000)⟩⟩, .regular ⟨.polynomial 33,[395, 13],⟨areaIndex (3,5,6),true,(703107/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[342, 5, 402],⟨areaIndex (2,3,8),false,(332459/500000)⟩⟩, .regular ⟨.polynomial 37,[38, 5, 396],⟨areaIndex (2,5,9),true,(393239/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[412, 6, 395],⟨areaIndex (2,8,9),true,(158127/500000)⟩⟩, .regular ⟨.polynomial 39,[405, 24, 399],⟨areaIndex (3,5,7),true,(322381/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[406, 14, 398],⟨areaIndex (3,5,9),true,(24399/62500)⟩⟩, .regular ⟨.polynomial 5,[437, 426, 435, 427, 18],⟨areaIndex (1,4,6),true,(15963/100000)⟩⟩,
   .regular ⟨.polynomial 54,[451, 414, 36, 56, 388],⟨areaIndex (0,3,4),true,(135871/1000000)⟩⟩, .regular ⟨.polynomial 57,[36, 2, 8, 425, 349],⟨areaIndex (1,3,9),true,(218647/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[433, 4, 432, 8, 390],⟨areaIndex (3,6,7),true,(24179/250000)⟩⟩, .regular ⟨.polynomial 10,[441, 414, 59, 33, 389],⟨areaIndex (2,3,4),true,(65577/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(65577/500000)⟩, ⟨areaIndex (3,6,7),true,(24179/250000)⟩, ⟨areaIndex (1,3,9),true,(218647/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(135871/1000000)⟩, ⟨areaIndex (1,4,6),true,(15963/100000)⟩, ⟨areaIndex (3,5,9),true,(24399/62500)⟩,
   ⟨areaIndex (3,5,7),true,(322381/1000000)⟩, ⟨areaIndex (2,8,9),true,(158127/500000)⟩, ⟨areaIndex (2,5,9),true,(393239/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(332459/500000)⟩, ⟨areaIndex (3,5,6),true,(703107/1000000)⟩, ⟨areaIndex (1,3,5),true,(193371/250000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 44,[10, 406, 412, 21, 19],⟨areaIndex (5,6,8),true,(155121/1000000)⟩⟩, .regular ⟨.polynomial 14,[441, 11, 436, 425, 30],⟨areaIndex (1,5,6),true,(78279/500000)⟩⟩,
   .regular ⟨.polynomial 45,[408, 41, 422, 13, 17, 436, 20],⟨areaIndex (2,5,7),true,(17007/100000)⟩⟩, .regular ⟨.polynomial 46,[9, 445, 437, 430, 40, 353, 395],⟨areaIndex (2,4,7),true,(57621/500000)⟩⟩,
   .regular ⟨.polynomial 58,[15, 425, 9, 444, 6, 428, 393],⟨areaIndex (2,3,6),true,(68907/500000)⟩⟩, .regular ⟨.polynomial 47,[460, 2, 45, 444, 458, 47, 397],⟨areaIndex (0,2,7),true,(5511/31250)⟩⟩,
   .regular ⟨.polynomial 48,[17, 426, 12, 19, 440, 21, 15],⟨areaIndex (1,5,7),true,(305441/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 6, 423, 37, 454, 17, 33],⟨areaIndex (0,3,8),true,(8247/62500)⟩⟩,
   .regular ⟨.polynomial 49,[47, 413, 442, 16, 447, 13, 397],⟨areaIndex (2,3,7),true,(37643/200000)⟩⟩, .regular ⟨.polynomial 19,[451, 415, 442, 429, 47, 41, 42],⟨areaIndex (1,7,8),true,(8683/50000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 455, 422],⟨areaIndex (0,3,5),true,(4968/15625)⟩⟩, .regular ⟨.polynomial 22,[451, 446, 6],⟨areaIndex (1,2,3),true,(161907/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(161907/500000)⟩, ⟨areaIndex (0,3,5),true,(4968/15625)⟩, ⟨areaIndex (1,7,8),true,(8683/50000)⟩,
   ⟨areaIndex (2,3,7),true,(37643/200000)⟩, ⟨areaIndex (0,3,8),true,(8247/62500)⟩, ⟨areaIndex (1,5,7),true,(305441/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(5511/31250)⟩, ⟨areaIndex (2,3,6),true,(68907/500000)⟩, ⟨areaIndex (2,4,7),true,(57621/500000)⟩,
   ⟨areaIndex (2,5,7),true,(17007/100000)⟩, ⟨areaIndex (1,5,6),true,(78279/500000)⟩, ⟨areaIndex (5,6,8),true,(155121/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 23,[452, 10, 436],⟨areaIndex (1,2,5),true,(171279/500000)⟩⟩, .regular ⟨.polynomial 50,[405, 447, 19],⟨areaIndex (1,5,7),false,(570703/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 434, 46],⟨areaIndex (2,4,8),true,(326011/1000000)⟩⟩, .regular ⟨.polynomial 53,[16, 46, 39],⟨areaIndex (3,6,8),true,(168177/500000)⟩⟩,
   .support 59 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [23, 32] ⟨areaIndex (2,4,9),true,(128179/1000000)⟩, .regular ⟨.polynomial 31,[17],⟨areaIndex (2,4,5),false,(434423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[419, 9, 467, 12, 465, 3, 434],⟨areaIndex (4,7,8),true,(11777/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[416, 395, 23, 459, 417, 369],⟨areaIndex (2,3,6),false,(472899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[417, 396, 24, 460, 412, 372, 438],⟨areaIndex (3,5,6),false,(12993/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,8, true⟩,[418, 397, 25, 461, 39, 30, 437],⟨areaIndex (3,6,8),false,(579371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[418, 446, 20, 462, 12, 442, 428],⟨areaIndex (6,7,8),true,(5163/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,4, false⟩,[415, 29, 16, 457, 465, 373, 450],⟨areaIndex (2,4,7),true,(115243/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(115243/1000000)⟩, ⟨areaIndex (6,7,8),true,(5163/50000)⟩, ⟨areaIndex (3,6,8),false,(579371/1000000)⟩,
   ⟨areaIndex (3,5,6),false,(12993/15625)⟩, ⟨areaIndex (2,3,6),false,(472899/1000000)⟩, ⟨areaIndex (4,7,8),true,(11777/100000)⟩,
   ⟨areaIndex (2,4,5),false,(434423/500000)⟩, ⟨areaIndex (2,4,9),true,(128179/1000000)⟩, ⟨areaIndex (3,6,8),true,(168177/500000)⟩,
   ⟨areaIndex (2,4,8),true,(326011/1000000)⟩, ⟨areaIndex (1,5,7),false,(570703/1000000)⟩, ⟨areaIndex (1,2,5),true,(171279/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[376, 30, 21, 15, 422, 420],⟨areaIndex (1,2,7),false,(458493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[34, 56, 445, 16, 387, 480, 42],⟨areaIndex (0,1,7),true,(91769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[35, 57, 446, 17, 450, 36, 25],⟨areaIndex (5,6,7),true,(97959/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[9, 436, 42, 12, 455, 442, 32],⟨areaIndex (3,8,9),true,(40917/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[7, 1, 29, 34, 7],⟨areaIndex (3,5,7),false,(269459/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, true⟩,[8, 28, 13, 441, 421, 464],⟨areaIndex (1,3,8),false,(681453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 436, 61, 442, 485, 483, 4],⟨areaIndex (0,1,8),true,(80639/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[2, 437, 62, 443, 31, 13, 413],⟨areaIndex (2,4,8),false,(608313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 438, 63, 444, 461, 29],⟨areaIndex (2,5,8),true,(14911/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,2,9, false⟩,[11, 10, 64, 34, 461, 454, 40],⟨areaIndex (2,7,9),true,(32567/250000)⟩⟩,
   .regular ⟨.polynomial 32,[24, 440],⟨areaIndex (1,3,5),true,(77351/100000)⟩⟩, .regular ⟨.polynomial 33,[441, 12],⟨areaIndex (3,5,6),true,(70311/100000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(70311/100000)⟩, ⟨areaIndex (1,3,5),true,(77351/100000)⟩, ⟨areaIndex (2,7,9),true,(32567/250000)⟩,
   ⟨areaIndex (2,5,8),true,(14911/100000)⟩, ⟨areaIndex (2,4,8),false,(608313/1000000)⟩, ⟨areaIndex (0,1,8),true,(80639/500000)⟩,
   ⟨areaIndex (1,3,8),false,(681453/1000000)⟩, ⟨areaIndex (3,5,7),false,(269459/500000)⟩, ⟨areaIndex (3,8,9),true,(40917/200000)⟩,
   ⟨areaIndex (5,6,7),true,(97959/500000)⟩, ⟨areaIndex (0,1,7),true,(91769/500000)⟩, ⟨areaIndex (1,2,7),false,(458493/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 36,[388, 3, 448],⟨areaIndex (2,3,8),false,(66489/100000)⟩⟩, .regular ⟨.polynomial 60,[13, 457, 18],⟨areaIndex (2,4,8),true,(326013/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[35, 4, 443],⟨areaIndex (2,5,9),true,(196669/500000)⟩⟩, .regular ⟨.polynomial 38,[459, 5, 442],⟨areaIndex (2,8,9),true,(79067/250000)⟩⟩,
   .regular ⟨.polynomial 40,[452, 12, 444],⟨areaIndex (3,5,9),true,(78117/200000)⟩⟩, .regular ⟨.polynomial 61,[42, 72, 18],⟨areaIndex (3,6,8),true,(336357/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[484, 473, 482, 474, 17],⟨areaIndex (1,4,6),true,(159633/1000000)⟩⟩, .regular ⟨.polynomial 57,[31, 2, 8, 471, 395],⟨areaIndex (1,3,9),true,(218757/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[486, 459, 104, 27, 434],⟨areaIndex (2,3,4),true,(65587/500000)⟩⟩, .regular ⟨.polynomial 44,[9, 451, 457, 18, 16],⟨areaIndex (5,6,8),true,(155143/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[486, 10, 481, 470, 26],⟨areaIndex (1,5,6),true,(78281/500000)⟩⟩, .regular ⟨.polynomial 45,[453, 35, 467, 12, 14, 481, 17],⟨areaIndex (2,5,7),true,(21263/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(21263/125000)⟩, ⟨areaIndex (1,5,6),true,(78281/500000)⟩, ⟨areaIndex (5,6,8),true,(155143/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(65587/500000)⟩, ⟨areaIndex (1,3,9),true,(218757/1000000)⟩, ⟨areaIndex (1,4,6),true,(159633/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(336357/1000000)⟩, ⟨areaIndex (3,5,9),true,(78117/200000)⟩, ⟨areaIndex (2,8,9),true,(79067/250000)⟩,
   ⟨areaIndex (2,5,9),true,(196669/500000)⟩, ⟨areaIndex (2,4,8),true,(326013/1000000)⟩, ⟨areaIndex (2,3,8),false,(66489/100000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 58,[13, 469, 7, 488, 4, 472, 437],⟨areaIndex (2,3,6),true,(17231/125000)⟩⟩, .regular ⟨.polynomial 47,[504, 1, 38, 488, 502, 40, 441],⟨areaIndex (0,2,7),true,(176389/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[38, 455, 484, 11, 489, 9, 439],⟨areaIndex (2,3,7),true,(188293/1000000)⟩⟩, .regular ⟨.polynomial 19,[493, 457, 484, 471, 38, 32, 33],⟨areaIndex (1,7,8),true,(173671/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[492, 487, 3],⟨areaIndex (1,2,3),true,(40481/125000)⟩⟩, .regular ⟨.polynomial 23,[493, 6, 477],⟨areaIndex (1,2,5),true,(171281/500000)⟩⟩,
   .support 59 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [14, 22] ⟨areaIndex (2,4,9),true,(128203/1000000)⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (2,4,5),false,(434413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[457, 5, 505, 6, 503, 18, 472],⟨areaIndex (4,7,8),true,(117771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,0,5, true⟩,[454, 433, 14, 497, 510, 410, 505],⟨areaIndex (0,5,6),true,(19659/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[455, 434, 15, 498, 456, 408],⟨areaIndex (2,3,6),false,(472897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,8, true⟩,[456, 435, 16, 499, 29, 22, 475],⟨areaIndex (3,6,8),false,(579323/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,6,8),false,(579323/1000000)⟩, ⟨areaIndex (2,3,6),false,(472897/1000000)⟩, ⟨areaIndex (0,5,6),true,(19659/125000)⟩,
   ⟨areaIndex (4,7,8),true,(117771/1000000)⟩, ⟨areaIndex (2,4,5),false,(434413/500000)⟩, ⟨areaIndex (2,4,9),true,(128203/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(171281/500000)⟩, ⟨areaIndex (1,2,3),true,(40481/125000)⟩, ⟨areaIndex (1,7,8),true,(173671/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(188293/1000000)⟩, ⟨areaIndex (0,2,7),true,(176389/1000000)⟩, ⟨areaIndex (2,3,6),true,(17231/125000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,4,5, true⟩,[457, 36, 492, 499, 451, 4],⟨areaIndex (4,5,7),false,(6789/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[457, 485, 14, 501, 9, 481, 467],⟨areaIndex (6,7,8),true,(103261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[414, 68, 14, 11, 460, 458],⟨areaIndex (1,2,7),false,(45849/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[26, 94, 483, 12, 425, 518, 32],⟨areaIndex (0,1,7),true,(22943/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[27, 95, 484, 13, 488, 28, 18],⟨areaIndex (5,6,7),true,(6123/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[9, 474, 32, 27, 493, 480, 24],⟨areaIndex (3,8,9),true,(204663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[45, 1, 67, 72, 45],⟨areaIndex (3,5,7),false,(5389/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, true⟩,[46, 21, 25, 479, 459, 502],⟨areaIndex (1,3,8),false,(340713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 474, 99, 480, 523, 521, 4],⟨areaIndex (0,1,8),true,(161281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 475, 100, 481, 498, 21],⟨areaIndex (2,5,8),true,(149121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[3, 476, 101, 482, 34, 5],⟨areaIndex (5,6,8),true,(155151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,2,9, false⟩,[11, 9, 102, 72, 499, 492, 31],⟨areaIndex (2,7,9),true,(130273/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(130273/1000000)⟩, ⟨areaIndex (5,6,8),true,(155151/1000000)⟩, ⟨areaIndex (2,5,8),true,(149121/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(161281/1000000)⟩, ⟨areaIndex (1,3,8),false,(340713/500000)⟩, ⟨areaIndex (3,5,7),false,(5389/10000)⟩,
   ⟨areaIndex (3,8,9),true,(204663/1000000)⟩, ⟨areaIndex (5,6,7),true,(6123/31250)⟩, ⟨areaIndex (0,1,7),true,(22943/125000)⟩,
   ⟨areaIndex (1,2,7),false,(45849/100000)⟩, ⟨areaIndex (6,7,8),true,(103261/1000000)⟩, ⟨areaIndex (4,5,7),false,(6789/12500)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[11, 478, 15, 481, 514, 18, 511],⟨areaIndex (1,2,8),true,(90961/250000)⟩⟩, .regular ⟨.polynomial 32,[21, 479],⟨areaIndex (1,3,5),true,(773521/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[480, 12],⟨areaIndex (3,5,6),true,(703111/1000000)⟩⟩, .regular ⟨.polynomial 62,[12, 506, 497],⟨areaIndex (1,2,6),false,(27249/100000)⟩⟩,
   .regular ⟨.polynomial 36,[428, 6, 488],⟨areaIndex (2,3,8),false,(664879/1000000)⟩⟩, .regular ⟨.polynomial 37,[29, 5, 482],⟨areaIndex (2,5,9),true,(393377/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[498, 6, 481],⟨areaIndex (2,8,9),true,(316273/1000000)⟩⟩, .regular ⟨.polynomial 40,[491, 13, 483],⟨areaIndex (3,5,9),true,(390663/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[522, 511, 520, 512, 17],⟨areaIndex (1,4,6),true,(79817/500000)⟩⟩, .regular ⟨.polynomial 57,[28, 1, 7, 509, 433],⟨areaIndex (1,3,9),true,(218801/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[524, 497, 142, 27, 472],⟨areaIndex (2,3,4),true,(8199/62500)⟩⟩, .regular ⟨.polynomial 14,[523, 8, 518, 507, 24],⟨areaIndex (1,5,6),true,(156563/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,5,6),true,(156563/1000000)⟩, ⟨areaIndex (2,3,4),true,(8199/62500)⟩, ⟨areaIndex (1,3,9),true,(218801/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(79817/500000)⟩, ⟨areaIndex (3,5,9),true,(390663/1000000)⟩, ⟨areaIndex (2,8,9),true,(316273/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(393377/1000000)⟩, ⟨areaIndex (2,3,8),false,(664879/1000000)⟩, ⟨areaIndex (1,2,6),false,(27249/100000)⟩,
   ⟨areaIndex (3,5,6),true,(703111/1000000)⟩, ⟨areaIndex (1,3,5),true,(773521/1000000)⟩, ⟨areaIndex (1,2,8),true,(90961/250000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 45,[490, 31, 504, 10, 14, 518, 16],⟨areaIndex (2,5,7),true,(170119/1000000)⟩⟩, .regular ⟨.polynomial 58,[11, 506, 5, 525, 3, 509, 474],⟨areaIndex (2,3,6),true,(137861/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 506, 92, 13, 520, 16, 9],⟨areaIndex (1,5,7),true,(4773/15625)⟩⟩, .regular ⟨.polynomial 49,[34, 492, 521, 9, 526, 7, 476],⟨areaIndex (2,3,7),true,(47081/250000)⟩⟩,
   .regular ⟨.polynomial 19,[530, 494, 521, 508, 34, 31, 32],⟨areaIndex (1,7,8),true,(43419/250000)⟩⟩, .regular ⟨.polynomial 22,[529, 524, 3],⟨areaIndex (1,2,3),true,(323861/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[5, 18, 495],⟨areaIndex (2,5,9),true,(24587/62500)⟩⟩, .regular ⟨.polynomial 31,[8],⟨areaIndex (2,4,5),false,(54301/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[489, 468, 11, 532, 484, 444, 510],⟨areaIndex (3,5,6),false,(831551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,8, true⟩,[490, 469, 12, 533, 25, 16, 509],⟨areaIndex (3,6,8),false,(289651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[490, 518, 10, 534, 5, 514, 500],⟨areaIndex (6,7,8),true,(51631/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[18, 126, 515, 7, 457, 550, 26],⟨areaIndex (0,1,7),true,(91773/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(91773/500000)⟩, ⟨areaIndex (6,7,8),true,(51631/500000)⟩, ⟨areaIndex (3,6,8),false,(289651/500000)⟩,
   ⟨areaIndex (3,5,6),false,(831551/1000000)⟩, ⟨areaIndex (2,4,5),false,(54301/62500)⟩, ⟨areaIndex (2,5,9),true,(24587/62500)⟩,
   ⟨areaIndex (1,2,3),true,(323861/1000000)⟩, ⟨areaIndex (1,7,8),true,(43419/250000)⟩, ⟨areaIndex (2,3,7),true,(47081/250000)⟩,
   ⟨areaIndex (1,5,7),true,(4773/15625)⟩, ⟨areaIndex (2,3,6),true,(137861/1000000)⟩, ⟨areaIndex (2,5,7),true,(170119/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[19, 127, 516, 8, 520, 21, 25],⟨areaIndex (5,6,7),true,(195943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[4, 0, 98, 103, 4],⟨areaIndex (3,5,7),false,(134723/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 504, 129, 510, 553, 551, 2],⟨areaIndex (0,1,8),true,(80641/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 505, 130, 511, 25, 12],⟨areaIndex (1,5,8),true,(5819/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,7, true⟩,[2, 506, 131, 512, 534, 86],⟨areaIndex (1,7,8),false,(178837/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 507, 132, 513, 530, 16],⟨areaIndex (2,5,8),true,(74563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,2,9, false⟩,[8, 7, 133, 103, 530, 523, 23],⟨areaIndex (2,7,9),true,(32569/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(32569/250000)⟩, ⟨areaIndex (2,5,8),true,(74563/500000)⟩, ⟨areaIndex (1,7,8),false,(178837/500000)⟩,
   ⟨areaIndex (1,5,8),true,(5819/31250)⟩, ⟨areaIndex (0,1,8),true,(80641/500000)⟩, ⟨areaIndex (3,5,7),false,(134723/250000)⟩,
   ⟨areaIndex (5,6,7),true,(195943/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(80641/500000)⟩,
   ⟨areaIndex (0,5,6),true,(19659/125000)⟩, ⟨areaIndex (0,5,9),true,(9341/25000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(323861/1000000)⟩, ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),false,(27249/100000)⟩, ⟨areaIndex (1,2,7),true,(279/1000)⟩, ⟨areaIndex (1,3,4),true,(60991/200000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(79817/500000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(5819/31250)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),false,(178837/500000)⟩, ⟨areaIndex (2,3,4),true,(8199/62500)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,8),false,(664879/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,5),false,(54301/62500)⟩, ⟨areaIndex (2,5,7),true,(170119/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(74563/500000)⟩, ⟨areaIndex (2,5,9),true,(24587/62500)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,6,8),true,(26827/250000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(32569/250000)⟩,
   ⟨areaIndex (2,8,9),true,(316273/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(703111/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhmStage0
