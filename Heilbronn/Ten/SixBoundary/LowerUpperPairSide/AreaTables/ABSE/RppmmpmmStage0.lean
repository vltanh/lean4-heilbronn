module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((524753/1000000),(394979/500000)), ((195687/1000000),(110689/250000)), ((316153/500000),(1407/1600)), ((830021/1000000),(907/1000)), ((381927/1000000),(708943/1000000)), ((830021/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((12379/50000),(249939/500000)), ((98997/250000),(2033/3125)), ((8553/15625),(201941/250000)), ((495419/1000000),(28423/40000)), ((24687/31250),(1)), ((136021/1000000),(213/1000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) false,
   Bracket.fact (5,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(117312503439/250000000000)⟩, ⟨areaIndex (3,5,9),false,(98813811/125000000)⟩, ⟨areaIndex (3,4,9),false,(496052791467/1000000000000)⟩,
   ⟨areaIndex (2,5,9),false,(251187589/500000000)⟩, ⟨areaIndex (2,5,8),false,(12495176719/20000000000)⟩, ⟨areaIndex (2,3,5),false,(470597771/500000000)⟩,
   ⟨areaIndex (1,4,5),false,(708943/1000000)⟩, ⟨areaIndex (1,3,9),false,(620108432427/1000000000000)⟩, ⟨areaIndex (1,3,7),false,(1686079027/3125000000)⟩,
   ⟨areaIndex (1,3,5),false,(981801109/1000000000)⟩, ⟨areaIndex (1,2,3),false,(77513127/125000000)⟩, ⟨areaIndex (0,8,9),false,(31239107203/62500000000)⟩,
   ⟨areaIndex (0,3,9),false,(770979/1000000)⟩, ⟨areaIndex (0,2,8),false,(293952643357/500000000000)⟩, ⟨areaIndex (0,2,3),false,(714305447/800000000)⟩,
   ⟨areaIndex (0,1,4),false,(326516275073/500000000000)⟩, ⟨areaIndex (0,1,3),false,(105222380969/125000000000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,7),true,(179461/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(830021/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(10888457677/31250000000)⟩, ⟨areaIndex (1,4,9),true,(290530169/1000000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(1094594097/3125000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(830021/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(3146609611/20000000000)⟩,
   ⟨areaIndex (1,2,4),true,(3791/20000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(193142828697/500000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(63532946697/500000000000)⟩, ⟨areaIndex (0,2,3),true,(89721973501/125000000000)⟩,
   ⟨areaIndex (0,1,9),true,(3030413107/12500000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(1989338623/20000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) false false
      [((-1),[10, 13]), ((1),[5, 10]), ((1),[11, 12]), ((-1),[5, 12])] (117312503439/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (98813811/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (496052791467/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (251187589/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (12495176719/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (470597771/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (708943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (620108432427/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,7) true false
      [((1),[9]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[1, 3])] (1686079027/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (981801109/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (77513127/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (31239107203/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (770979/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (293952643357/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (714305447/800000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (326516275073/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (105222380969/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,7) true true
      [((1),[9]), ((1),[5, 8]), ((-1),[5]), ((-1),[3, 8])] (179461/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (830021/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (10888457677/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (290530169/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (1094594097/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (830021/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (3146609611/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (3791/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (193142828697/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (63532946697/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (89721973501/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (3030413107/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (1989338623/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,1,3,7,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨9,0,2,4,8⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨9,1,3,5,7⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨9,1,3,5,8⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 1 3 5 7 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 0 2 3 5 7 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 2 3 5 8 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 0 3 1 4 7 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 0 3 1 4 8 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 0 8 2 3 5 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 1 2 3 5 7 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 1 2 3 5 8 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 1 4 0 2 7 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 1 4 0 7 8 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 1 8 2 3 5 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 5 0 3 7 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 3 5 1 2 4 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 3 5 1 4 8 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 3 5 2 4 8 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 4 5 0 1 3 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 4 9 1 3 7 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 5 7 0 2 3 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 5 9 0 1 3 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 5 9 0 3 7 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 7 8 0 1 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,1,3,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,1,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (0,3,7,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,7,8,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (1,3,4,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,3,7,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,4,5,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,5,7,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,3,4,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,5,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (3,7,8,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (5,7,8,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def terms59 : SignedPoly := [((1),[(1,3,7),(3,7,9)]), ((-1023/1000),[(1,3,7)]), ((-1023/1000),[(1,7,9)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms60 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms61 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms62 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms63 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation64 : Relation := .fan (0,1,3) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (0,1,3) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (0,2,8) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (1,3,7) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (2,3,7) 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (3,7,9) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨5,0,1,7,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 0 3 2 5 7 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,1,3,7)

def clause79 : Clause := [(relation79.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   clause59_holds S hs,
   clause60_holds S hs,
   clause61_holds S hs,
   clause62_holds S hs,
   clause63_holds S hs,
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 23, 18],⟨areaIndex (3,7,9),false,(10361/20000)⟩⟩, .regular ⟨.polynomial 1,[54, 47, 53, 50, 16],⟨areaIndex (0,3,5),true,(11693/100000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 49, 53, 0, 18],⟨areaIndex (0,5,9),true,(110349/1000000)⟩⟩, .regular ⟨.polynomial 3,[51, 44, 50, 45, 14],⟨areaIndex (0,3,7),true,(146433/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 31, 41, 33, 7],⟨areaIndex (1,2,3),true,(182779/1000000)⟩⟩, .regular ⟨.polynomial 4,[43, 32, 42, 34, 15],⟨areaIndex (2,5,9),true,(148077/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[56, 40, 54, 1, 22],⟨areaIndex (2,3,8),true,(99493/1000000)⟩⟩, .regular ⟨.polynomial 6,[60, 34, 54, 2, 21],⟨areaIndex (1,3,9),true,(214351/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 43, 4, 44, 24],⟨areaIndex (3,5,7),true,(91571/500000)⟩⟩, .regular ⟨.polynomial 8,[62, 30, 5, 43, 17],⟨areaIndex (0,3,8),true,(144863/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 2, 57, 44, 26],⟨areaIndex (3,8,9),true,(113561/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 4, 1, 40, 25],⟨areaIndex (3,5,8),true,(147693/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(147693/1000000)⟩, ⟨areaIndex (3,8,9),true,(113561/1000000)⟩, ⟨areaIndex (0,3,8),true,(144863/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(91571/500000)⟩, ⟨areaIndex (1,3,9),true,(214351/1000000)⟩, ⟨areaIndex (2,3,8),true,(99493/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(148077/1000000)⟩, ⟨areaIndex (1,2,3),true,(182779/1000000)⟩, ⟨areaIndex (0,3,7),true,(146433/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(110349/1000000)⟩, ⟨areaIndex (0,3,5),true,(11693/100000)⟩, ⟨areaIndex (3,7,9),false,(10361/20000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[8, 1, 59, 33, 11],⟨areaIndex (0,3,8),true,(31337/200000)⟩⟩, .regular ⟨.polynomial 12,[8, 1, 47, 42, 22],⟨areaIndex (2,3,8),true,(53059/500000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 36, 50, 41, 19],⟨areaIndex (1,3,9),true,(54197/250000)⟩⟩, .regular ⟨.polynomial 14,[51, 36, 49, 6, 23],⟨areaIndex (3,5,8),true,(43659/250000)⟩⟩,
   .regular ⟨.polynomial 15,[68, 45, 14, 54, 25],⟨areaIndex (0,2,5),true,(1217/12500)⟩⟩, .regular ⟨.polynomial 16,[69, 42, 63, 53, 23],⟨areaIndex (0,3,5),true,(121083/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[54, 36, 48, 9, 19],⟨areaIndex (1,5,7),true,(178371/1000000)⟩⟩, .regular ⟨.polynomial 18,[55, 36, 49, 3, 20],⟨areaIndex (1,5,8),true,(184959/500000)⟩⟩,
   .regular ⟨.polynomial 19,[49, 38, 14, 11, 21],⟨areaIndex (2,5,7),true,(65977/500000)⟩⟩, .regular ⟨.polynomial 20,[72, 48, 68, 58, 28],⟨areaIndex (0,2,9),true,(3511/25000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 41, 67, 48, 33],⟨areaIndex (2,4,9),true,(19601/200000)⟩⟩, .regular ⟨.polynomial 22,[70, 41, 20, 43, 24],⟨areaIndex (0,7,9),true,(7537/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(7537/62500)⟩, ⟨areaIndex (2,4,9),true,(19601/200000)⟩, ⟨areaIndex (0,2,9),true,(3511/25000)⟩,
   ⟨areaIndex (2,5,7),true,(65977/500000)⟩, ⟨areaIndex (1,5,8),true,(184959/500000)⟩, ⟨areaIndex (1,5,7),true,(178371/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(121083/1000000)⟩, ⟨areaIndex (0,2,5),true,(1217/12500)⟩, ⟨areaIndex (3,5,8),true,(43659/250000)⟩,
   ⟨areaIndex (1,3,9),true,(54197/250000)⟩, ⟨areaIndex (2,3,8),true,(53059/500000)⟩, ⟨areaIndex (0,3,8),true,(31337/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[61, 46, 54, 51, 31],⟨areaIndex (2,5,9),true,(156337/1000000)⟩⟩, .regular ⟨.polynomial 24,[10, 43, 55, 45, 26],⟨areaIndex (1,7,9),true,(74239/500000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 43, 56, 15, 27],⟨areaIndex (1,8,9),true,(63283/500000)⟩⟩, .regular ⟨.polynomial 26,[18, 78, 45, 80, 47, 79, 28],⟨areaIndex (0,1,7),true,(85317/500000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 6, 46, 78, 48, 11, 29],⟨areaIndex (0,2,7),true,(151341/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 7, 46, 79, 18, 12, 30],⟨areaIndex (0,2,8),true,(14917/50000)⟩⟩,
   .regular ⟨.polynomial 29,[62, 77, 4, 79, 61, 26, 46],⟨areaIndex (4,7,9),true,(1197/8000)⟩⟩, .regular ⟨.polynomial 30,[50, 84, 4, 80, 62, 18, 43],⟨areaIndex (1,4,8),true,(163617/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[61, 74, 11, 19, 60, 75, 45],⟨areaIndex (3,5,7),true,(105301/500000)⟩⟩, .regular ⟨.polynomial 32,[0, 70, 51, 28, 53, 71, 34],⟨areaIndex (1,2,7),true,(101807/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 71, 51, 29, 23, 72, 35],⟨areaIndex (1,2,8),true,(21531/200000)⟩⟩, .regular ⟨.polynomial 34,[6, 3, 77, 74, 5, 67, 50],⟨areaIndex (2,7,8),true,(537/5000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(537/5000)⟩, ⟨areaIndex (1,2,8),true,(21531/200000)⟩, ⟨areaIndex (1,2,7),true,(101807/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(105301/500000)⟩, ⟨areaIndex (1,4,8),true,(163617/1000000)⟩, ⟨areaIndex (4,7,9),true,(1197/8000)⟩,
   ⟨areaIndex (0,2,8),true,(14917/50000)⟩, ⟨areaIndex (0,2,7),true,(151341/1000000)⟩, ⟨areaIndex (0,1,7),true,(85317/500000)⟩,
   ⟨areaIndex (1,8,9),true,(63283/500000)⟩, ⟨areaIndex (1,7,9),true,(74239/500000)⟩, ⟨areaIndex (2,5,9),true,(156337/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[78, 67, 76, 68, 12, 4, 51],⟨areaIndex (7,8,9),true,(55661/500000)⟩⟩, .regular ⟨.polynomial 36,[59, 2, 12, 71, 64, 17, 42],⟨areaIndex (1,8,9),true,(6569/50000)⟩⟩,
   .regular ⟨.polynomial 37,[59, 21, 80, 67, 25, 17, 42],⟨areaIndex (0,3,7),true,(8557/50000)⟩⟩, .regular ⟨.polynomial 38,[78, 6, 71, 68, 5, 64, 48],⟨areaIndex (2,4,7),true,(5157/40000)⟩⟩,
   .regular ⟨.polynomial 39,[59, 76, 2, 65, 71, 24, 41],⟨areaIndex (1,4,8),true,(177287/1000000)⟩⟩, .regular ⟨.polynomial 40,[60, 70, 67, 66, 18, 25, 42],⟨areaIndex (2,4,8),true,(407/3125)⟩⟩,
   .regular ⟨.polynomial 41,[77, 88, 3, 75, 14, 67, 58],⟨areaIndex (4,5,7),true,(15111/125000)⟩⟩, .regular ⟨.polynomial 42,[78, 62, 64, 74, 77, 12, 45],⟨areaIndex (1,7,8),true,(134827/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[94, 62, 71, 88, 22, 11, 56],⟨areaIndex (2,5,7),true,(136163/1000000)⟩⟩, .regular ⟨.polynomial 44,[98, 63, 80, 42, 6, 75, 46],⟨areaIndex (0,1,7),true,(24503/125000)⟩⟩,
   .regular ⟨.polynomial 45,[67, 43, 88, 68, 33, 64, 46],⟨areaIndex (0,3,7),true,(38093/200000)⟩⟩, .regular ⟨.polynomial 46,[83, 89, 29, 3, 99, 68, 63],⟨areaIndex (5,7,8),true,(121369/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(121369/1000000)⟩, ⟨areaIndex (0,3,7),true,(38093/200000)⟩, ⟨areaIndex (0,1,7),true,(24503/125000)⟩,
   ⟨areaIndex (2,5,7),true,(136163/1000000)⟩, ⟨areaIndex (1,7,8),true,(134827/1000000)⟩, ⟨areaIndex (4,5,7),true,(15111/125000)⟩,
   ⟨areaIndex (2,4,8),true,(407/3125)⟩, ⟨areaIndex (1,4,8),true,(177287/1000000)⟩, ⟨areaIndex (2,4,7),true,(5157/40000)⟩,
   ⟨areaIndex (0,3,7),true,(8557/50000)⟩, ⟨areaIndex (1,8,9),true,(6569/50000)⟩, ⟨areaIndex (7,8,9),true,(55661/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[64, 35, 82],⟨areaIndex (0,1,8),false,(118419/200000)⟩⟩, .regular ⟨.polynomial 48,[3, 91, 5],⟨areaIndex (0,1,8),true,(423851/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 62, 26],⟨areaIndex (3,7,9),false,(229961/500000)⟩⟩, .regular ⟨.polynomial 50,[93, 27, 14],⟨areaIndex (0,8,9),true,(162457/500000)⟩⟩,
   .regular ⟨.polynomial 51,[86, 11, 76],⟨areaIndex (1,3,4),true,(363287/1000000)⟩⟩, .regular ⟨.polynomial 52,[87, 9, 74],⟨areaIndex (1,3,7),true,(320827/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[86, 35, 11],⟨areaIndex (1,4,5),true,(392259/1000000)⟩⟩, .regular ⟨.polynomial 54,[36, 11, 7],⟨areaIndex (1,5,8),true,(434567/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[42, 14, 80],⟨areaIndex (2,3,4),true,(164679/500000)⟩⟩, .regular ⟨.polynomial 56,[12, 21, 9],⟨areaIndex (2,5,8),true,(91233/250000)⟩⟩,
   .regular ⟨.polynomial 57,[79, 47, 21],⟨areaIndex (3,7,9),true,(317883/1000000)⟩⟩, .regular ⟨.polynomial 58,[11, 77, 22],⟨areaIndex (5,8,9),true,(325691/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(325691/1000000)⟩, ⟨areaIndex (3,7,9),true,(317883/1000000)⟩, ⟨areaIndex (2,5,8),true,(91233/250000)⟩,
   ⟨areaIndex (2,3,4),true,(164679/500000)⟩, ⟨areaIndex (1,5,8),true,(434567/1000000)⟩, ⟨areaIndex (1,4,5),true,(392259/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(320827/1000000)⟩, ⟨areaIndex (1,3,4),true,(363287/1000000)⟩, ⟨areaIndex (0,8,9),true,(162457/500000)⟩,
   ⟨areaIndex (3,7,9),false,(229961/500000)⟩, ⟨areaIndex (0,1,8),true,(423851/1000000)⟩, ⟨areaIndex (0,1,8),false,(118419/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 59 ⟨areaIndex (1,3,7), areaIndex (3,7,9), areaIndex (1,7,9), (1023/1000)⟩ [6, 9] ⟨areaIndex (1,7,9),true,(176589/1000000)⟩, .regular ⟨.polynomial 60,[56],⟨areaIndex (1,2,5),true,(182779/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[87],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 62,[6],⟨areaIndex (2,4,5),false,(335321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[80, 10, 17, 18, 115, 76],⟨areaIndex (0,7,9),false,(247837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[81, 11, 18, 19, 117, 74],⟨areaIndex (1,5,7),false,(5469/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[82, 12, 19, 20, 49, 4, 3],⟨areaIndex (2,5,7),false,(27763/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[83, 13, 20, 21, 113, 12, 92],⟨areaIndex (4,5,7),true,(160711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[84, 14, 21, 22, 65, 98, 69],⟨areaIndex (5,7,9),false,(23683/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[85, 103, 56, 19, 119, 64],⟨areaIndex (2,3,8),true,(113321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[86, 104, 57, 20, 117, 55],⟨areaIndex (3,8,9),true,(4681/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[22, 27, 113, 25, 120, 18, 95],⟨areaIndex (3,4,7),true,(143211/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(143211/1000000)⟩, ⟨areaIndex (3,8,9),true,(4681/40000)⟩, ⟨areaIndex (2,3,8),true,(113321/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(23683/125000)⟩, ⟨areaIndex (4,5,7),true,(160711/1000000)⟩, ⟨areaIndex (2,5,7),false,(27763/100000)⟩,
   ⟨areaIndex (1,5,7),false,(5469/15625)⟩, ⟨areaIndex (0,7,9),false,(247837/1000000)⟩, ⟨areaIndex (2,4,5),false,(335321/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(182779/1000000)⟩, ⟨areaIndex (1,7,9),true,(176589/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[23, 28, 114, 26, 54, 108, 56],⟨areaIndex (3,5,7),true,(50033/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[85, 14, 49, 26, 89, 58],⟨areaIndex (1,3,7),false,(224301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[86, 3, 22, 61, 128, 69, 111],⟨areaIndex (1,2,8),true,(131817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[84, 2, 56, 21, 112, 102, 50],⟨areaIndex (2,7,9),true,(3553/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[85, 60, 20, 110, 113, 103, 51],⟨areaIndex (2,8,9),true,(98999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,9, true⟩,[3, 98, 33, 111, 128, 89, 12],⟨areaIndex (0,8,9),false,(90487/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,2,5, false⟩,[4, 99, 34, 112, 16, 15, 11],⟨areaIndex (2,5,8),false,(275301/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,4, false⟩,[5, 100, 35, 113, 26, 7],⟨areaIndex (3,4,8),true,(52501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[6, 101, 36, 114, 116, 7],⟨areaIndex (3,5,8),true,(111967/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,5,9, true⟩,[7, 102, 37, 115, 111, 82, 12],⟨areaIndex (5,8,9),false,(429793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[88, 14, 63, 114, 7, 40, 24],⟨areaIndex (2,7,8),true,(20173/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[19, 15, 38, 43, 6, 102, 23],⟨areaIndex (7,8,9),true,(13917/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(13917/100000)⟩, ⟨areaIndex (2,7,8),true,(20173/125000)⟩, ⟨areaIndex (5,8,9),false,(429793/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(111967/500000)⟩, ⟨areaIndex (3,4,8),true,(52501/500000)⟩, ⟨areaIndex (2,5,8),false,(275301/500000)⟩,
   ⟨areaIndex (0,8,9),false,(90487/200000)⟩, ⟨areaIndex (2,8,9),true,(98999/1000000)⟩, ⟨areaIndex (2,7,9),true,(3553/31250)⟩,
   ⟨areaIndex (1,2,8),true,(131817/1000000)⟩, ⟨areaIndex (1,3,7),false,(224301/500000)⟩, ⟨areaIndex (3,5,7),true,(50033/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[86, 103, 13, 4, 30, 116, 23],⟨areaIndex (1,7,8),true,(76703/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[86, 103, 26, 12, 138, 137, 136],⟨areaIndex (0,1,7),true,(105497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[87, 104, 27, 13, 136, 69, 64],⟨areaIndex (0,2,7),true,(91991/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,9, false⟩,[88, 105, 28, 14, 134, 84],⟨areaIndex (0,7,9),true,(126019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[89, 106, 29, 15, 89],⟨areaIndex (3,5,7),false,(94907/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[90, 107, 30, 16, 90],⟨areaIndex (3,7,9),false,(223673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[91, 30, 19, 9, 85, 28, 127],⟨areaIndex (1,2,8),true,(143279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[1, 7, 20, 112, 44, 138],⟨areaIndex (0,3,8),true,(97051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,3,9, false⟩,[2, 8, 21, 113, 2],⟨areaIndex (3,8,9),false,(26897/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,2,8, true⟩,[11, 9, 111, 45, 14, 16],⟨areaIndex (2,7,8),false,(248021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,3,9, false⟩,[12, 10, 112, 46, 95, 1],⟨areaIndex (3,7,9),false,(221393/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,8,9, false⟩,[13, 11, 113, 47, 13],⟨areaIndex (7,8,9),false,(3366/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(3366/15625)⟩, ⟨areaIndex (3,7,9),false,(221393/500000)⟩, ⟨areaIndex (2,7,8),false,(248021/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(26897/125000)⟩, ⟨areaIndex (0,3,8),true,(97051/500000)⟩, ⟨areaIndex (1,2,8),true,(143279/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(223673/500000)⟩, ⟨areaIndex (3,5,7),false,(94907/250000)⟩, ⟨areaIndex (0,7,9),true,(126019/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(91991/500000)⟩, ⟨areaIndex (0,1,7),true,(105497/500000)⟩, ⟨areaIndex (1,7,8),true,(76703/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 63,[117, 48],⟨areaIndex (3,5,9),true,(721219/1000000)⟩⟩, .regular ⟨.polynomial 64,[11, 50, 43],⟨areaIndex (0,1,3),true,(361143/500000)⟩⟩,
   .regular ⟨.polynomial 64,[114, 12, 44],⟨areaIndex (0,3,7),false,(309959/1000000)⟩⟩, .regular ⟨.polynomial 65,[115, 7, 133],⟨areaIndex (0,1,8),false,(277339/500000)⟩⟩,
   .regular ⟨.polynomial 66,[13, 142, 17],⟨areaIndex (0,2,8),true,(219183/500000)⟩⟩, .regular ⟨.polynomial 67,[135, 16, 122],⟨areaIndex (1,3,7),true,(169703/500000)⟩⟩,
   .regular ⟨.polynomial 68,[32, 19, 123],⟨areaIndex (2,3,7),true,(73541/200000)⟩⟩, .regular ⟨.polynomial 69,[124, 32, 19],⟨areaIndex (3,7,9),true,(69839/200000)⟩⟩,
   .regular ⟨.polynomial 69,[9, 125, 20],⟨areaIndex (3,8,9),false,(26327/125000)⟩⟩, .regular ⟨.polynomial 3,[13, 17, 152, 147, 27],⟨areaIndex (0,3,7),true,(98359/500000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 133, 143, 135, 109],⟨areaIndex (1,2,3),true,(18749/100000)⟩⟩, .regular ⟨.polynomial 6,[9, 134, 154, 0, 121],⟨areaIndex (1,3,9),true,(220959/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(220959/1000000)⟩, ⟨areaIndex (1,2,3),true,(18749/100000)⟩, ⟨areaIndex (0,3,7),true,(98359/500000)⟩,
   ⟨areaIndex (3,8,9),false,(26327/125000)⟩, ⟨areaIndex (3,7,9),true,(69839/200000)⟩, ⟨areaIndex (2,3,7),true,(73541/200000)⟩,
   ⟨areaIndex (1,3,7),true,(169703/500000)⟩, ⟨areaIndex (0,2,8),true,(219183/500000)⟩, ⟨areaIndex (0,1,8),false,(277339/500000)⟩,
   ⟨areaIndex (0,3,7),false,(309959/1000000)⟩, ⟨areaIndex (0,1,3),true,(361143/500000)⟩, ⟨areaIndex (3,5,9),true,(721219/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 9,[16, 0, 155, 142, 124],⟨areaIndex (3,8,9),true,(127623/1000000)⟩⟩, .regular ⟨.polynomial 9,[125, 4, 156, 143, 17],⟨areaIndex (1,3,9),false,(580881/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 1, 157, 131, 15],⟨areaIndex (0,3,8),true,(101231/500000)⟩⟩, .regular ⟨.polynomial 15,[163, 140, 93, 49, 120],⟨areaIndex (0,2,5),true,(25291/250000)⟩⟩,
   .regular ⟨.polynomial 70,[164, 130, 156, 142, 46],⟨areaIndex (0,5,9),true,(117289/1000000)⟩⟩, .regular ⟨.polynomial 71,[1, 138, 159, 142, 49],⟨areaIndex (0,3,5),true,(12913/100000)⟩⟩,
   .regular ⟨.polynomial 72,[28, 135, 156, 12, 15],⟨areaIndex (1,7,8),true,(165141/1000000)⟩⟩, .regular ⟨.polynomial 73,[28, 136, 157, 12, 21],⟨areaIndex (0,3,7),true,(41373/200000)⟩⟩,
   .regular ⟨.polynomial 74,[0, 134, 160, 12, 27],⟨areaIndex (0,7,9),true,(136221/1000000)⟩⟩, .regular ⟨.polynomial 75,[159, 13, 0, 138, 21],⟨areaIndex (0,3,7),true,(209557/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[17, 152, 7, 27, 18],⟨areaIndex (2,3,8),true,(31449/250000)⟩⟩, .regular ⟨.polynomial 77,[18, 140, 161, 0, 25],⟨areaIndex (0,3,8),true,(105771/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(105771/500000)⟩, ⟨areaIndex (2,3,8),true,(31449/250000)⟩, ⟨areaIndex (0,3,7),true,(209557/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(136221/1000000)⟩, ⟨areaIndex (0,3,7),true,(41373/200000)⟩, ⟨areaIndex (1,7,8),true,(165141/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(12913/100000)⟩, ⟨areaIndex (0,5,9),true,(117289/1000000)⟩, ⟨areaIndex (0,2,5),true,(25291/250000)⟩,
   ⟨areaIndex (0,3,8),true,(101231/500000)⟩, ⟨areaIndex (1,3,9),false,(580881/1000000)⟩, ⟨areaIndex (3,8,9),true,(127623/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 23,[157, 23, 150, 147, 10],⟨areaIndex (2,5,9),true,(42813/250000)⟩⟩, .regular ⟨.polynomial 78,[139, 171, 45, 7, 0, 3, 133],⟨areaIndex (2,5,7),true,(38043/250000)⟩⟩,
   .regular ⟨.polynomial 37,[143, 10, 164, 151, 2, 0, 43],⟨areaIndex (0,3,7),true,(215747/1000000)⟩⟩, .regular ⟨.polynomial 44,[25, 141, 21, 10, 0, 153, 124],⟨areaIndex (0,1,7),true,(9217/40000)⟩⟩,
   .regular ⟨.polynomial 45,[145, 11, 166, 27, 4, 142, 42],⟨areaIndex (0,3,7),true,(227213/1000000)⟩⟩, .regular ⟨.polynomial 79,[141, 1, 0],⟨areaIndex (1,3,7),false,(192071/500000)⟩⟩,
   .regular ⟨.polynomial 52,[160, 11, 147],⟨areaIndex (1,3,7),true,(351141/1000000)⟩⟩, .regular ⟨.polynomial 52,[1, 161, 148],⟨areaIndex (1,7,8),false,(99071/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(99071/500000)⟩, ⟨areaIndex (1,3,7),true,(351141/1000000)⟩, ⟨areaIndex (1,3,7),false,(192071/500000)⟩,
   ⟨areaIndex (0,3,7),true,(227213/1000000)⟩, ⟨areaIndex (0,1,7),true,(9217/40000)⟩, ⟨areaIndex (0,3,7),true,(215747/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(38043/250000)⟩, ⟨areaIndex (2,5,9),true,(42813/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def zeroTest : BaryTest := ⟨(0,1,3), 7,7,8, false⟩

def zeroInputs : List Endpoint := [⟨areaIndex (0,1,3),false,(105222380969/125000000000)⟩, ⟨areaIndex (1,3,7),true,(351141/1000000)⟩, ⟨areaIndex (0,3,7),true,(227213/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(9217/40000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (1,7,8),false,(99071/500000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩]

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
  have hsub : zeroInputs.all (state10.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-157906518270201/52611190484500000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmmpmmStage0
