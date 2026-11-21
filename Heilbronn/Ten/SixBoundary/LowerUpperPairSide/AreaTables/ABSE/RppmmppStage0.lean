module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmmppStage0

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
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(251187589/500000000)⟩, ⟨areaIndex (2,4,9),false,(421024727/1000000000)⟩, ⟨areaIndex (2,3,9),false,(141742176213/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(470597771/500000000)⟩, ⟨areaIndex (2,3,4),false,(594787753/1000000000)⟩, ⟨areaIndex (1,4,9),false,(2434313903/3125000000)⟩,
   ⟨areaIndex (1,4,5),false,(708943/1000000)⟩, ⟨areaIndex (1,3,7),false,(1686079027/3125000000)⟩, ⟨areaIndex (1,3,5),false,(981801109/1000000000)⟩,
   ⟨areaIndex (0,8,9),false,(31239107203/62500000000)⟩, ⟨areaIndex (0,5,9),false,(475247/1000000)⟩, ⟨areaIndex (0,4,9),false,(187708957569/250000000000)⟩,
   ⟨areaIndex (0,3,9),false,(770979/1000000)⟩, ⟨areaIndex (0,3,4),false,(89664227141/250000000000)⟩, ⟨areaIndex (0,2,9),false,(106285998713/250000000000)⟩,
   ⟨areaIndex (0,2,3),false,(714305447/800000000)⟩, ⟨areaIndex (0,1,4),false,(326516275073/500000000000)⟩, ⟨areaIndex (0,1,3),false,(105222380969/125000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(300576549/1000000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(617021/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(179588281197/1000000000000)⟩, ⟨areaIndex (3,4,7),true,(3028750077/25000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(381927/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(830021/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(830021/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(1878133429/20000000000)⟩,
   ⟨areaIndex (1,2,5),true,(3146609611/20000000000)⟩, ⟨areaIndex (1,2,4),true,(3791/20000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(63532946697/500000000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(89721973501/125000000000)⟩, ⟨areaIndex (0,1,9),true,(3030413107/12500000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(1989338623/20000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (251187589/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (421024727/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (141742176213/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (594787753/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (2434313903/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (31239107203/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (475247/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (187708957569/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (89664227141/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (106285998713/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (300576549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (617021/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true true
      [((-1),[4, 13]), ((1),[3, 4]), ((1),[13]), ((1),[12]), ((-1),[]), ((-1),[3, 12])] (179588281197/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (3028750077/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (381927/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (830021/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (830021/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (1878133429/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (63532946697/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,3,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨9,0,3,4,8⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 0 3 1 2 4 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 3 1 2 4 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 1 3 0 2 5 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 4 0 7 8 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 5 0 1 3 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 5 7 0 1 2 3

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 7 8 0 3 4 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 7 8 0 3 5 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,1,3,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,1,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,2,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,3,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,3,8,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,4,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,4,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,7,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (1,3,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,3,4,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,3,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,5,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (3,7,8,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (4,5,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def terms49 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms50 : SignedPoly := [((-1),[(2,4,9),(4,7,9)]), ((1023/1000),[(2,4,9)]), ((-1023/1000),[(2,7,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms51 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation54 : Relation := .fan (0,1,8) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,2,8) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (0,3,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (0,3,9) 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (0,4,9) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (0,8,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (1,3,7) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (2,3,7) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (2,5,8) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (2,5,9) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨8,0,3,7,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 3 7 0 4 8 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 4 8 1 2 5 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 4 9 0 3 7 8

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (0,1,3,7)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,2,3,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,3,4,9)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,3,7,9)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,5,7,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (1,3,4,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def terms80 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation81 : Relation := .fan (0,2,3) 8

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (0,5,9) 7

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .fan (1,3,4) 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (2,3,4) 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨4,0,1,3,7⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   clause80_holds S hs,
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 43],⟨areaIndex (4,7,8),false,(75493/500000)⟩⟩, .regular ⟨.polynomial 1,[12, 42, 21],⟨areaIndex (0,4,8),false,(94709/250000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 30, 22],⟨areaIndex (2,8,9),false,(9401/40000)⟩⟩, .regular ⟨.polynomial 3,[58, 44, 56, 52, 15],⟨areaIndex (0,1,8),true,(140193/500000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 50, 18, 17, 16],⟨areaIndex (0,2,4),true,(448333/1000000)⟩⟩, .regular ⟨.polynomial 5,[55, 49, 53, 52, 16],⟨areaIndex (0,3,5),true,(16647/125000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 47, 55, 52, 18],⟨areaIndex (0,4,8),true,(4053/31250)⟩⟩, .regular ⟨.polynomial 6,[19, 5, 57, 48, 53],⟨areaIndex (0,3,8),false,(14791/40000)⟩⟩,
   .regular ⟨.polynomial 7,[57, 50, 56, 51, 17],⟨areaIndex (0,3,7),true,(146433/1000000)⟩⟩, .regular ⟨.polynomial 8,[2, 51, 55, 52, 18],⟨areaIndex (0,4,7),true,(7663/50000)⟩⟩,
   .regular ⟨.polynomial 9,[49, 40, 47, 41, 10],⟨areaIndex (1,2,3),true,(182779/1000000)⟩⟩, .regular ⟨.polynomial 10,[63, 45, 60, 0, 28],⟨areaIndex (2,3,8),true,(99493/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(99493/1000000)⟩, ⟨areaIndex (1,2,3),true,(182779/1000000)⟩, ⟨areaIndex (0,4,7),true,(7663/50000)⟩,
   ⟨areaIndex (0,3,7),true,(146433/1000000)⟩, ⟨areaIndex (0,3,8),false,(14791/40000)⟩, ⟨areaIndex (0,4,8),true,(4053/31250)⟩,
   ⟨areaIndex (0,3,5),true,(16647/125000)⟩, ⟨areaIndex (0,2,4),true,(448333/1000000)⟩, ⟨areaIndex (0,1,8),true,(140193/500000)⟩,
   ⟨areaIndex (2,8,9),false,(9401/40000)⟩, ⟨areaIndex (0,4,8),false,(94709/250000)⟩, ⟨areaIndex (4,7,8),false,(75493/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[67, 34, 3, 46, 19],⟨areaIndex (0,3,8),true,(144863/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 1, 0, 44, 28],⟨areaIndex (3,5,8),true,(2336/15625)⟩⟩,
   .regular ⟨.polynomial 13,[3, 0, 48, 45, 22],⟨areaIndex (2,3,8),true,(21291/200000)⟩⟩, .regular ⟨.polynomial 14,[10, 35, 61, 43, 16],⟨areaIndex (0,4,8),true,(252329/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 36, 62, 44, 14],⟨areaIndex (2,4,9),true,(280429/1000000)⟩⟩, .regular ⟨.polynomial 15,[49, 37, 45, 41, 18],⟨areaIndex (3,4,8),true,(101297/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 38, 46, 39, 19],⟨areaIndex (4,5,8),true,(150757/1000000)⟩⟩, .regular ⟨.polynomial 17,[73, 50, 13, 58, 27],⟨areaIndex (0,2,5),true,(99963/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[51, 39, 47, 43, 20],⟨areaIndex (3,5,7),true,(267877/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 43, 64, 46, 20],⟨areaIndex (0,3,7),true,(169023/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 44, 65, 56, 14],⟨areaIndex (1,7,8),true,(23477/250000)⟩⟩, .regular ⟨.polynomial 21,[74, 45, 66, 8, 15],⟨areaIndex (2,7,8),true,(96943/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(96943/1000000)⟩, ⟨areaIndex (1,7,8),true,(23477/250000)⟩, ⟨areaIndex (0,3,7),true,(169023/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(267877/1000000)⟩, ⟨areaIndex (0,2,5),true,(99963/1000000)⟩, ⟨areaIndex (4,5,8),true,(150757/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(101297/1000000)⟩, ⟨areaIndex (2,4,9),true,(280429/1000000)⟩, ⟨areaIndex (0,4,8),true,(252329/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(21291/200000)⟩, ⟨areaIndex (3,5,8),true,(2336/15625)⟩, ⟨areaIndex (0,3,8),true,(144863/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[75, 44, 65, 52, 22],⟨areaIndex (2,8,9),true,(68491/500000)⟩⟩, .regular ⟨.polynomial 23,[9, 47, 68, 7, 24],⟨areaIndex (0,3,8),true,(27227/125000)⟩⟩,
   .regular ⟨.polynomial 24,[79, 9, 72, 63, 31],⟨areaIndex (0,2,9),true,(170129/1000000)⟩⟩, .regular ⟨.polynomial 25,[75, 47, 68, 51, 38],⟨areaIndex (3,8,9),true,(38173/250000)⟩⟩,
   .regular ⟨.polynomial 26,[68, 2, 56, 83, 66, 78, 43],⟨areaIndex (1,4,8),true,(131889/1000000)⟩⟩, .regular ⟨.polynomial 27,[69, 77, 12, 84, 66, 79, 44],⟨areaIndex (1,4,9),true,(37853/100000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 65, 57, 85, 75, 19, 38],⟨areaIndex (0,2,7),true,(55729/500000)⟩⟩, .regular ⟨.polynomial 29,[74, 1, 72, 64, 73, 2, 47],⟨areaIndex (7,8,9),true,(112423/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[87, 59, 67, 12, 10, 71, 35],⟨areaIndex (0,1,7),true,(6323/50000)⟩⟩, .regular ⟨.polynomial 31,[89, 12, 22, 78, 88, 60, 48],⟨areaIndex (1,5,7),true,(30291/250000)⟩⟩,
   .regular ⟨.polynomial 32,[46, 33, 84, 2, 58, 77, 80],⟨areaIndex (3,7,8),false,(30771/250000)⟩⟩, .regular ⟨.polynomial 32,[85, 3, 59, 78, 81, 57, 47],⟨areaIndex (4,7,8),true,(24781/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(24781/200000)⟩, ⟨areaIndex (3,7,8),false,(30771/250000)⟩, ⟨areaIndex (1,5,7),true,(30291/250000)⟩,
   ⟨areaIndex (0,1,7),true,(6323/50000)⟩, ⟨areaIndex (7,8,9),true,(112423/1000000)⟩, ⟨areaIndex (0,2,7),true,(55729/500000)⟩,
   ⟨areaIndex (1,4,9),true,(37853/100000)⟩, ⟨areaIndex (1,4,8),true,(131889/1000000)⟩, ⟨areaIndex (3,8,9),true,(38173/250000)⟩,
   ⟨areaIndex (0,2,9),true,(170129/1000000)⟩, ⟨areaIndex (0,3,8),true,(27227/125000)⟩, ⟨areaIndex (2,8,9),true,(68491/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[30, 4, 59, 79, 80, 58, 48],⟨areaIndex (5,7,8),true,(63751/500000)⟩⟩, .regular ⟨.polynomial 34,[54, 11, 71],⟨areaIndex (0,1,8),false,(132741/250000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 81, 15],⟨areaIndex (0,1,8),true,(39171/125000)⟩⟩, .regular ⟨.polynomial 36,[8, 82, 15],⟨areaIndex (0,2,8),true,(301401/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 83, 5],⟨areaIndex (0,3,7),true,(46933/250000)⟩⟩, .regular ⟨.polynomial 38,[15, 53, 13],⟨areaIndex (0,8,9),false,(400471/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[26, 85, 41],⟨areaIndex (0,4,7),true,(194343/1000000)⟩⟩, .regular ⟨.polynomial 40,[0, 54, 85],⟨areaIndex (4,7,9),false,(463493/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[87, 86, 12],⟨areaIndex (0,8,9),true,(298423/1000000)⟩⟩, .regular ⟨.polynomial 42,[79, 22, 67],⟨areaIndex (1,3,7),true,(69977/250000)⟩⟩,
   .regular ⟨.polynomial 43,[31, 74, 28],⟨areaIndex (2,3,4),true,(18797/62500)⟩⟩, .regular ⟨.polynomial 44,[32, 23, 69],⟨areaIndex (2,3,7),true,(148199/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(148199/500000)⟩, ⟨areaIndex (2,3,4),true,(18797/62500)⟩, ⟨areaIndex (1,3,7),true,(69977/250000)⟩,
   ⟨areaIndex (0,8,9),true,(298423/1000000)⟩, ⟨areaIndex (4,7,9),false,(463493/1000000)⟩, ⟨areaIndex (0,4,7),true,(194343/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(400471/1000000)⟩, ⟨areaIndex (0,3,7),true,(46933/250000)⟩, ⟨areaIndex (0,2,8),true,(301401/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(39171/125000)⟩, ⟨areaIndex (0,1,8),false,(132741/250000)⟩, ⟨areaIndex (5,7,8),true,(63751/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[76, 23, 68],⟨areaIndex (2,4,9),true,(161491/500000)⟩⟩, .regular ⟨.polynomial 46,[76, 25, 12],⟨areaIndex (2,5,8),true,(63489/200000)⟩⟩,
   .regular ⟨.polynomial 47,[72, 22, 18],⟨areaIndex (3,7,9),true,(71623/200000)⟩⟩, .regular ⟨.polynomial 48,[32, 71, 69],⟨areaIndex (4,5,9),true,(336757/1000000)⟩⟩,
   .support 49 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [96, 52] ⟨areaIndex (0,2,5),true,(35497/250000)⟩, .support 50 ⟨areaIndex (2,4,9), areaIndex (4,7,9), areaIndex (2,7,9), (1023/1000)⟩ [4, 9] ⟨areaIndex (2,7,9),true,(176647/1000000)⟩,
   .regular ⟨.polynomial 51,[43],⟨areaIndex (1,2,5),true,(182779/1000000)⟩⟩, .regular ⟨.polynomial 52,[81],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 53,[9],⟨areaIndex (2,4,5),false,(43703/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[74, 91, 31, 18, 109, 46],⟨areaIndex (2,3,8),true,(25319/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[75, 92, 32, 19, 52, 94],⟨areaIndex (3,5,8),true,(114743/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[21, 36, 102, 26, 53, 95, 0],⟨areaIndex (3,5,7),true,(34771/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(34771/125000)⟩, ⟨areaIndex (3,5,8),true,(114743/500000)⟩, ⟨areaIndex (2,3,8),true,(25319/200000)⟩,
   ⟨areaIndex (2,4,5),false,(43703/62500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(182779/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(176647/1000000)⟩, ⟨areaIndex (0,2,5),true,(35497/250000)⟩, ⟨areaIndex (4,5,9),true,(336757/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(71623/200000)⟩, ⟨areaIndex (2,5,8),true,(63489/200000)⟩, ⟨areaIndex (2,4,9),true,(161491/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[75, 2, 34, 20, 107, 89, 86],⟨areaIndex (4,5,8),true,(81741/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[73, 10, 103, 20, 113, 34],⟨areaIndex (0,2,7),true,(16001/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[74, 34, 17, 36, 74],⟨areaIndex (3,8,9),false,(12737/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[74, 83, 18, 47, 74],⟨areaIndex (0,4,8),false,(359413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[75, 84, 19, 48, 120, 104, 101],⟨areaIndex (1,2,8),true,(5287/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, false⟩,[76, 85, 20, 49, 38, 16],⟨areaIndex (2,8,9),true,(149443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,3,9, true⟩,[77, 86, 21, 50, 114, 90],⟨areaIndex (3,8,9),true,(78669/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[77, 86, 109, 112, 123, 12, 104],⟨areaIndex (1,2,7),true,(55917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[26, 36, 110, 111, 42, 116],⟨areaIndex (0,3,7),true,(211747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[27, 37, 111, 112, 53, 115],⟨areaIndex (0,4,7),true,(109881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,9, true⟩,[28, 38, 112, 113, 84, 67],⟨areaIndex (2,7,9),false,(35283/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, false⟩,[29, 39, 113, 114, 83, 8],⟨areaIndex (3,7,9),false,(472053/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(472053/1000000)⟩, ⟨areaIndex (2,7,9),false,(35283/125000)⟩, ⟨areaIndex (0,4,7),true,(109881/500000)⟩,
   ⟨areaIndex (0,3,7),true,(211747/1000000)⟩, ⟨areaIndex (1,2,7),true,(55917/500000)⟩, ⟨areaIndex (3,8,9),true,(78669/500000)⟩,
   ⟨areaIndex (2,8,9),true,(149443/1000000)⟩, ⟨areaIndex (1,2,8),true,(5287/40000)⟩, ⟨areaIndex (0,4,8),false,(359413/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(12737/50000)⟩, ⟨areaIndex (0,2,7),true,(16001/125000)⟩, ⟨areaIndex (4,5,8),true,(81741/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[30, 40, 114, 115, 119, 11, 20],⟨areaIndex (4,5,7),true,(82987/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[79, 0, 39, 106, 8, 101, 23],⟨areaIndex (2,7,8),true,(65807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[78, 56, 102, 16, 6, 28, 107],⟨areaIndex (1,7,8),true,(15679/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 15, 102, 27, 131, 130, 129],⟨areaIndex (0,1,7),true,(156607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[77, 96, 10, 104, 49, 87],⟨areaIndex (0,8,9),false,(381553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,5, false⟩,[78, 97, 11, 105, 20, 77],⟨areaIndex (2,5,8),false,(100261/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[79, 98, 12, 106, 31, 102],⟨areaIndex (3,4,8),true,(53051/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[1, 42, 5, 106, 32, 105, 0],⟨areaIndex (3,4,7),true,(14827/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[8, 48, 13, 102, 130, 10, 126],⟨areaIndex (0,4,8),true,(134827/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,2,9, true⟩,[9, 49, 14, 103, 83, 10],⟨areaIndex (2,8,9),false,(56807/250000)⟩⟩,
   .regular ⟨.polynomial 0,[125, 46],⟨areaIndex (0,4,9),true,(144751/200000)⟩⟩, .regular ⟨.polynomial 54,[7, 126, 8],⟨areaIndex (0,1,8),true,(375039/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(375039/1000000)⟩, ⟨areaIndex (0,4,9),true,(144751/200000)⟩, ⟨areaIndex (2,8,9),false,(56807/250000)⟩,
   ⟨areaIndex (0,4,8),true,(134827/500000)⟩, ⟨areaIndex (3,4,7),true,(14827/100000)⟩, ⟨areaIndex (3,4,8),true,(53051/500000)⟩,
   ⟨areaIndex (2,5,8),false,(100261/200000)⟩, ⟨areaIndex (0,8,9),false,(381553/1000000)⟩, ⟨areaIndex (0,1,7),true,(156607/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(15679/125000)⟩, ⟨areaIndex (2,7,8),true,(65807/500000)⟩, ⟨areaIndex (4,5,7),true,(82987/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[22, 127, 10],⟨areaIndex (0,2,8),true,(176311/500000)⟩⟩, .regular ⟨.polynomial 56,[97, 16, 127],⟨areaIndex (3,7,9),false,(58279/125000)⟩⟩,
   .regular ⟨.polynomial 57,[98, 41, 19],⟨areaIndex (0,3,8),false,(157609/500000)⟩⟩, .regular ⟨.polynomial 58,[98, 17, 129],⟨areaIndex (4,7,9),false,(219037/500000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 131, 130],⟨areaIndex (7,8,9),false,(195553/1000000)⟩⟩, .regular ⟨.polynomial 60,[123, 14, 111],⟨areaIndex (1,3,7),true,(38929/125000)⟩⟩,
   .regular ⟨.polynomial 61,[32, 16, 112],⟨areaIndex (2,3,7),true,(351209/1000000)⟩⟩, .regular ⟨.polynomial 62,[118, 17, 54],⟨areaIndex (2,5,8),true,(88029/250000)⟩⟩,
   .regular ⟨.polynomial 63,[119, 38, 111],⟨areaIndex (2,5,9),true,(362647/1000000)⟩⟩, .regular ⟨.polynomial 7,[67, 135, 141, 136, 16],⟨areaIndex (0,3,7),true,(111123/500000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 136, 11, 137, 17],⟨areaIndex (0,4,7),true,(121067/500000)⟩⟩, .regular ⟨.polynomial 9,[40, 125, 132, 126, 95],⟨areaIndex (1,2,3),true,(18749/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(18749/100000)⟩, ⟨areaIndex (0,4,7),true,(121067/500000)⟩, ⟨areaIndex (0,3,7),true,(111123/500000)⟩,
   ⟨areaIndex (2,5,9),true,(362647/1000000)⟩, ⟨areaIndex (2,5,8),true,(88029/250000)⟩, ⟨areaIndex (2,3,7),true,(351209/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(38929/125000)⟩, ⟨areaIndex (7,8,9),false,(195553/1000000)⟩, ⟨areaIndex (4,7,9),false,(219037/500000)⟩,
   ⟨areaIndex (0,3,8),false,(157609/500000)⟩, ⟨areaIndex (3,7,9),false,(58279/125000)⟩, ⟨areaIndex (0,2,8),true,(176311/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 10,[148, 130, 70, 0, 113],⟨areaIndex (2,3,8),true,(63907/500000)⟩⟩, .regular ⟨.polynomial 64,[42, 120, 133, 4, 41],⟨areaIndex (1,5,9),true,(45621/100000)⟩⟩,
   .regular ⟨.polynomial 65,[4, 44, 140, 7, 12],⟨areaIndex (0,2,7),true,(154261/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 121, 142, 19, 98],⟨areaIndex (0,3,7),true,(240469/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[143, 119, 142, 63, 11],⟨areaIndex (0,5,7),true,(20973/200000)⟩⟩, .regular ⟨.polynomial 20,[17, 123, 144, 135, 14],⟨areaIndex (1,7,8),true,(138087/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 124, 145, 5, 15],⟨areaIndex (2,7,8),true,(8859/62500)⟩⟩, .regular ⟨.polynomial 67,[146, 36, 58, 125, 16],⟨areaIndex (7,8,9),true,(2101/15625)⟩⟩,
   .regular ⟨.polynomial 68,[7, 124, 132, 37, 22],⟨areaIndex (3,4,8),true,(116707/1000000)⟩⟩, .regular ⟨.polynomial 69,[133, 123, 13, 125, 23],⟨areaIndex (4,5,8),true,(182177/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[1, 2, 128, 126, 105],⟨areaIndex (3,8,9),true,(161219/1000000)⟩⟩, .regular ⟨.polynomial 30,[162, 134, 17, 54, 7, 52, 51],⟨areaIndex (0,1,7),true,(42093/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(42093/250000)⟩, ⟨areaIndex (3,8,9),true,(161219/1000000)⟩, ⟨areaIndex (4,5,8),true,(182177/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(116707/1000000)⟩, ⟨areaIndex (7,8,9),true,(2101/15625)⟩, ⟨areaIndex (2,7,8),true,(8859/62500)⟩,
   ⟨areaIndex (1,7,8),true,(138087/1000000)⟩, ⟨areaIndex (0,5,7),true,(20973/200000)⟩, ⟨areaIndex (0,3,7),true,(240469/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(154261/1000000)⟩, ⟨areaIndex (1,5,9),true,(45621/100000)⟩, ⟨areaIndex (2,3,8),true,(63907/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 71,[128, 8, 63, 28, 25, 130, 22],⟨areaIndex (0,4,8),true,(143619/500000)⟩⟩, .regular ⟨.polynomial 71,[129, 9, 64, 29, 26, 131, 45],⟨areaIndex (3,7,9),true,(372607/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[55, 130, 12, 138, 147, 4, 110],⟨areaIndex (1,4,8),true,(76007/500000)⟩⟩, .regular ⟨.polynomial 73,[11, 131, 133, 28, 154, 135, 23],⟨areaIndex (0,3,8),true,(242823/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[162, 8, 136, 155, 29, 134, 124],⟨areaIndex (4,7,8),true,(131127/1000000)⟩⟩, .regular ⟨.polynomial 74,[130, 5, 13],⟨areaIndex (1,3,7),false,(432939/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[131, 2, 148],⟨areaIndex (0,1,8),false,(505957/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 158, 13],⟨areaIndex (0,1,8),true,(399459/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[17, 16, 25],⟨areaIndex (0,2,3),true,(745939/1000000)⟩⟩, .regular ⟨.polynomial 36,[18, 160, 14],⟨areaIndex (0,2,8),true,(77801/200000)⟩⟩,
   .regular ⟨.polynomial 76,[130, 35, 142],⟨areaIndex (0,3,4),true,(33091/250000)⟩⟩, .regular ⟨.polynomial 77,[19, 161, 9],⟨areaIndex (0,3,9),true,(176519/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(176519/250000)⟩, ⟨areaIndex (0,3,4),true,(33091/250000)⟩, ⟨areaIndex (0,2,8),true,(77801/200000)⟩,
   ⟨areaIndex (0,2,3),true,(745939/1000000)⟩, ⟨areaIndex (0,1,8),true,(399459/1000000)⟩, ⟨areaIndex (0,1,8),false,(505957/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(432939/1000000)⟩, ⟨areaIndex (4,7,8),true,(131127/1000000)⟩, ⟨areaIndex (0,3,8),true,(242823/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(76007/500000)⟩, ⟨areaIndex (3,7,9),true,(372607/1000000)⟩, ⟨areaIndex (0,4,8),true,(143619/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[8, 132, 13],⟨areaIndex (0,8,9),false,(366937/1000000)⟩⟩, .regular ⟨.polynomial 78,[20, 163, 140],⟨areaIndex (0,5,9),true,(58173/200000)⟩⟩,
   .regular ⟨.polynomial 41,[165, 164, 18],⟨areaIndex (0,8,9),true,(20029/62500)⟩⟩, .regular ⟨.polynomial 79,[157, 12, 18],⟨areaIndex (1,3,4),true,(361721/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[146, 17, 20],⟨areaIndex (3,7,9),true,(388683/1000000)⟩⟩, .support 80 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [0, 11] ⟨areaIndex (1,3,9),true,(22419/100000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[143, 160, 14, 10, 9, 30],⟨areaIndex (2,3,8),true,(27299/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[144, 161, 15, 11, 8, 3],⟨areaIndex (3,4,8),true,(118967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[13, 26, 171, 20, 9, 4, 0],⟨areaIndex (3,4,7),true,(167243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[141, 4, 171, 29, 141],⟨areaIndex (0,3,7),false,(18081/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[142, 23, 7, 18, 147, 4],⟨areaIndex (1,3,8),false,(39039/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[143, 24, 8, 19, 143],⟨areaIndex (3,8,9),false,(51923/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(51923/250000)⟩, ⟨areaIndex (1,3,8),false,(39039/250000)⟩, ⟨areaIndex (0,3,7),false,(18081/62500)⟩,
   ⟨areaIndex (3,4,7),true,(167243/1000000)⟩, ⟨areaIndex (3,4,8),true,(118967/1000000)⟩, ⟨areaIndex (2,3,8),true,(27299/200000)⟩,
   ⟨areaIndex (1,3,9),true,(22419/100000)⟩, ⟨areaIndex (3,7,9),true,(388683/1000000)⟩, ⟨areaIndex (1,3,4),true,(361721/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(20029/62500)⟩, ⟨areaIndex (0,5,9),true,(58173/200000)⟩, ⟨areaIndex (0,8,9),false,(366937/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[143, 152, 9, 23, 143],⟨areaIndex (0,4,8),false,(84343/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,5, true⟩,[144, 153, 10, 24, 180, 11],⟨areaIndex (0,5,8),true,(30193/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,3,9, true⟩,[145, 154, 11, 25, 14, 158],⟨areaIndex (3,8,9),true,(32821/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[14, 31, 177, 178, 23, 15],⟨areaIndex (0,3,7),true,(240497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[15, 32, 178, 179, 27, 53],⟨areaIndex (0,4,7),true,(51247/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,5, true⟩,[16, 33, 179, 180, 3, 15],⟨areaIndex (0,5,7),true,(111981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,3, true⟩,[17, 34, 180, 181, 155, 7, 12],⟨areaIndex (1,3,7),false,(397839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, false⟩,[18, 35, 181, 182, 151, 7],⟨areaIndex (3,7,9),false,(43281/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,8, false⟩,[19, 36, 182, 183, 7, 160],⟨areaIndex (4,7,8),false,(35697/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,4, false⟩,[2, 163, 39, 175, 17, 12],⟨areaIndex (3,4,8),true,(30913/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[2, 38, 7, 164, 6, 22],⟨areaIndex (0,3,8),true,(48581/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[3, 39, 8, 165, 24, 6, 60],⟨areaIndex (0,4,8),true,(153203/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(153203/500000)⟩, ⟨areaIndex (0,3,8),true,(48581/200000)⟩, ⟨areaIndex (3,4,8),true,(30913/250000)⟩,
   ⟨areaIndex (4,7,8),false,(35697/250000)⟩, ⟨areaIndex (3,7,9),false,(43281/100000)⟩, ⟨areaIndex (1,3,7),false,(397839/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(111981/1000000)⟩, ⟨areaIndex (0,4,7),true,(51247/200000)⟩, ⟨areaIndex (0,3,7),true,(240497/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(32821/200000)⟩, ⟨areaIndex (0,5,8),true,(30193/200000)⟩, ⟨areaIndex (0,4,8),false,(84343/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 0,[187, 31],⟨areaIndex (0,4,9),true,(730977/1000000)⟩⟩, .regular ⟨.polynomial 81,[27, 2, 18],⟨areaIndex (0,2,3),true,(153681/200000)⟩⟩,
   .regular ⟨.polynomial 57,[3, 23, 11],⟨areaIndex (0,3,9),true,(363737/500000)⟩⟩, .regular ⟨.polynomial 1,[158, 3, 167],⟨areaIndex (0,8,9),false,(35143/100000)⟩⟩,
   .regular ⟨.polynomial 82,[10, 190, 167],⟨areaIndex (0,5,9),true,(297981/1000000)⟩⟩, .regular ⟨.polynomial 83,[183, 38, 7],⟨areaIndex (1,3,4),true,(184333/500000)⟩⟩,
   .regular ⟨.polynomial 84,[23, 178, 8],⟨areaIndex (2,3,4),true,(353147/1000000)⟩⟩, .regular ⟨.polynomial 5,[32, 2, 4, 198, 162],⟨areaIndex (0,3,5),true,(142637/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 194, 7, 195, 4],⟨areaIndex (0,4,7),true,(10981/40000)⟩⟩, .regular ⟨.polynomial 85,[7, 179, 1, 2, 97],⟨areaIndex (0,3,4),true,(5373/40000)⟩⟩,
   .regular ⟨.polynomial 86,[0, 187, 1, 4, 170],⟨areaIndex (3,4,7),true,(174111/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 177, 198, 0, 14],⟨areaIndex (0,3,7),true,(292203/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(292203/1000000)⟩, ⟨areaIndex (3,4,7),true,(174111/1000000)⟩, ⟨areaIndex (0,3,4),true,(5373/40000)⟩,
   ⟨areaIndex (0,4,7),true,(10981/40000)⟩, ⟨areaIndex (0,3,5),true,(142637/1000000)⟩, ⟨areaIndex (2,3,4),true,(353147/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(184333/500000)⟩, ⟨areaIndex (0,5,9),true,(297981/1000000)⟩, ⟨areaIndex (0,8,9),false,(35143/100000)⟩,
   ⟨areaIndex (0,3,9),true,(363737/500000)⟩, ⟨areaIndex (0,2,3),true,(153681/200000)⟩, ⟨areaIndex (0,4,9),true,(730977/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 26)
    (index := areaIndex (0,3,7)) (low := (292203/1000000))
    (high := (18081/62500)) hb13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmmppStage0
