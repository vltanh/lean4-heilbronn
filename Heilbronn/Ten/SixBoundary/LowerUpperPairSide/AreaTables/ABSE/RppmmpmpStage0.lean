module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmmpmpStage0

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
   Bracket.fact (5,7,9) true, Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(117312503439/250000000000)⟩, ⟨areaIndex (3,5,9),false,(98813811/125000000)⟩, ⟨areaIndex (3,4,9),false,(496052791467/1000000000000)⟩,
   ⟨areaIndex (2,5,9),false,(251187589/500000000)⟩, ⟨areaIndex (2,5,8),false,(12495176719/20000000000)⟩, ⟨areaIndex (2,3,9),false,(141742176213/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(470597771/500000000)⟩, ⟨areaIndex (2,3,4),false,(594787753/1000000000)⟩, ⟨areaIndex (1,4,5),false,(708943/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(1686079027/3125000000)⟩, ⟨areaIndex (1,3,5),false,(981801109/1000000000)⟩, ⟨areaIndex (1,3,4),false,(2030405903/3125000000)⟩,
   ⟨areaIndex (0,8,9),false,(31239107203/62500000000)⟩, ⟨areaIndex (0,5,9),false,(475247/1000000)⟩, ⟨areaIndex (0,4,9),false,(187708957569/250000000000)⟩,
   ⟨areaIndex (0,3,9),false,(770979/1000000)⟩, ⟨areaIndex (0,3,5),false,(475247/1000000)⟩, ⟨areaIndex (0,2,9),false,(106285998713/250000000000)⟩,
   ⟨areaIndex (0,2,8),false,(293952643357/500000000000)⟩, ⟨areaIndex (0,2,4),false,(771426071/976562500)⟩, ⟨areaIndex (0,2,3),false,(714305447/800000000)⟩,
   ⟨areaIndex (0,1,5),false,(52604615183/250000000000)⟩, ⟨areaIndex (0,1,4),false,(326516275073/500000000000)⟩, ⟨areaIndex (0,1,3),false,(105222380969/125000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(300576549/1000000000)⟩,
   ⟨areaIndex (4,5,8),true,(4421568879/40000000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(617021/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(381927/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(830021/1000000)⟩, ⟨areaIndex (1,5,8),true,(7654995303/25000000000)⟩, ⟨areaIndex (1,4,9),true,(290530169/1000000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(1094594097/3125000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(830021/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(3146609611/20000000000)⟩, ⟨areaIndex (1,2,4),true,(3791/20000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(63532946697/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(89721973501/125000000000)⟩, ⟨areaIndex (0,1,9),true,(3030413107/12500000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(1989338623/20000000000)⟩]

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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (2030405903/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (475247/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (293952643357/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (771426071/976562500) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (52604615183/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (300576549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,8) true true
      [((1),[4, 11]), ((1),[5, 10]), ((-1),[4, 5]), ((-1),[10])] (4421568879/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (381927/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (830021/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (7654995303/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,3,4,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,0,1,2,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 1 2 3 5 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 3 1 4 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 7 4 5 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 2 0 3 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 3 0 2 5 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 3 2 5 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 4 0 7 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 7 2 3 5 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 8 2 3 5 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 3 4 5 8 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 5 0 3 7 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 3 5 1 2 4 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 3 5 1 4 7 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 3 5 1 4 8 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 4 8 2 3 5 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 9 1 3 7 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 5 7 0 1 2 3

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 5 9 2 3 7 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 7 8 0 3 5 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 8 9 2 3 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,1,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,2,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,3,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,7,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,3,4,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,3,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,5,7,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,5,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,3,4,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,5,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,5,7,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (3,4,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (3,7,8,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def terms50 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms51 : SignedPoly := [((1),[(2,5,9),(0,5,9)]), ((1023/1000),[(2,5,9)]), ((1023/1000),[(0,2,9)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms52 : SignedPoly := [((-1),[(1,2,4),(1,4,8)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 8) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms53 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation55 : Relation := .fan (0,8,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (1,3,7) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (1,4,5) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,3,4) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,5,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 1 4 2 3 5 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 5 9 1 3 7 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 8 9 1 2 3 5

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,1,3,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (2,3,7,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def terms69 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation70 : Relation := .fan (2,3,5) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (2,3,7) 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (2,4,5) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (3,7,9) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 0 1 2 3 5 9

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 2 5 0 1 3 7

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 2 5 1 3 7 9

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 2 9 0 1 3 5

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 4 7 1 2 3 5

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 4 8 1 3 5 9

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (0,2,3,7)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (0,3,5,7)

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .affine (2,4,5,7)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .fan (0,1,3) 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .fan (0,2,3) 7

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (1,5,9) 7

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 8 9 0 3 4 5

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .affine (2,3,5,7)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (2,3,5,9)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (3,5,7,9)

def clause94 : Clause := [(relation94.index facts true).getD []]

def terms95 : SignedPoly := [((1),[(0,5,9),(0,8,9)]), ((1023/1000),[(0,5,9)]), ((-1023/1000),[(0,5,8)])]

def clause95 : Clause := [(terms95.index facts).getD []]

theorem clause95_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause95).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms95 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms95,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation96 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .six 0 3 1 2 4 7

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 0 8 1 3 5 7

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .six 7 9 2 3 4 5

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .affine (0,1,3,7)

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .affine (0,4,7,9)

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .fan (0,2,8) 7

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨0,5,7,8,9⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨3,0,1,7,9⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .six 0 8 1 2 4 7

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .six 4 8 1 2 3 5

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .affine (0,5,7,8)

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .affine (0,5,7,9)

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .affine (0,5,8,9)

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .affine (2,3,5,8)

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .fan (0,2,3) 8

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .fan (1,3,5) 8

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .affine (1,3,5,7)

def clause119 : Clause := [(relation119.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   clause69_holds S hs,
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   clause95_holds S hs,
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 44, 31],⟨areaIndex (1,4,8),false,(46373/100000)⟩⟩, .regular ⟨.polynomial 1,[60, 55, 58, 57, 15],⟨areaIndex (0,3,5),true,(16647/125000)⟩⟩,
   .regular ⟨.polynomial 2,[60, 54, 59, 55, 14],⟨areaIndex (0,3,7),true,(146433/1000000)⟩⟩, .regular ⟨.polynomial 3,[52, 40, 50, 42, 6],⟨areaIndex (1,2,3),true,(182779/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 48, 62, 0, 27],⟨areaIndex (2,3,8),true,(99493/1000000)⟩⟩, .regular ⟨.polynomial 5,[68, 42, 62, 1, 25],⟨areaIndex (1,3,9),true,(214351/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 51, 3, 52, 29],⟨areaIndex (3,5,7),true,(188527/1000000)⟩⟩, .regular ⟨.polynomial 7,[70, 35, 4, 51, 16],⟨areaIndex (0,3,8),true,(144863/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 2, 65, 52, 31],⟨areaIndex (3,8,9),true,(113561/1000000)⟩⟩, .regular ⟨.polynomial 9,[7, 4, 1, 48, 29],⟨areaIndex (3,5,8),true,(2336/15625)⟩⟩,
   .regular ⟨.polynomial 10,[8, 40, 67, 42, 11],⟨areaIndex (0,3,4),true,(16081/125000)⟩⟩, .regular ⟨.polynomial 11,[7, 1, 55, 50, 21],⟨areaIndex (2,3,8),true,(21291/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(21291/200000)⟩, ⟨areaIndex (0,3,4),true,(16081/125000)⟩, ⟨areaIndex (3,5,8),true,(2336/15625)⟩,
   ⟨areaIndex (3,8,9),true,(113561/1000000)⟩, ⟨areaIndex (0,3,8),true,(144863/1000000)⟩, ⟨areaIndex (3,5,7),true,(188527/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(214351/1000000)⟩, ⟨areaIndex (2,3,8),true,(99493/1000000)⟩, ⟨areaIndex (1,2,3),true,(182779/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(146433/1000000)⟩, ⟨areaIndex (0,3,5),true,(16647/125000)⟩, ⟨areaIndex (1,4,8),false,(46373/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[58, 40, 56, 5, 21],⟨areaIndex (3,5,8),true,(43891/250000)⟩⟩, .regular ⟨.polynomial 13,[75, 52, 11, 62, 23],⟨areaIndex (0,2,5),true,(99963/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[63, 7, 60, 49, 20],⟨areaIndex (1,5,7),true,(113529/1000000)⟩⟩, .regular ⟨.polynomial 15,[54, 39, 50, 44, 18],⟨areaIndex (3,5,7),true,(267877/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[77, 49, 67, 63, 33],⟨areaIndex (1,8,9),true,(114063/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 81, 52, 80, 55, 79, 23],⟨areaIndex (0,1,7),true,(31113/250000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 81, 1, 7, 59, 10, 33],⟨areaIndex (1,4,8),true,(19667/125000)⟩⟩, .regular ⟨.polynomial 19,[46, 71, 44, 74, 45, 72, 19],⟨areaIndex (0,4,7),true,(99909/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 67, 11, 84, 71, 16, 35],⟨areaIndex (1,2,8),true,(24567/250000)⟩⟩, .regular ⟨.polynomial 21,[7, 66, 56, 84, 76, 17, 31],⟨areaIndex (0,2,7),true,(55729/500000)⟩⟩,
   .regular ⟨.polynomial 22,[57, 16, 46, 18, 56, 67, 32],⟨areaIndex (2,7,9),true,(116901/1000000)⟩⟩, .regular ⟨.polynomial 23,[76, 64, 74, 65, 75, 4, 45],⟨areaIndex (7,8,9),true,(51757/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(51757/500000)⟩, ⟨areaIndex (2,7,9),true,(116901/1000000)⟩, ⟨areaIndex (0,2,7),true,(55729/500000)⟩,
   ⟨areaIndex (1,2,8),true,(24567/250000)⟩, ⟨areaIndex (0,4,7),true,(99909/1000000)⟩, ⟨areaIndex (1,4,8),true,(19667/125000)⟩,
   ⟨areaIndex (0,1,7),true,(31113/250000)⟩, ⟨areaIndex (1,8,9),true,(114063/1000000)⟩, ⟨areaIndex (3,5,7),true,(267877/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(113529/1000000)⟩, ⟨areaIndex (0,2,5),true,(99963/1000000)⟩, ⟨areaIndex (3,5,8),true,(43891/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[53, 72, 58, 69, 61, 9, 30],⟨areaIndex (1,7,9),true,(15489/100000)⟩⟩, .regular ⟨.polynomial 25,[54, 4, 59, 69, 62, 65, 31],⟨areaIndex (1,8,9),true,(24449/200000)⟩⟩,
   .regular ⟨.polynomial 26,[53, 63, 51, 65, 52, 14, 33],⟨areaIndex (5,8,9),true,(200861/1000000)⟩⟩, .regular ⟨.polynomial 27,[55, 13, 80, 66, 19, 62, 31],⟨areaIndex (0,3,7),true,(79999/500000)⟩⟩,
   .regular ⟨.polynomial 28,[78, 12, 70, 67, 76, 60, 38],⟨areaIndex (2,4,7),true,(139149/1000000)⟩⟩, .regular ⟨.polynomial 29,[71, 58, 4, 61, 70, 13, 39],⟨areaIndex (4,7,9),true,(152387/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[55, 76, 4, 62, 71, 17, 31],⟨areaIndex (1,4,8),true,(176553/1000000)⟩⟩, .regular ⟨.polynomial 31,[70, 56, 65, 62, 68, 58, 32],⟨areaIndex (2,4,8),true,(5739/40000)⟩⟩,
   .regular ⟨.polynomial 32,[77, 57, 60, 73, 76, 2, 34],⟨areaIndex (1,7,8),true,(27069/200000)⟩⟩, .regular ⟨.polynomial 33,[97, 17, 29, 88, 96, 68, 53],⟨areaIndex (1,5,7),true,(30291/250000)⟩⟩,
   .regular ⟨.polynomial 34,[72, 7, 62, 68, 22, 58, 35],⟨areaIndex (2,7,8),true,(58119/500000)⟩⟩, .regular ⟨.polynomial 35,[33, 11, 64, 88, 89, 63, 50],⟨areaIndex (5,7,8),true,(125963/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(125963/1000000)⟩, ⟨areaIndex (2,7,8),true,(58119/500000)⟩, ⟨areaIndex (1,5,7),true,(30291/250000)⟩,
   ⟨areaIndex (1,7,8),true,(27069/200000)⟩, ⟨areaIndex (2,4,8),true,(5739/40000)⟩, ⟨areaIndex (1,4,8),true,(176553/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(152387/1000000)⟩, ⟨areaIndex (2,4,7),true,(139149/1000000)⟩, ⟨areaIndex (0,3,7),true,(79999/500000)⟩,
   ⟨areaIndex (5,8,9),true,(200861/1000000)⟩, ⟨areaIndex (1,8,9),true,(24449/200000)⟩, ⟨areaIndex (1,7,9),true,(15489/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[68, 69, 72, 27, 75, 61, 43],⟨areaIndex (5,8,9),true,(108621/500000)⟩⟩, .regular ⟨.polynomial 37,[19, 90, 4],⟨areaIndex (0,1,8),true,(352797/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 91, 3],⟨areaIndex (0,2,8),true,(40087/125000)⟩⟩, .regular ⟨.polynomial 39,[11, 54, 91],⟨areaIndex (3,7,9),false,(517981/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[93, 92, 16],⟨areaIndex (0,8,9),true,(144757/500000)⟩⟩, .regular ⟨.polynomial 41,[85, 10, 72],⟨areaIndex (1,3,4),true,(362553/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[86, 9, 70],⟨areaIndex (1,3,7),true,(64269/200000)⟩⟩, .regular ⟨.polynomial 43,[9, 10, 7],⟨areaIndex (1,5,8),true,(47809/125000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 19, 68],⟨areaIndex (1,5,9),true,(184527/500000)⟩⟩, .regular ⟨.polynomial 45,[33, 13, 76],⟨areaIndex (2,3,4),true,(34293/100000)⟩⟩,
   .regular ⟨.polynomial 46,[81, 11, 10],⟨areaIndex (2,5,8),true,(335201/1000000)⟩⟩, .regular ⟨.polynomial 47,[82, 24, 71],⟨areaIndex (2,5,9),true,(302901/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(302901/1000000)⟩, ⟨areaIndex (2,5,8),true,(335201/1000000)⟩, ⟨areaIndex (2,3,4),true,(34293/100000)⟩,
   ⟨areaIndex (1,5,9),true,(184527/500000)⟩, ⟨areaIndex (1,5,8),true,(47809/125000)⟩, ⟨areaIndex (1,3,7),true,(64269/200000)⟩,
   ⟨areaIndex (1,3,4),true,(362553/1000000)⟩, ⟨areaIndex (0,8,9),true,(144757/500000)⟩, ⟨areaIndex (3,7,9),false,(517981/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(40087/125000)⟩, ⟨areaIndex (0,1,8),true,(352797/1000000)⟩, ⟨areaIndex (5,8,9),true,(108621/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[79, 39, 73],⟨areaIndex (3,4,9),true,(299561/1000000)⟩⟩, .regular ⟨.polynomial 49,[77, 40, 25],⟨areaIndex (3,7,9),true,(12403/40000)⟩⟩,
   .support 50 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [104, 53] ⟨areaIndex (0,2,5),true,(35497/250000)⟩, .support 51 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [3, 64] ⟨areaIndex (0,2,9),true,(20273/125000)⟩,
   .support 52 ⟨areaIndex (1,2,4), areaIndex (1,4,8), areaIndex (1,2,8), (1023/1000)⟩ [102, 51] ⟨areaIndex (1,2,8),true,(51813/500000)⟩, .regular ⟨.polynomial 53,[49],⟨areaIndex (1,2,5),true,(182779/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[86],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[78, 99, 47, 17, 115, 51],⟨areaIndex (2,3,8),true,(55377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[79, 100, 48, 18, 4, 103, 93],⟨areaIndex (2,8,9),true,(100643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[79, 99, 37, 39, 18, 4, 25],⟨areaIndex (2,7,8),true,(142133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[78, 2, 50, 19, 114, 94, 90],⟨areaIndex (4,5,8),true,(34969/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[78, 30, 39, 37, 18, 2, 84],⟨areaIndex (7,8,9),true,(64291/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(64291/500000)⟩, ⟨areaIndex (4,5,8),true,(34969/250000)⟩, ⟨areaIndex (2,7,8),true,(142133/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(100643/1000000)⟩, ⟨areaIndex (2,3,8),true,(55377/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(182779/1000000)⟩, ⟨areaIndex (1,2,8),true,(51813/500000)⟩, ⟨areaIndex (0,2,9),true,(20273/125000)⟩,
   ⟨areaIndex (0,2,5),true,(35497/250000)⟩, ⟨areaIndex (3,7,9),true,(12403/40000)⟩, ⟨areaIndex (3,4,9),true,(299561/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[78, 2, 113, 38, 116, 96, 1],⟨areaIndex (4,5,7),true,(147591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[76, 11, 113, 33, 84, 55],⟨areaIndex (1,3,7),false,(104213/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[77, 53, 21, 54, 126, 58, 109],⟨areaIndex (1,2,8),true,(25533/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[76, 87, 115, 118, 127, 9, 110],⟨areaIndex (1,2,7),true,(55917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[74, 48, 30, 21, 60, 103],⟨areaIndex (2,3,7),true,(321537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[75, 49, 31, 22, 112, 102, 17],⟨areaIndex (2,7,9),true,(1617/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[76, 53, 22, 110, 62, 105],⟨areaIndex (2,3,8),true,(111307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[77, 54, 23, 111, 114, 104, 19],⟨areaIndex (2,8,9),true,(56441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[6, 96, 35, 112, 114, 52],⟨areaIndex (3,5,8),true,(195953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[77, 8, 35, 111, 6, 37, 22],⟨areaIndex (2,7,8),true,(157591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[77, 101, 38, 3, 6, 27, 112],⟨areaIndex (1,7,8),true,(75513/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 55, 106, 6, 135, 134, 133],⟨areaIndex (0,1,7),true,(78267/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(78267/500000)⟩, ⟨areaIndex (1,7,8),true,(75513/500000)⟩, ⟨areaIndex (2,7,8),true,(157591/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(195953/1000000)⟩, ⟨areaIndex (2,8,9),true,(56441/500000)⟩, ⟨areaIndex (2,3,8),true,(111307/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(1617/10000)⟩, ⟨areaIndex (2,3,7),true,(321537/1000000)⟩, ⟨areaIndex (1,2,7),true,(55917/500000)⟩,
   ⟨areaIndex (1,2,8),true,(25533/200000)⟩, ⟨areaIndex (1,3,7),false,(104213/200000)⟩, ⟨areaIndex (4,5,7),true,(147591/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[17, 56, 107, 7, 18, 118],⟨areaIndex (1,5,7),true,(139089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[18, 57, 108, 8, 18],⟨areaIndex (2,3,7),false,(546123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[19, 5, 27, 7, 19],⟨areaIndex (2,5,8),false,(29987/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 103, 5, 8, 111, 107, 14],⟨areaIndex (4,5,8),true,(9583/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,5,9, true⟩,[2, 104, 6, 9, 28, 77, 100],⟨areaIndex (5,8,9),false,(212121/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[80, 101, 11, 112, 80],⟨areaIndex (2,5,7),false,(61919/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[81, 102, 12, 113, 32, 110, 29],⟨areaIndex (3,4,7),true,(35501/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,2, false⟩,[81, 104, 70, 110, 75, 129, 126],⟨areaIndex (1,2,8),true,(65967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[82, 105, 71, 111, 126, 123, 35],⟨areaIndex (1,5,8),true,(88747/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[83, 106, 72, 112, 16, 52, 15],⟨areaIndex (2,7,8),true,(17757/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[42, 22, 73, 110, 54, 139],⟨areaIndex (0,3,8),true,(499/3125)⟩⟩, .regular ⟨.polynomial 55,[136, 135, 23],⟨areaIndex (0,8,9),true,(157291/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(157291/500000)⟩, ⟨areaIndex (0,3,8),true,(499/3125)⟩, ⟨areaIndex (2,7,8),true,(17757/100000)⟩,
   ⟨areaIndex (1,5,8),true,(88747/200000)⟩, ⟨areaIndex (1,2,8),true,(65967/500000)⟩, ⟨areaIndex (3,4,7),true,(35501/200000)⟩,
   ⟨areaIndex (2,5,7),false,(61919/250000)⟩, ⟨areaIndex (5,8,9),false,(212121/500000)⟩, ⟨areaIndex (4,5,8),true,(9583/62500)⟩,
   ⟨areaIndex (2,5,8),false,(29987/50000)⟩, ⟨areaIndex (2,3,7),false,(546123/1000000)⟩, ⟨areaIndex (1,5,7),true,(139089/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[128, 13, 112],⟨areaIndex (1,3,7),true,(168513/500000)⟩⟩, .regular ⟨.polynomial 57,[127, 12, 24],⟨areaIndex (1,4,5),true,(2373/6250)⟩⟩,
   .regular ⟨.polynomial 58,[19, 54, 117],⟨areaIndex (2,3,4),true,(173891/500000)⟩⟩, .regular ⟨.polynomial 59,[122, 21, 111],⟨areaIndex (2,5,9),true,(3477/10000)⟩⟩,
   .regular ⟨.polynomial 3,[34, 125, 135, 127, 91],⟨areaIndex (1,2,3),true,(18749/100000)⟩⟩, .regular ⟨.polynomial 5,[152, 126, 146, 0, 109],⟨areaIndex (1,3,9),true,(218013/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 0, 147, 134, 113],⟨areaIndex (3,8,9),true,(29507/250000)⟩⟩, .regular ⟨.polynomial 60,[63, 0, 148, 119, 51],⟨areaIndex (0,3,8),true,(8053/50000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 23, 136, 131, 102],⟨areaIndex (2,3,8),true,(116043/1000000)⟩⟩, .regular ⟨.polynomial 61,[6, 121, 0, 14, 19],⟨areaIndex (3,4,8),true,(96941/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[133, 122, 1, 78, 20],⟨areaIndex (3,5,8),true,(39653/200000)⟩⟩, .regular ⟨.polynomial 63,[41, 124, 141, 7, 40],⟨areaIndex (1,5,9),true,(110633/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(110633/250000)⟩, ⟨areaIndex (3,5,8),true,(39653/200000)⟩, ⟨areaIndex (3,4,8),true,(96941/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(116043/1000000)⟩, ⟨areaIndex (0,3,8),true,(8053/50000)⟩, ⟨areaIndex (3,8,9),true,(29507/250000)⟩,
   ⟨areaIndex (1,3,9),true,(218013/1000000)⟩, ⟨areaIndex (1,2,3),true,(18749/100000)⟩, ⟨areaIndex (2,5,9),true,(3477/10000)⟩,
   ⟨areaIndex (2,3,4),true,(173891/500000)⟩, ⟨areaIndex (1,4,5),true,(2373/6250)⟩, ⟨areaIndex (1,3,7),true,(168513/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 19,[20, 148, 121, 151, 122, 149, 19],⟨areaIndex (0,4,7),true,(119889/1000000)⟩⟩, .regular ⟨.polynomial 64,[126, 147, 9, 55, 134, 11, 42],⟨areaIndex (1,4,9),true,(19179/62500)⟩⟩,
   .regular ⟨.polynomial 24,[127, 34, 10, 13, 135, 25, 43],⟨areaIndex (1,7,9),true,(10977/50000)⟩⟩, .regular ⟨.polynomial 25,[128, 19, 11, 143, 136, 18, 44],⟨areaIndex (1,8,9),true,(170903/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[128, 49, 153, 139, 8, 135, 25],⟨areaIndex (0,3,7),true,(175701/1000000)⟩⟩, .regular ⟨.polynomial 28,[151, 85, 143, 140, 37, 133, 111],⟨areaIndex (2,4,7),true,(140933/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[127, 148, 2, 134, 4, 7, 103],⟨areaIndex (1,4,8),true,(194717/1000000)⟩⟩, .regular ⟨.polynomial 31,[142, 128, 15, 9, 140, 27, 104],⟨areaIndex (2,4,8),true,(6333/40000)⟩⟩,
   .regular ⟨.polynomial 65,[19, 67, 132, 8, 148, 128, 105],⟨areaIndex (1,7,8),true,(155621/1000000)⟩⟩, .regular ⟨.polynomial 66,[16, 68, 151, 37, 51, 14, 50],⟨areaIndex (1,8,9),true,(171993/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[138, 38, 142, 15, 145, 131, 113],⟨areaIndex (5,8,9),true,(223219/1000000)⟩⟩, .regular ⟨.polynomial 67,[130, 15, 151],⟨areaIndex (0,1,8),false,(14693/25000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(14693/25000)⟩, ⟨areaIndex (5,8,9),true,(223219/1000000)⟩, ⟨areaIndex (1,8,9),true,(171993/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(155621/1000000)⟩, ⟨areaIndex (2,4,8),true,(6333/40000)⟩, ⟨areaIndex (1,4,8),true,(194717/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(140933/1000000)⟩, ⟨areaIndex (0,3,7),true,(175701/1000000)⟩, ⟨areaIndex (1,8,9),true,(170903/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(10977/50000)⟩, ⟨areaIndex (1,4,9),true,(19179/62500)⟩, ⟨areaIndex (0,4,7),true,(119889/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[36, 161, 3],⟨areaIndex (0,1,8),true,(81031/200000)⟩⟩, .regular ⟨.polynomial 39,[8, 124, 161],⟨areaIndex (3,7,9),false,(251139/500000)⟩⟩,
   .regular ⟨.polynomial 41,[154, 7, 16],⟨areaIndex (1,3,4),true,(192329/500000)⟩⟩, .regular ⟨.polynomial 42,[155, 6, 139],⟨areaIndex (1,3,7),true,(341621/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[39, 13, 136],⟨areaIndex (1,5,9),true,(451629/1000000)⟩⟩, .regular ⟨.polynomial 45,[20, 9, 19],⟨areaIndex (2,3,4),true,(371309/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[21, 32, 142],⟨areaIndex (2,3,7),true,(386613/1000000)⟩⟩, .regular ⟨.polynomial 48,[21, 24, 140],⟨areaIndex (3,4,9),true,(307969/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[144, 25, 56],⟨areaIndex (3,7,9),true,(33961/100000)⟩⟩, .regular ⟨.polynomial 53,[28],⟨areaIndex (1,2,5),true,(18749/100000)⟩⟩,
   .regular ⟨.polynomial 69,[4],⟨areaIndex (2,4,5),false,(628691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[142, 7, 18, 47, 140, 135],⟨areaIndex (0,5,7),false,(2271/10000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(2271/10000)⟩, ⟨areaIndex (2,4,5),false,(628691/1000000)⟩, ⟨areaIndex (1,2,5),true,(18749/100000)⟩,
   ⟨areaIndex (3,7,9),true,(33961/100000)⟩, ⟨areaIndex (3,4,9),true,(307969/1000000)⟩, ⟨areaIndex (2,3,7),true,(386613/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(371309/1000000)⟩, ⟨areaIndex (1,5,9),true,(451629/1000000)⟩, ⟨areaIndex (1,3,7),true,(341621/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(192329/500000)⟩, ⟨areaIndex (3,7,9),false,(251139/500000)⟩, ⟨areaIndex (0,1,8),true,(81031/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[143, 164, 28, 11, 177, 30],⟨areaIndex (3,8,9),true,(59193/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[143, 163, 24, 49, 37, 15, 146],⟨areaIndex (7,8,9),true,(69529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[14, 17, 175, 50, 178, 36, 46],⟨areaIndex (4,5,7),true,(154431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[138, 6, 175, 22, 146, 33],⟨areaIndex (1,3,7),false,(3117/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[134, 108, 51, 12, 171, 161, 36],⟨areaIndex (2,7,9),true,(181623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[135, 30, 44, 169, 36, 164],⟨areaIndex (2,3,8),true,(29121/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[136, 31, 45, 170, 173, 163, 38],⟨areaIndex (2,8,9),true,(58563/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,2,5, false⟩,[3, 155, 22, 171, 9, 72, 49],⟨areaIndex (2,5,8),false,(289977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,4, false⟩,[4, 156, 23, 172, 17, 49],⟨areaIndex (3,4,8),true,(10483/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[5, 157, 24, 173, 175, 113],⟨areaIndex (3,5,8),true,(204733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[6, 158, 25, 174, 44, 162, 7],⟨areaIndex (4,5,8),true,(78957/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,5,9, true⟩,[7, 159, 26, 175, 18, 132, 155],⟨areaIndex (5,8,9),false,(3153/8000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(3153/8000)⟩, ⟨areaIndex (4,5,8),true,(78957/500000)⟩, ⟨areaIndex (3,5,8),true,(204733/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(10483/100000)⟩, ⟨areaIndex (2,5,8),false,(289977/500000)⟩, ⟨areaIndex (2,8,9),true,(58563/500000)⟩,
   ⟨areaIndex (2,3,8),true,(29121/250000)⟩, ⟨areaIndex (2,7,9),true,(181623/1000000)⟩, ⟨areaIndex (1,3,7),false,(3117/6250)⟩,
   ⟨areaIndex (4,5,7),true,(154431/1000000)⟩, ⟨areaIndex (7,8,9),true,(69529/500000)⟩, ⟨areaIndex (3,8,9),true,(59193/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[77, 116, 167, 17, 14, 178],⟨areaIndex (1,5,7),true,(439/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[78, 117, 168, 18, 78],⟨areaIndex (3,5,7),false,(427387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[137, 158, 9, 169, 20, 166, 18],⟨areaIndex (3,4,7),true,(36863/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[137, 160, 14, 6, 181, 49, 22],⟨areaIndex (1,5,8),true,(239657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[138, 161, 15, 7, 24, 178, 37],⟨areaIndex (1,7,8),true,(10397/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[139, 162, 16, 8, 176, 173, 49],⟨areaIndex (2,5,8),true,(223147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[140, 163, 17, 9, 23, 36, 13],⟨areaIndex (2,7,8),true,(24449/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[141, 164, 18, 10, 123, 16, 163],⟨areaIndex (5,7,8),true,(70223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[30, 18, 19, 168, 39, 197],⟨areaIndex (0,3,8),true,(16991/100000)⟩⟩, .regular ⟨.polynomial 55,[194, 193, 19],⟨areaIndex (0,8,9),true,(162529/500000)⟩⟩,
   .regular ⟨.polynomial 0,[186, 39, 13],⟨areaIndex (1,3,4),true,(392547/1000000)⟩⟩, .regular ⟨.polynomial 56,[187, 6, 171],⟨areaIndex (1,3,7),true,(11011/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(11011/31250)⟩, ⟨areaIndex (1,3,4),true,(392547/1000000)⟩, ⟨areaIndex (0,8,9),true,(162529/500000)⟩,
   ⟨areaIndex (0,3,8),true,(16991/100000)⟩, ⟨areaIndex (5,7,8),true,(70223/500000)⟩, ⟨areaIndex (2,7,8),true,(24449/125000)⟩,
   ⟨areaIndex (2,5,8),true,(223147/500000)⟩, ⟨areaIndex (1,7,8),true,(10397/62500)⟩, ⟨areaIndex (1,5,8),true,(239657/500000)⟩,
   ⟨areaIndex (3,4,7),true,(36863/200000)⟩, ⟨areaIndex (3,5,7),false,(427387/1000000)⟩, ⟨areaIndex (1,5,7),true,(439/3125)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 57,[186, 11, 21],⟨areaIndex (1,4,5),true,(387911/1000000)⟩⟩, .regular ⟨.polynomial 70,[90, 19, 7],⟨areaIndex (3,5,8),false,(172111/500000)⟩⟩,
   .regular ⟨.polynomial 71,[20, 7, 174],⟨areaIndex (2,3,7),true,(101269/250000)⟩⟩, .regular ⟨.polynomial 72,[45, 182, 24],⟨areaIndex (2,4,5),true,(97091/250000)⟩⟩,
   .regular ⟨.polynomial 59,[183, 23, 172],⟨areaIndex (2,5,9),true,(367623/1000000)⟩⟩, .regular ⟨.polynomial 73,[177, 28, 27],⟨areaIndex (3,7,9),true,(87611/250000)⟩⟩,
   .regular ⟨.polynomial 3,[32, 187, 197, 189, 153],⟨areaIndex (1,2,3),true,(94181/500000)⟩⟩, .regular ⟨.polynomial 5,[214, 188, 208, 0, 171],⟨areaIndex (1,3,9),true,(218691/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 0, 209, 196, 175],⟨areaIndex (3,8,9),true,(24163/200000)⟩⟩, .regular ⟨.polynomial 60,[52, 0, 210, 181, 43],⟨areaIndex (0,3,8),true,(4269/25000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 24, 198, 193, 164],⟨areaIndex (2,3,8),true,(117901/1000000)⟩⟩, .regular ⟨.polynomial 74,[12, 183, 199, 20, 31],⟨areaIndex (3,4,8),true,(107571/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(107571/1000000)⟩, ⟨areaIndex (2,3,8),true,(117901/1000000)⟩, ⟨areaIndex (0,3,8),true,(4269/25000)⟩,
   ⟨areaIndex (3,8,9),true,(24163/200000)⟩, ⟨areaIndex (1,3,9),true,(218691/1000000)⟩, ⟨areaIndex (1,2,3),true,(94181/500000)⟩,
   ⟨areaIndex (3,7,9),true,(87611/250000)⟩, ⟨areaIndex (2,5,9),true,(367623/1000000)⟩, ⟨areaIndex (2,4,5),true,(97091/250000)⟩,
   ⟨areaIndex (2,3,7),true,(101269/250000)⟩, ⟨areaIndex (3,5,8),false,(172111/500000)⟩, ⟨areaIndex (1,4,5),true,(387911/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 75,[105, 188, 212, 195, 37],⟨areaIndex (0,3,5),true,(28757/200000)⟩⟩, .regular ⟨.polynomial 63,[39, 186, 203, 8, 102],⟨areaIndex (1,5,9),true,(463969/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[10, 187, 9, 190, 103],⟨areaIndex (4,5,9),true,(301893/1000000)⟩⟩, .regular ⟨.polynomial 15,[162, 25, 198, 183, 188],⟨areaIndex (2,5,7),false,(27859/125000)⟩⟩,
   .regular ⟨.polynomial 77,[59, 35, 212, 13, 50],⟨areaIndex (0,2,7),true,(27707/200000)⟩⟩, .regular ⟨.polynomial 78,[205, 21, 25, 189, 15],⟨areaIndex (1,7,8),true,(167443/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[191, 226, 13, 225, 167, 183, 107],⟨areaIndex (0,1,9),true,(283189/1000000)⟩⟩, .regular ⟨.polynomial 19,[32, 215, 188, 218, 4, 216, 31],⟨areaIndex (0,4,7),true,(130443/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[227, 199, 20, 113, 63, 46, 109],⟨areaIndex (0,1,7),true,(162639/1000000)⟩⟩, .regular ⟨.polynomial 27,[193, 114, 218, 204, 11, 200, 37],⟨areaIndex (0,3,7),true,(183251/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[22, 17, 16, 48, 14, 201, 111],⟨areaIndex (1,7,9),true,(237679/1000000)⟩⟩, .regular ⟨.polynomial 82,[230, 18, 10, 214, 188, 172, 177],⟨areaIndex (0,2,9),true,(212723/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(212723/1000000)⟩, ⟨areaIndex (1,7,9),true,(237679/1000000)⟩, ⟨areaIndex (0,3,7),true,(183251/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(162639/1000000)⟩, ⟨areaIndex (0,4,7),true,(130443/1000000)⟩, ⟨areaIndex (0,1,9),true,(283189/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(167443/1000000)⟩, ⟨areaIndex (0,2,7),true,(27707/200000)⟩, ⟨areaIndex (2,5,7),false,(27859/125000)⟩,
   ⟨areaIndex (4,5,9),true,(301893/1000000)⟩, ⟨areaIndex (1,5,9),true,(463969/1000000)⟩, ⟨areaIndex (0,3,5),true,(28757/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 83,[17, 45, 207, 210, 50, 33, 178],⟨areaIndex (2,4,7),true,(17931/125000)⟩⟩, .regular ⟨.polynomial 84,[215, 194, 11, 13, 17, 38, 170],⟨areaIndex (1,4,8),true,(20447/100000)⟩⟩,
   .regular ⟨.polynomial 31,[209, 195, 21, 14, 207, 39, 171],⟨areaIndex (2,4,8),true,(166251/1000000)⟩⟩, .regular ⟨.polynomial 66,[20, 64, 217, 44, 53, 18, 116],⟨areaIndex (1,8,9),true,(44629/250000)⟩⟩,
   .regular ⟨.polynomial 36,[204, 45, 24, 19, 211, 197, 179],⟨areaIndex (5,8,9),true,(226979/1000000)⟩⟩, .regular ⟨.polynomial 67,[196, 19, 217],⟨areaIndex (0,1,8),false,(28901/50000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 227, 12],⟨areaIndex (0,1,8),true,(211541/500000)⟩⟩, .regular ⟨.polynomial 85,[14, 9, 28],⟨areaIndex (0,2,3),true,(363431/500000)⟩⟩,
   .regular ⟨.polynomial 86,[10, 56, 42],⟨areaIndex (0,3,5),false,(117809/250000)⟩⟩, .regular ⟨.polynomial 39,[11, 192, 229],⟨areaIndex (3,7,9),false,(61841/125000)⟩⟩,
   .regular ⟨.polynomial 41,[222, 8, 22],⟨areaIndex (1,3,4),true,(405041/1000000)⟩⟩, .regular ⟨.polynomial 42,[223, 17, 207],⟨areaIndex (1,3,7),true,(353443/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(353443/1000000)⟩, ⟨areaIndex (1,3,4),true,(405041/1000000)⟩, ⟨areaIndex (3,7,9),false,(61841/125000)⟩,
   ⟨areaIndex (0,3,5),false,(117809/250000)⟩, ⟨areaIndex (0,2,3),true,(363431/500000)⟩, ⟨areaIndex (0,1,8),true,(211541/500000)⟩,
   ⟨areaIndex (0,1,8),false,(28901/50000)⟩, ⟨areaIndex (5,8,9),true,(226979/1000000)⟩, ⟨areaIndex (1,8,9),true,(44629/250000)⟩,
   ⟨areaIndex (2,4,8),true,(166251/1000000)⟩, ⟨areaIndex (1,4,8),true,(20447/100000)⟩, ⟨areaIndex (2,4,7),true,(17931/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 44,[47, 13, 204],⟨areaIndex (1,5,9),true,(471159/1000000)⟩⟩, .regular ⟨.polynomial 45,[26, 10, 25],⟨areaIndex (2,3,4),true,(391723/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[27, 43, 210],⟨areaIndex (2,3,7),true,(406493/1000000)⟩⟩, .regular ⟨.polynomial 87,[14, 218, 60],⟨areaIndex (2,4,5),true,(390879/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[28, 31, 209],⟨areaIndex (3,4,9),true,(160693/500000)⟩⟩, .regular ⟨.polynomial 49,[213, 32, 63],⟨areaIndex (3,7,9),true,(352873/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[35],⟨areaIndex (1,2,5),true,(94181/500000)⟩⟩, .regular ⟨.polynomial 69,[5],⟨areaIndex (2,4,5),false,(608277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[211, 8, 22, 23, 209, 11],⟨areaIndex (0,5,7),false,(216597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,9, true⟩,[212, 233, 35, 14, 26, 204],⟨areaIndex (0,8,9),false,(471957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[213, 234, 36, 15, 14, 39],⟨areaIndex (2,3,8),true,(59257/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[214, 235, 37, 16, 248, 39],⟨areaIndex (3,8,9),true,(30259/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(30259/250000)⟩, ⟨areaIndex (2,3,8),true,(59257/500000)⟩, ⟨areaIndex (0,8,9),false,(471957/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(216597/1000000)⟩, ⟨areaIndex (2,4,5),false,(608277/1000000)⟩, ⟨areaIndex (1,2,5),true,(94181/500000)⟩,
   ⟨areaIndex (3,7,9),true,(352873/1000000)⟩, ⟨areaIndex (3,4,9),true,(160693/500000)⟩, ⟨areaIndex (2,4,5),true,(390879/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(406493/1000000)⟩, ⟨areaIndex (2,3,4),true,(391723/1000000)⟩, ⟨areaIndex (1,5,9),true,(471159/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[214, 234, 28, 27, 50, 20, 217],⟨areaIndex (7,8,9),true,(143129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[19, 31, 246, 28, 36, 239, 63],⟨areaIndex (3,5,7),true,(54269/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[20, 32, 247, 29, 250, 49, 63],⟨areaIndex (4,5,7),true,(79357/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,0,9, true⟩,[213, 56, 248, 34, 27, 5],⟨areaIndex (0,7,9),false,(25829/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[211, 10, 248, 30, 219, 44],⟨areaIndex (1,3,7),false,(24409/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[207, 3, 64, 17, 244, 234, 48],⟨areaIndex (2,7,9),true,(95931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[208, 68, 62, 242, 245, 235, 49],⟨areaIndex (2,8,9),true,(119013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,9, true⟩,[2, 227, 37, 243, 36, 214, 3],⟨areaIndex (0,8,9),false,(462647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,2,5, false⟩,[3, 228, 38, 244, 13, 145, 40],⟨areaIndex (2,5,8),false,(568001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,4, false⟩,[4, 229, 39, 245, 22, 66],⟨areaIndex (3,4,8),true,(56137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[5, 230, 40, 246, 248, 8],⟨areaIndex (3,5,8),true,(104907/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[6, 231, 41, 247, 58, 235, 8],⟨areaIndex (4,5,8),true,(1617/10000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(1617/10000)⟩, ⟨areaIndex (3,5,8),true,(104907/500000)⟩, ⟨areaIndex (3,4,8),true,(56137/500000)⟩,
   ⟨areaIndex (2,5,8),false,(568001/1000000)⟩, ⟨areaIndex (0,8,9),false,(462647/1000000)⟩, ⟨areaIndex (2,8,9),true,(119013/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(95931/500000)⟩, ⟨areaIndex (1,3,7),false,(24409/50000)⟩, ⟨areaIndex (0,7,9),false,(25829/125000)⟩,
   ⟨areaIndex (4,5,7),true,(79357/500000)⟩, ⟨areaIndex (3,5,7),true,(54269/200000)⟩, ⟨areaIndex (7,8,9),true,(143129/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,5,9, true⟩,[7, 232, 42, 248, 23, 205, 228],⟨areaIndex (5,8,9),false,(381847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[150, 11, 240, 22, 18, 251],⟨areaIndex (1,5,7),true,(70729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[151, 12, 241, 23, 151],⟨areaIndex (3,5,7),false,(407507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[210, 231, 9, 242, 25, 239, 22],⟨areaIndex (3,4,7),true,(95289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[210, 233, 16, 6, 254, 63, 27],⟨areaIndex (1,5,8),true,(489639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[211, 234, 17, 7, 29, 251, 42],⟨areaIndex (1,7,8),true,(174573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[212, 235, 18, 8, 249, 26, 61],⟨areaIndex (2,5,8),true,(459987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[213, 236, 19, 9, 28, 42, 13],⟨areaIndex (2,7,8),true,(203721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[214, 237, 20, 10, 18, 17, 236],⟨areaIndex (5,7,8),true,(14247/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[35, 20, 21, 241, 47, 270],⟨areaIndex (0,3,8),true,(43823/250000)⟩⟩,
   .regular ⟨.polynomial 88,[49, 48, 34],⟨areaIndex (0,1,3),true,(699333/1000000)⟩⟩, .regular ⟨.polynomial 89,[54, 49, 32],⟨areaIndex (0,2,3),true,(728279/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(728279/1000000)⟩, ⟨areaIndex (0,1,3),true,(699333/1000000)⟩, ⟨areaIndex (0,3,8),true,(43823/250000)⟩,
   ⟨areaIndex (5,7,8),true,(14247/100000)⟩, ⟨areaIndex (2,7,8),true,(203721/1000000)⟩, ⟨areaIndex (2,5,8),true,(459987/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(174573/1000000)⟩, ⟨areaIndex (1,5,8),true,(489639/1000000)⟩, ⟨areaIndex (3,4,7),true,(95289/500000)⟩,
   ⟨areaIndex (3,5,7),false,(407507/1000000)⟩, ⟨areaIndex (1,5,7),true,(70729/500000)⟩, ⟨areaIndex (5,8,9),false,(381847/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 55,[269, 268, 23],⟨areaIndex (0,8,9),true,(329129/1000000)⟩⟩, .regular ⟨.polynomial 0,[261, 47, 15],⟨areaIndex (1,3,4),true,(25609/62500)⟩⟩,
   .regular ⟨.polynomial 56,[262, 8, 246],⟨areaIndex (1,3,7),true,(360573/1000000)⟩⟩, .regular ⟨.polynomial 57,[261, 13, 24],⟨areaIndex (1,4,5),true,(98293/250000)⟩⟩,
   .regular ⟨.polynomial 70,[165, 29, 9],⟨areaIndex (3,5,8),false,(328499/1000000)⟩⟩, .regular ⟨.polynomial 71,[30, 9, 249],⟨areaIndex (2,3,7),true,(83047/200000)⟩⟩,
   .regular ⟨.polynomial 72,[53, 257, 27],⟨areaIndex (2,4,5),true,(197581/500000)⟩⟩, .regular ⟨.polynomial 59,[258, 25, 247],⟨areaIndex (2,5,9),true,(188931/500000)⟩⟩,
   .regular ⟨.polynomial 73,[252, 32, 31],⟨areaIndex (3,7,9),true,(71433/200000)⟩⟩, .regular ⟨.polynomial 3,[38, 262, 272, 264, 228],⟨areaIndex (1,2,3),true,(188523/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 270, 12, 0, 249],⟨areaIndex (2,3,8),true,(59859/500000)⟩⟩, .regular ⟨.polynomial 5,[12, 264, 284, 1, 247],⟨areaIndex (1,3,9),true,(219371/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(219371/1000000)⟩, ⟨areaIndex (2,3,8),true,(59859/500000)⟩, ⟨areaIndex (1,2,3),true,(188523/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(71433/200000)⟩, ⟨areaIndex (2,5,9),true,(188931/500000)⟩, ⟨areaIndex (2,4,5),true,(197581/500000)⟩,
   ⟨areaIndex (2,3,7),true,(83047/200000)⟩, ⟨areaIndex (3,5,8),false,(328499/1000000)⟩, ⟨areaIndex (1,4,5),true,(98293/250000)⟩,
   ⟨areaIndex (1,3,7),true,(360573/1000000)⟩, ⟨areaIndex (1,3,4),true,(25609/62500)⟩, ⟨areaIndex (0,8,9),true,(329129/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 8,[14, 0, 285, 272, 251],⟨areaIndex (3,8,9),true,(24471/200000)⟩⟩, .regular ⟨.polynomial 60,[63, 0, 286, 257, 51],⟨areaIndex (0,3,8),true,(8789/50000)⟩⟩,
   .regular ⟨.polynomial 74,[12, 258, 274, 22, 33],⟨areaIndex (3,4,8),true,(114363/1000000)⟩⟩, .regular ⟨.polynomial 75,[180, 263, 287, 270, 43],⟨areaIndex (0,3,5),true,(148611/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[45, 261, 278, 8, 177],⟨areaIndex (1,5,9),true,(118483/250000)⟩⟩, .regular ⟨.polynomial 76,[10, 262, 9, 265, 178],⟨areaIndex (4,5,9),true,(19223/62500)⟩⟩,
   .regular ⟨.polynomial 15,[237, 27, 273, 258, 263],⟨areaIndex (2,5,7),false,(103343/500000)⟩⟩, .regular ⟨.polynomial 77,[69, 37, 287, 13, 57],⟨areaIndex (0,2,7),true,(149123/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[280, 23, 27, 264, 15],⟨areaIndex (1,7,8),true,(178953/1000000)⟩⟩, .regular ⟨.polynomial 79,[266, 301, 13, 22, 242, 258, 182],⟨areaIndex (0,1,9),true,(146623/500000)⟩⟩,
   .regular ⟨.polynomial 19,[34, 290, 263, 293, 4, 291, 33],⟨areaIndex (0,4,7),true,(68471/500000)⟩⟩, .regular ⟨.polynomial 80,[24, 274, 20, 188, 73, 52, 184],⟨areaIndex (0,1,7),true,(16621/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(16621/100000)⟩, ⟨areaIndex (0,4,7),true,(68471/500000)⟩, ⟨areaIndex (0,1,9),true,(146623/500000)⟩,
   ⟨areaIndex (1,7,8),true,(178953/1000000)⟩, ⟨areaIndex (0,2,7),true,(149123/1000000)⟩, ⟨areaIndex (2,5,7),false,(103343/500000)⟩,
   ⟨areaIndex (4,5,9),true,(19223/62500)⟩, ⟨areaIndex (1,5,9),true,(118483/250000)⟩, ⟨areaIndex (0,3,5),true,(148611/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(114363/1000000)⟩, ⟨areaIndex (0,3,8),true,(8789/50000)⟩, ⟨areaIndex (3,8,9),true,(24471/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 27,[268, 189, 293, 279, 10, 275, 39],⟨areaIndex (0,3,7),true,(187929/1000000)⟩⟩, .regular ⟨.polynomial 81,[22, 17, 16, 54, 13, 276, 186],⟨areaIndex (1,7,9),true,(61721/250000)⟩⟩,
   .regular ⟨.polynomial 82,[27, 18, 10, 289, 263, 247, 252],⟨areaIndex (0,2,9),true,(22247/100000)⟩⟩, .regular ⟨.polynomial 83,[17, 48, 282, 285, 56, 35, 253],⟨areaIndex (2,4,7),true,(145661/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[290, 269, 11, 13, 16, 40, 245],⟨areaIndex (1,4,8),true,(52771/250000)⟩⟩, .regular ⟨.polynomial 31,[284, 270, 21, 14, 282, 41, 246],⟨areaIndex (2,4,8),true,(21417/125000)⟩⟩,
   .regular ⟨.polynomial 66,[20, 73, 292, 47, 59, 17, 191],⟨areaIndex (1,8,9),true,(363/2000)⟩⟩, .regular ⟨.polynomial 36,[279, 48, 24, 18, 286, 272, 254],⟨areaIndex (5,8,9),true,(114839/500000)⟩⟩,
   .regular ⟨.polynomial 67,[271, 18, 292],⟨areaIndex (0,1,8),false,(573/1000)⟩⟩, .regular ⟨.polynomial 37,[9, 302, 12],⟨areaIndex (0,1,8),true,(438163/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[14, 9, 28],⟨areaIndex (0,2,3),true,(752287/1000000)⟩⟩, .regular ⟨.polynomial 86,[10, 62, 44],⟨areaIndex (0,3,5),false,(17447/40000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(17447/40000)⟩, ⟨areaIndex (0,2,3),true,(752287/1000000)⟩, ⟨areaIndex (0,1,8),true,(438163/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(573/1000)⟩, ⟨areaIndex (5,8,9),true,(114839/500000)⟩, ⟨areaIndex (1,8,9),true,(363/2000)⟩,
   ⟨areaIndex (2,4,8),true,(21417/125000)⟩, ⟨areaIndex (1,4,8),true,(52771/250000)⟩, ⟨areaIndex (2,4,7),true,(145661/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(22247/100000)⟩, ⟨areaIndex (1,7,9),true,(61721/250000)⟩, ⟨areaIndex (0,3,7),true,(187929/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 39,[11, 267, 304],⟨areaIndex (3,7,9),false,(9801/20000)⟩⟩, .regular ⟨.polynomial 41,[297, 8, 22],⟨areaIndex (1,3,4),true,(418447/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[298, 17, 282],⟨areaIndex (1,3,7),true,(364953/1000000)⟩⟩, .regular ⟨.polynomial 44,[49, 13, 279],⟨areaIndex (1,5,9),true,(240671/500000)⟩⟩,
   .regular ⟨.polynomial 45,[29, 10, 25],⟨areaIndex (2,3,4),true,(405417/1000000)⟩⟩, .regular ⟨.polynomial 68,[30, 45, 285],⟨areaIndex (2,3,7),true,(416439/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[14, 293, 63],⟨areaIndex (2,4,5),true,(3179/8000)⟩⟩, .regular ⟨.polynomial 48,[28, 30, 284],⟨areaIndex (3,4,9),true,(164859/500000)⟩⟩,
   .regular ⟨.polynomial 49,[288, 31, 67],⟨areaIndex (3,7,9),true,(89621/250000)⟩⟩, .regular ⟨.polynomial 53,[35],⟨areaIndex (1,2,5),true,(188523/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[5],⟨areaIndex (2,4,5),false,(594583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[286, 8, 22, 23, 284, 11],⟨areaIndex (0,5,7),false,(196671/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(196671/1000000)⟩, ⟨areaIndex (2,4,5),false,(594583/1000000)⟩, ⟨areaIndex (1,2,5),true,(188523/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(89621/250000)⟩, ⟨areaIndex (3,4,9),true,(164859/500000)⟩, ⟨areaIndex (2,4,5),true,(3179/8000)⟩,
   ⟨areaIndex (2,3,7),true,(416439/1000000)⟩, ⟨areaIndex (2,3,4),true,(405417/1000000)⟩, ⟨areaIndex (1,5,9),true,(240671/500000)⟩,
   ⟨areaIndex (1,3,7),true,(364953/1000000)⟩, ⟨areaIndex (1,3,4),true,(418447/1000000)⟩, ⟨areaIndex (3,7,9),false,(9801/20000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[287, 308, 34, 14, 328, 284],⟨areaIndex (0,2,8),false,(117403/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[288, 309, 35, 15, 14, 39],⟨areaIndex (2,3,8),true,(1531/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[289, 310, 36, 16, 323, 38],⟨areaIndex (3,8,9),true,(61241/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[289, 309, 28, 27, 50, 20, 292],⟨areaIndex (7,8,9),true,(72593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[19, 31, 321, 28, 36, 314, 65],⟨areaIndex (3,5,7),true,(276959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[20, 32, 322, 29, 325, 49, 65],⟨areaIndex (4,5,7),true,(80823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,0,9, true⟩,[5, 58, 323, 34, 27, 70],⟨areaIndex (0,7,9),false,(96773/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[286, 10, 323, 30, 294, 43],⟨areaIndex (1,3,7),false,(24079/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[282, 3, 66, 17, 319, 309, 48],⟨areaIndex (2,7,9),true,(24861/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[283, 70, 64, 317, 320, 310, 49],⟨areaIndex (2,8,9),true,(119983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,9, true⟩,[2, 302, 37, 318, 36, 289, 3],⟨areaIndex (0,8,9),false,(7093/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,2,5, false⟩,[3, 303, 38, 319, 13, 220, 40],⟨areaIndex (2,5,8),false,(560199/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(560199/1000000)⟩, ⟨areaIndex (0,8,9),false,(7093/15625)⟩, ⟨areaIndex (2,8,9),true,(119983/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(24861/125000)⟩, ⟨areaIndex (1,3,7),false,(24079/50000)⟩, ⟨areaIndex (0,7,9),false,(96773/500000)⟩,
   ⟨areaIndex (4,5,7),true,(80823/500000)⟩, ⟨areaIndex (3,5,7),true,(276959/1000000)⟩, ⟨areaIndex (7,8,9),true,(72593/500000)⟩,
   ⟨areaIndex (3,8,9),true,(61241/500000)⟩, ⟨areaIndex (2,3,8),true,(1531/12500)⟩, ⟨areaIndex (0,2,8),false,(117403/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,3,4, false⟩,[4, 304, 39, 320, 22, 68],⟨areaIndex (3,4,8),true,(117611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[5, 305, 40, 321, 323, 8],⟨areaIndex (3,5,8),true,(213773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[6, 306, 41, 322, 58, 310, 8],⟨areaIndex (4,5,8),true,(2566/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,5,9, true⟩,[7, 307, 42, 323, 23, 280, 303],⟨areaIndex (5,8,9),false,(9357/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[225, 11, 315, 22, 18, 326],⟨areaIndex (1,5,7),true,(142673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[226, 12, 316, 23, 226],⟨areaIndex (3,5,7),false,(397561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[285, 306, 9, 317, 25, 314, 22],⟨areaIndex (3,4,7),true,(6083/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[285, 308, 16, 6, 329, 63, 27],⟨areaIndex (1,5,8),true,(495977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[286, 309, 17, 7, 29, 326, 42],⟨areaIndex (1,7,8),true,(18047/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[287, 310, 18, 8, 324, 26, 61],⟨areaIndex (2,5,8),true,(9349/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[288, 311, 19, 9, 28, 42, 13],⟨areaIndex (2,7,8),true,(104523/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[289, 312, 20, 10, 18, 17, 311],⟨areaIndex (5,7,8),true,(72219/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(72219/500000)⟩, ⟨areaIndex (2,7,8),true,(104523/500000)⟩, ⟨areaIndex (2,5,8),true,(9349/20000)⟩,
   ⟨areaIndex (1,7,8),true,(18047/100000)⟩, ⟨areaIndex (1,5,8),true,(495977/1000000)⟩, ⟨areaIndex (3,4,7),true,(6083/31250)⟩,
   ⟨areaIndex (3,5,7),false,(397561/1000000)⟩, ⟨areaIndex (1,5,7),true,(142673/1000000)⟩, ⟨areaIndex (5,8,9),false,(9357/25000)⟩,
   ⟨areaIndex (4,5,8),true,(2566/15625)⟩, ⟨areaIndex (3,5,8),true,(213773/1000000)⟩, ⟨areaIndex (3,4,8),true,(117611/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[35, 20, 21, 316, 47, 345],⟨areaIndex (0,3,8),true,(7147/40000)⟩⟩, .regular ⟨.polynomial 88,[49, 48, 34],⟨areaIndex (0,1,3),true,(179773/250000)⟩⟩,
   .regular ⟨.polynomial 89,[54, 49, 32],⟨areaIndex (0,2,3),true,(753491/1000000)⟩⟩, .regular ⟨.polynomial 55,[344, 343, 23],⟨areaIndex (0,8,9),true,(165593/500000)⟩⟩,
   .regular ⟨.polynomial 0,[336, 47, 15],⟨areaIndex (1,3,4),true,(84339/200000)⟩⟩, .regular ⟨.polynomial 56,[337, 8, 321],⟨areaIndex (1,3,7),true,(36647/100000)⟩⟩,
   .regular ⟨.polynomial 57,[336, 13, 24],⟨areaIndex (1,4,5),true,(397319/1000000)⟩⟩, .regular ⟨.polynomial 90,[14, 53, 319],⟨areaIndex (1,5,9),true,(482557/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[241, 30, 10],⟨areaIndex (3,5,8),false,(31707/100000)⟩⟩, .regular ⟨.polynomial 71,[31, 10, 325],⟨areaIndex (2,3,7),true,(212263/500000)⟩⟩,
   .regular ⟨.polynomial 72,[54, 333, 28],⟨areaIndex (2,4,5),true,(400307/1000000)⟩⟩, .regular ⟨.polynomial 59,[334, 26, 323],⟨areaIndex (2,5,9),true,(48111/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(48111/125000)⟩, ⟨areaIndex (2,4,5),true,(400307/1000000)⟩, ⟨areaIndex (2,3,7),true,(212263/500000)⟩,
   ⟨areaIndex (3,5,8),false,(31707/100000)⟩, ⟨areaIndex (1,5,9),true,(482557/1000000)⟩, ⟨areaIndex (1,4,5),true,(397319/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(36647/100000)⟩, ⟨areaIndex (1,3,4),true,(84339/200000)⟩, ⟨areaIndex (0,8,9),true,(165593/500000)⟩,
   ⟨areaIndex (0,2,3),true,(753491/1000000)⟩, ⟨areaIndex (0,1,3),true,(179773/250000)⟩, ⟨areaIndex (0,3,8),true,(7147/40000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 73,[328, 33, 32],⟨areaIndex (3,7,9),true,(90167/250000)⟩⟩, .regular ⟨.polynomial 3,[39, 338, 348, 340, 304],⟨areaIndex (1,2,3),true,(188553/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 346, 13, 0, 325],⟨areaIndex (2,3,8),true,(123267/1000000)⟩⟩, .regular ⟨.polynomial 5,[13, 340, 360, 1, 323],⟨areaIndex (1,3,9),true,(55363/250000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 0, 361, 348, 327],⟨areaIndex (3,8,9),true,(61839/500000)⟩⟩, .regular ⟨.polynomial 60,[64, 0, 362, 333, 52],⟨areaIndex (0,3,8),true,(89567/500000)⟩⟩,
   .regular ⟨.polynomial 74,[13, 334, 350, 23, 34],⟨areaIndex (3,4,8),true,(59513/500000)⟩⟩, .regular ⟨.polynomial 75,[256, 339, 363, 346, 44],⟨areaIndex (0,3,5),true,(76017/500000)⟩⟩,
   .regular ⟨.polynomial 76,[9, 337, 8, 340, 253],⟨areaIndex (4,5,9),true,(77947/250000)⟩⟩, .regular ⟨.polynomial 77,[68, 36, 361, 11, 56],⟨areaIndex (0,2,7),true,(39209/250000)⟩⟩,
   .regular ⟨.polynomial 78,[354, 22, 26, 338, 13],⟨areaIndex (1,7,8),true,(587/3125)⟩⟩, .regular ⟨.polynomial 79,[340, 375, 11, 21, 316, 332, 256],⟨areaIndex (0,1,9),true,(38381/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(38381/125000)⟩, ⟨areaIndex (1,7,8),true,(587/3125)⟩, ⟨areaIndex (0,2,7),true,(39209/250000)⟩,
   ⟨areaIndex (4,5,9),true,(77947/250000)⟩, ⟨areaIndex (0,3,5),true,(76017/500000)⟩, ⟨areaIndex (3,4,8),true,(59513/500000)⟩,
   ⟨areaIndex (0,3,8),true,(89567/500000)⟩, ⟨areaIndex (3,8,9),true,(61839/500000)⟩, ⟨areaIndex (1,3,9),true,(55363/250000)⟩,
   ⟨areaIndex (2,3,8),true,(123267/1000000)⟩, ⟨areaIndex (1,2,3),true,(188553/1000000)⟩, ⟨areaIndex (3,7,9),true,(90167/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 19,[33, 364, 337, 367, 3, 365, 32],⟨areaIndex (0,4,7),true,(70693/500000)⟩⟩, .regular ⟨.polynomial 80,[23, 348, 19, 262, 72, 51, 258],⟨areaIndex (0,1,7),true,(42541/250000)⟩⟩,
   .regular ⟨.polynomial 27,[342, 263, 367, 353, 8, 349, 38],⟨areaIndex (0,3,7),true,(2986/15625)⟩⟩, .regular ⟨.polynomial 81,[21, 15, 14, 53, 11, 350, 260],⟨areaIndex (1,7,9),true,(50637/200000)⟩⟩,
   .regular ⟨.polynomial 83,[14, 46, 355, 358, 54, 33, 326],⟨areaIndex (2,4,7),true,(147043/1000000)⟩⟩, .regular ⟨.polynomial 84,[363, 342, 21, 10, 13, 38, 318],⟨areaIndex (1,4,8),true,(216311/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[357, 343, 18, 11, 355, 39, 319],⟨areaIndex (2,4,8),true,(4373/25000)⟩⟩, .regular ⟨.polynomial 91,[351, 27, 375, 14, 11, 344, 39],⟨areaIndex (0,3,4),true,(377/2500)⟩⟩,
   .regular ⟨.polynomial 66,[18, 72, 366, 46, 58, 15, 265],⟨areaIndex (1,8,9),true,(183253/1000000)⟩⟩, .regular ⟨.polynomial 36,[353, 47, 22, 16, 360, 346, 328],⟨areaIndex (5,8,9),true,(231779/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[345, 16, 366],⟨areaIndex (0,1,8),false,(284823/500000)⟩⟩, .regular ⟨.polynomial 37,[9, 376, 12],⟨areaIndex (0,1,8),true,(112751/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(112751/250000)⟩, ⟨areaIndex (0,1,8),false,(284823/500000)⟩, ⟨areaIndex (5,8,9),true,(231779/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(183253/1000000)⟩, ⟨areaIndex (0,3,4),true,(377/2500)⟩, ⟨areaIndex (2,4,8),true,(4373/25000)⟩,
   ⟨areaIndex (1,4,8),true,(216311/1000000)⟩, ⟨areaIndex (2,4,7),true,(147043/1000000)⟩, ⟨areaIndex (1,7,9),true,(50637/200000)⟩,
   ⟨areaIndex (0,3,7),true,(2986/15625)⟩, ⟨areaIndex (0,1,7),true,(42541/250000)⟩, ⟨areaIndex (0,4,7),true,(70693/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 85,[14, 9, 26],⟨areaIndex (0,2,3),true,(386233/500000)⟩⟩, .regular ⟨.polynomial 86,[10, 61, 43],⟨areaIndex (0,3,5),false,(50391/125000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 341, 378],⟨areaIndex (3,7,9),false,(779/1600)⟩⟩, .regular ⟨.polynomial 41,[371, 9, 20],⟨areaIndex (1,3,4),true,(428337/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[372, 17, 356],⟨areaIndex (1,3,7),true,(4673/12500)⟩⟩, .regular ⟨.polynomial 44,[48, 13, 353],⟨areaIndex (1,5,9),true,(244429/500000)⟩⟩,
   .regular ⟨.polynomial 45,[27, 11, 23],⟨areaIndex (2,3,4),true,(417213/1000000)⟩⟩, .regular ⟨.polynomial 92,[276, 33, 366],⟨areaIndex (3,5,7),false,(194737/500000)⟩⟩,
   .regular ⟨.polynomial 93,[277, 32, 361],⟨areaIndex (2,3,9),true,(94909/1000000)⟩⟩, .regular ⟨.polynomial 68,[30, 46, 361],⟨areaIndex (2,3,7),true,(425313/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[17, 369, 64],⟨areaIndex (2,4,5),true,(401689/1000000)⟩⟩, .regular ⟨.polynomial 48,[28, 30, 360],⟨areaIndex (3,4,9),true,(41963/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(41963/125000)⟩, ⟨areaIndex (2,4,5),true,(401689/1000000)⟩, ⟨areaIndex (2,3,7),true,(425313/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(94909/1000000)⟩, ⟨areaIndex (3,5,7),false,(194737/500000)⟩, ⟨areaIndex (2,3,4),true,(417213/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(244429/500000)⟩, ⟨areaIndex (1,3,7),true,(4673/12500)⟩, ⟨areaIndex (1,3,4),true,(428337/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(779/1600)⟩, ⟨areaIndex (0,3,5),false,(50391/125000)⟩, ⟨areaIndex (0,2,3),true,(386233/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 94,[4, 9, 360],⟨areaIndex (3,5,9),false,(783349/1000000)⟩⟩, .support 95 ⟨areaIndex (0,5,9), areaIndex (0,8,9), areaIndex (0,5,8), (1023/1000)⟩ [391, 62] ⟨areaIndex (0,5,8),true,(77597/500000)⟩,
   .regular ⟨.polynomial 53,[36],⟨areaIndex (1,2,5),true,(188553/1000000)⟩⟩, .regular ⟨.polynomial 69,[8],⟨areaIndex (2,4,5),false,(582787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[363, 11, 25, 26, 363],⟨areaIndex (0,1,7),false,(69209/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[364, 12, 26, 27, 362, 15],⟨areaIndex (0,5,7),false,(180347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[365, 13, 27, 28, 291, 3, 287],⟨areaIndex (2,5,7),false,(192421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[366, 387, 37, 19, 18, 41],⟨areaIndex (2,3,8),true,(125467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[367, 388, 38, 20, 401, 40],⟨areaIndex (3,8,9),true,(123799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[367, 387, 32, 31, 53, 24, 370],⟨areaIndex (7,8,9),true,(146461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,9, true⟩,[23, 35, 399, 32, 34, 71],⟨areaIndex (0,7,9),false,(90011/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[24, 36, 400, 33, 39, 393, 69],⟨areaIndex (3,5,7),true,(70291/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(70291/250000)⟩, ⟨areaIndex (0,7,9),false,(90011/500000)⟩, ⟨areaIndex (7,8,9),true,(146461/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(123799/1000000)⟩, ⟨areaIndex (2,3,8),true,(125467/1000000)⟩, ⟨areaIndex (2,5,7),false,(192421/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(180347/1000000)⟩, ⟨areaIndex (0,1,7),false,(69209/250000)⟩, ⟨areaIndex (2,4,5),false,(582787/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(188553/1000000)⟩, ⟨areaIndex (0,5,8),true,(77597/500000)⟩, ⟨areaIndex (3,5,9),false,(783349/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[25, 37, 401, 34, 404, 53, 69],⟨areaIndex (4,5,7),true,(81979/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,3, true⟩,[369, 15, 34, 39, 372, 47],⟨areaIndex (1,3,7),false,(473397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[363, 374, 402, 405, 414, 11, 397],⟨areaIndex (1,2,7),true,(28241/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[361, 3, 70, 22, 398, 18, 51],⟨areaIndex (2,7,9),true,(204419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[362, 74, 68, 396, 399, 19, 52],⟨areaIndex (2,8,9),true,(121613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,1, true⟩,[3, 381, 42, 397, 376, 12],⟨areaIndex (0,1,8),false,(282713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,9, true⟩,[4, 382, 43, 398, 42, 369, 7],⟨areaIndex (0,8,9),false,(13847/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,2,5, false⟩,[5, 383, 44, 399, 16, 300, 12],⟨areaIndex (2,5,8),false,(137849/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,4, false⟩,[6, 384, 45, 400, 28, 73],⟨areaIndex (3,4,8),true,(30597/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[7, 385, 46, 401, 403, 9],⟨areaIndex (3,5,8),true,(43659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[8, 386, 47, 402, 63, 390, 9],⟨areaIndex (4,5,8),true,(41681/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,5,9, true⟩,[9, 387, 48, 403, 29, 22, 383],⟨areaIndex (5,8,9),false,(18063/50000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(18063/50000)⟩, ⟨areaIndex (4,5,8),true,(41681/250000)⟩, ⟨areaIndex (3,5,8),true,(43659/200000)⟩,
   ⟨areaIndex (3,4,8),true,(30597/250000)⟩, ⟨areaIndex (2,5,8),false,(137849/250000)⟩, ⟨areaIndex (0,8,9),false,(13847/31250)⟩,
   ⟨areaIndex (0,1,8),false,(282713/500000)⟩, ⟨areaIndex (2,8,9),true,(121613/1000000)⟩, ⟨areaIndex (2,7,9),true,(204419/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(28241/250000)⟩, ⟨areaIndex (1,3,7),false,(473397/1000000)⟩, ⟨areaIndex (4,5,7),true,(81979/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[305, 12, 395, 26, 21, 406],⟨areaIndex (1,5,7),true,(143557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[306, 13, 396, 27, 306],⟨areaIndex (3,5,7),false,(388687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[365, 386, 10, 397, 31, 394, 26],⟨areaIndex (3,4,7),true,(49487/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[365, 388, 18, 6, 409, 68, 33],⟨areaIndex (1,5,8),true,(250513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[366, 389, 19, 7, 403, 29, 64],⟨areaIndex (2,5,8),true,(236267/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[367, 390, 20, 8, 31, 48, 13],⟨areaIndex (2,7,8),true,(213369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[368, 391, 21, 9, 18, 17, 390],⟨areaIndex (5,7,8),true,(29197/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[40, 21, 22, 395, 52, 424],⟨areaIndex (0,3,8),true,(45289/250000)⟩⟩,
   .regular ⟨.polynomial 88,[54, 53, 39],⟨areaIndex (0,1,3),true,(183777/250000)⟩⟩, .regular ⟨.polynomial 89,[59, 54, 35],⟨areaIndex (0,2,3),true,(773253/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[423, 422, 24],⟨areaIndex (0,8,9),true,(332461/1000000)⟩⟩, .regular ⟨.polynomial 0,[415, 53, 14],⟨areaIndex (1,3,4),true,(431699/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(431699/1000000)⟩, ⟨areaIndex (0,8,9),true,(332461/1000000)⟩, ⟨areaIndex (0,2,3),true,(773253/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(183777/250000)⟩, ⟨areaIndex (0,3,8),true,(45289/250000)⟩, ⟨areaIndex (5,7,8),true,(29197/200000)⟩,
   ⟨areaIndex (2,7,8),true,(213369/1000000)⟩, ⟨areaIndex (2,5,8),true,(236267/500000)⟩, ⟨areaIndex (1,5,8),true,(250513/500000)⟩,
   ⟨areaIndex (3,4,7),true,(49487/250000)⟩, ⟨areaIndex (3,5,7),false,(388687/1000000)⟩, ⟨areaIndex (1,5,7),true,(143557/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 57,[414, 11, 23],⟨areaIndex (1,4,5),true,(80103/200000)⟩⟩, .regular ⟨.polynomial 90,[12, 57, 397],⟨areaIndex (1,5,9),true,(244871/500000)⟩⟩,
   .regular ⟨.polynomial 58,[30, 55, 17],⟨areaIndex (2,3,4),true,(16911/40000)⟩⟩, .regular ⟨.polynomial 70,[320, 31, 10],⟨areaIndex (3,5,8),false,(308999/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[32, 10, 404],⟨areaIndex (2,3,7),true,(107959/250000)⟩⟩, .regular ⟨.polynomial 72,[60, 412, 28],⟨areaIndex (2,4,5),true,(404001/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[413, 26, 402],⟨areaIndex (2,5,9),true,(390419/1000000)⟩⟩, .regular ⟨.polynomial 73,[407, 34, 33],⟨areaIndex (3,7,9),true,(18163/50000)⟩⟩,
   .regular ⟨.polynomial 96,[444, 47, 10, 427, 397],⟨areaIndex (1,2,3),true,(191353/1000000)⟩⟩, .regular ⟨.polynomial 4,[11, 425, 13, 0, 404],⟨areaIndex (2,3,8),true,(126609/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 49, 439, 1, 402],⟨areaIndex (1,3,9),true,(226869/1000000)⟩⟩, .regular ⟨.polynomial 7,[14, 411, 68, 427, 33],⟨areaIndex (0,3,8),true,(45489/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(45489/250000)⟩, ⟨areaIndex (1,3,9),true,(226869/1000000)⟩, ⟨areaIndex (2,3,8),true,(126609/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(191353/1000000)⟩, ⟨areaIndex (3,7,9),true,(18163/50000)⟩, ⟨areaIndex (2,5,9),true,(390419/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(404001/1000000)⟩, ⟨areaIndex (2,3,7),true,(107959/250000)⟩, ⟨areaIndex (3,5,8),false,(308999/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(16911/40000)⟩, ⟨areaIndex (1,5,9),true,(244871/500000)⟩, ⟨areaIndex (1,4,5),true,(80103/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 8,[0, 1, 441, 428, 407],⟨areaIndex (3,8,9),true,(7857/62500)⟩⟩, .regular ⟨.polynomial 74,[13, 413, 429, 22, 35],⟨areaIndex (3,4,8),true,(24739/200000)⟩⟩,
   .regular ⟨.polynomial 75,[335, 418, 442, 425, 46],⟨areaIndex (0,3,5),true,(155111/1000000)⟩⟩, .regular ⟨.polynomial 76,[9, 416, 8, 419, 332],⟨areaIndex (4,5,9),true,(78717/250000)⟩⟩,
   .regular ⟨.polynomial 97,[441, 72, 440, 77, 47],⟨areaIndex (7,8,9),true,(148157/1000000)⟩⟩, .regular ⟨.polynomial 77,[74, 37, 441, 12, 62],⟨areaIndex (0,2,7),true,(162723/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[434, 23, 26, 418, 14],⟨areaIndex (1,7,8),true,(48683/250000)⟩⟩, .regular ⟨.polynomial 79,[420, 455, 12, 22, 396, 412, 336],⟨areaIndex (0,1,9),true,(318327/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[442, 77, 434, 22, 41, 72, 415],⟨areaIndex (2,4,7),true,(74349/500000)⟩⟩, .regular ⟨.polynomial 19,[34, 445, 418, 448, 5, 446, 33],⟨areaIndex (0,4,7),true,(73959/500000)⟩⟩,
   .regular ⟨.polynomial 99,[440, 447, 33, 10, 65, 56, 40],⟨areaIndex (3,5,7),true,(11413/40000)⟩⟩, .regular ⟨.polynomial 80,[26, 430, 66, 344, 80, 56, 340],⟨areaIndex (0,1,7),true,(86813/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(86813/500000)⟩, ⟨areaIndex (3,5,7),true,(11413/40000)⟩, ⟨areaIndex (0,4,7),true,(73959/500000)⟩,
   ⟨areaIndex (2,4,7),true,(74349/500000)⟩, ⟨areaIndex (0,1,9),true,(318327/1000000)⟩, ⟨areaIndex (1,7,8),true,(48683/250000)⟩,
   ⟨areaIndex (0,2,7),true,(162723/1000000)⟩, ⟨areaIndex (7,8,9),true,(148157/1000000)⟩, ⟨areaIndex (4,5,9),true,(78717/250000)⟩,
   ⟨areaIndex (0,3,5),true,(155111/1000000)⟩, ⟨areaIndex (3,4,8),true,(24739/200000)⟩, ⟨areaIndex (3,8,9),true,(7857/62500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 27,[424, 345, 449, 435, 12, 431, 40],⟨areaIndex (0,3,7),true,(19463/100000)⟩⟩, .regular ⟨.polynomial 81,[68, 18, 17, 58, 14, 432, 342],⟨areaIndex (1,7,9),true,(129849/500000)⟩⟩,
   .regular ⟨.polynomial 84,[444, 423, 24, 12, 15, 39, 61],⟨areaIndex (1,4,8),true,(224159/1000000)⟩⟩, .regular ⟨.polynomial 31,[438, 424, 20, 13, 66, 40, 62],⟨areaIndex (2,4,8),true,(18039/100000)⟩⟩,
   .regular ⟨.polynomial 100,[25, 424, 432, 48, 22, 20, 345],⟨areaIndex (4,7,9),true,(45223/200000)⟩⟩, .regular ⟨.polynomial 91,[433, 30, 457, 16, 14, 426, 41],⟨areaIndex (0,3,4),true,(157879/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[21, 80, 448, 49, 63, 17, 347],⟨areaIndex (1,8,9),true,(46581/250000)⟩⟩, .regular ⟨.polynomial 101,[7, 6, 74],⟨areaIndex (0,1,3),true,(46381/62500)⟩⟩,
   .regular ⟨.polynomial 37,[8, 457, 13],⟨areaIndex (0,1,8),true,(230679/500000)⟩⟩, .regular ⟨.polynomial 85,[15, 8, 28],⟨areaIndex (0,2,3),true,(789189/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[9, 64, 44],⟨areaIndex (0,3,5),false,(93601/250000)⟩⟩, .regular ⟨.polynomial 39,[10, 422, 459],⟨areaIndex (3,7,9),false,(483349/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(483349/1000000)⟩, ⟨areaIndex (0,3,5),false,(93601/250000)⟩, ⟨areaIndex (0,2,3),true,(789189/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(230679/500000)⟩, ⟨areaIndex (0,1,3),true,(46381/62500)⟩, ⟨areaIndex (1,8,9),true,(46581/250000)⟩,
   ⟨areaIndex (0,3,4),true,(157879/1000000)⟩, ⟨areaIndex (4,7,9),true,(45223/200000)⟩, ⟨areaIndex (2,4,8),true,(18039/100000)⟩,
   ⟨areaIndex (1,4,8),true,(224159/1000000)⟩, ⟨areaIndex (1,7,9),true,(129849/500000)⟩, ⟨areaIndex (0,3,7),true,(19463/100000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 102,[14, 460, 7],⟨areaIndex (0,4,9),true,(467033/1000000)⟩⟩, .regular ⟨.polynomial 40,[462, 461, 20],⟨areaIndex (0,8,9),true,(334157/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[454, 11, 24],⟨areaIndex (1,3,4),true,(220427/500000)⟩⟩, .regular ⟨.polynomial 42,[455, 20, 439],⟨areaIndex (1,3,7),true,(95183/250000)⟩⟩,
   .regular ⟨.polynomial 44,[51, 14, 436],⟨areaIndex (1,5,9),true,(99251/200000)⟩⟩, .regular ⟨.polynomial 45,[31, 13, 27],⟨areaIndex (2,3,4),true,(215347/500000)⟩⟩,
   .regular ⟨.polynomial 92,[359, 449, 19],⟨areaIndex (2,3,7),false,(21147/40000)⟩⟩, .regular ⟨.polynomial 92,[360, 38, 450],⟨areaIndex (3,5,7),false,(95541/250000)⟩⟩,
   .regular ⟨.polynomial 93,[361, 37, 445],⟨areaIndex (2,3,9),true,(2511/25000)⟩⟩, .regular ⟨.polynomial 68,[35, 51, 445],⟨areaIndex (2,3,7),true,(216489/500000)⟩⟩,
   .regular ⟨.polynomial 87,[25, 453, 69],⟨areaIndex (2,4,5),true,(50707/125000)⟩⟩, .regular ⟨.polynomial 48,[33, 34, 444],⟨areaIndex (3,4,9),true,(342407/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(342407/1000000)⟩, ⟨areaIndex (2,4,5),true,(50707/125000)⟩, ⟨areaIndex (2,3,7),true,(216489/500000)⟩,
   ⟨areaIndex (2,3,9),true,(2511/25000)⟩, ⟨areaIndex (3,5,7),false,(95541/250000)⟩, ⟨areaIndex (2,3,7),false,(21147/40000)⟩,
   ⟨areaIndex (2,3,4),true,(215347/500000)⟩, ⟨areaIndex (1,5,9),true,(99251/200000)⟩, ⟨areaIndex (1,3,7),true,(95183/250000)⟩,
   ⟨areaIndex (1,3,4),true,(220427/500000)⟩, ⟨areaIndex (0,8,9),true,(334157/1000000)⟩, ⟨areaIndex (0,4,9),true,(467033/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 94,[4, 12, 444],⟨areaIndex (3,5,9),false,(772513/1000000)⟩⟩, .support 95 ⟨areaIndex (0,5,9), areaIndex (0,8,9), areaIndex (0,5,8), (1023/1000)⟩ [475, 66] ⟨areaIndex (0,5,8),true,(158153/1000000)⟩,
   .regular ⟨.polynomial 53,[41],⟨areaIndex (1,2,5),true,(191353/1000000)⟩⟩, .regular ⟨.polynomial 69,[4],⟨areaIndex (2,3,4),false,(74293/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[447, 12, 27, 28, 447],⟨areaIndex (0,1,7),false,(133209/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[448, 13, 28, 29, 446, 18],⟨areaIndex (0,5,7),false,(41787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[449, 14, 29, 30, 375, 3, 371],⟨areaIndex (2,5,7),false,(44649/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[450, 471, 43, 22, 21, 46],⟨areaIndex (2,3,8),true,(16069/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[450, 470, 34, 32, 18, 25, 453],⟨areaIndex (7,8,9),true,(74241/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,9, true⟩,[75, 38, 482, 33, 37, 74],⟨areaIndex (0,7,9),false,(82631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[76, 39, 483, 34, 43, 476, 72],⟨areaIndex (3,5,7),true,(3569/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[77, 40, 484, 35, 487, 58, 72],⟨areaIndex (4,5,7),true,(166217/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(166217/1000000)⟩, ⟨areaIndex (3,5,7),true,(3569/12500)⟩, ⟨areaIndex (0,7,9),false,(82631/500000)⟩,
   ⟨areaIndex (7,8,9),true,(74241/500000)⟩, ⟨areaIndex (2,3,8),true,(16069/125000)⟩, ⟨areaIndex (2,5,7),false,(44649/250000)⟩,
   ⟨areaIndex (0,5,7),false,(41787/250000)⟩, ⟨areaIndex (0,1,7),false,(133209/500000)⟩, ⟨areaIndex (2,3,4),false,(74293/125000)⟩,
   ⟨areaIndex (1,2,5),true,(191353/1000000)⟩, ⟨areaIndex (0,5,8),true,(158153/1000000)⟩, ⟨areaIndex (3,5,9),false,(772513/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,1,3, true⟩,[452, 14, 35, 42, 455, 51],⟨areaIndex (1,3,7),false,(7237/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[446, 457, 485, 488, 497, 10, 480],⟨areaIndex (1,2,7),true,(113511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[444, 3, 73, 22, 481, 17, 55],⟨areaIndex (2,7,9),true,(209423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[445, 77, 71, 479, 482, 18, 56],⟨areaIndex (2,8,9),true,(124969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,1, true⟩,[3, 464, 45, 480, 459, 11],⟨areaIndex (0,1,8),false,(55723/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[4, 465, 46, 481, 33, 40],⟨areaIndex (0,3,8),true,(94043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,9, true⟩,[5, 466, 47, 482, 46, 453, 8],⟨areaIndex (0,8,9),false,(215317/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,2,5, false⟩,[6, 467, 48, 483, 16, 384, 12],⟨areaIndex (2,5,8),false,(135051/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,2,7, false⟩,[7, 468, 49, 484, 6, 25],⟨areaIndex (2,7,8),false,(293577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,4, false⟩,[8, 469, 50, 485, 30, 78],⟨areaIndex (3,4,8),true,(25653/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[9, 470, 51, 486, 488, 11],⟨areaIndex (3,5,8),true,(22399/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[10, 471, 52, 487, 70, 475, 11],⟨areaIndex (4,5,8),true,(169447/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(169447/1000000)⟩, ⟨areaIndex (3,5,8),true,(22399/100000)⟩, ⟨areaIndex (3,4,8),true,(25653/200000)⟩,
   ⟨areaIndex (2,7,8),false,(293577/1000000)⟩, ⟨areaIndex (2,5,8),false,(135051/250000)⟩, ⟨areaIndex (0,8,9),false,(215317/500000)⟩,
   ⟨areaIndex (0,3,8),true,(94043/500000)⟩, ⟨areaIndex (0,1,8),false,(55723/100000)⟩, ⟨areaIndex (2,8,9),true,(124969/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(209423/1000000)⟩, ⟨areaIndex (1,2,7),true,(113511/1000000)⟩, ⟨areaIndex (1,3,7),false,(7237/15625)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,5,7, true⟩,[11, 472, 53, 488, 83, 28],⟨areaIndex (5,7,8),false,(199869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,5,9, true⟩,[12, 473, 54, 489, 32, 24, 469],⟨areaIndex (5,8,9),false,(343969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,7,9, true⟩,[13, 474, 55, 490, 48, 38],⟨areaIndex (7,8,9),false,(2371/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[392, 16, 482, 29, 24, 493],⟨areaIndex (1,5,7),true,(2271/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[451, 472, 13, 483, 34, 480, 28],⟨areaIndex (3,4,7),true,(50421/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[451, 474, 64, 7, 495, 76, 36],⟨areaIndex (1,5,8),true,(252897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[452, 475, 65, 8, 489, 31, 71],⟨areaIndex (2,5,8),true,(476697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[453, 476, 66, 9, 33, 58, 16],⟨areaIndex (2,7,8),true,(6803/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[454, 477, 67, 10, 21, 20, 476],⟨areaIndex (5,7,8),true,(2307/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[45, 24, 68, 481, 51, 59, 44],⟨areaIndex (0,4,8),true,(106189/500000)⟩⟩,
   .regular ⟨.polynomial 88,[58, 57, 42],⟨areaIndex (0,1,3),true,(187247/250000)⟩⟩, .regular ⟨.polynomial 89,[65, 58, 37],⟨areaIndex (0,2,3),true,(790331/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(790331/1000000)⟩, ⟨areaIndex (0,1,3),true,(187247/250000)⟩, ⟨areaIndex (0,4,8),true,(106189/500000)⟩,
   ⟨areaIndex (5,7,8),true,(2307/15625)⟩, ⟨areaIndex (2,7,8),true,(6803/31250)⟩, ⟨areaIndex (2,5,8),true,(476697/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(252897/500000)⟩, ⟨areaIndex (3,4,7),true,(50421/250000)⟩, ⟨areaIndex (1,5,7),true,(2271/15625)⟩,
   ⟨areaIndex (7,8,9),false,(2371/10000)⟩, ⟨areaIndex (5,8,9),false,(343969/1000000)⟩, ⟨areaIndex (5,7,8),false,(199869/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 103,[66, 509, 4],⟨areaIndex (0,2,8),true,(473419/1000000)⟩⟩, .regular ⟨.polynomial 0,[501, 58, 15],⟨areaIndex (1,3,4),true,(27839/62500)⟩⟩,
   .regular ⟨.polynomial 57,[500, 10, 26],⟨areaIndex (1,4,5),true,(404561/1000000)⟩⟩, .regular ⟨.polynomial 70,[404, 31, 8],⟨areaIndex (3,5,8),false,(301751/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[32, 8, 488],⟨areaIndex (2,3,7),true,(27453/62500)⟩⟩, .regular ⟨.polynomial 72,[68, 496, 29],⟨areaIndex (2,4,5),true,(81583/200000)⟩⟩,
   .regular ⟨.polynomial 59,[497, 27, 486],⟨areaIndex (2,5,9),true,(395423/1000000)⟩⟩, .regular ⟨.polynomial 104,[41, 515, 517, 516, 24],⟨areaIndex (0,5,7),true,(94407/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[528, 47, 8, 511, 481],⟨areaIndex (1,2,3),true,(196383/1000000)⟩⟩, .regular ⟨.polynomial 4,[9, 509, 27, 0, 488],⟨areaIndex (2,3,8),true,(26239/200000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 49, 523, 1, 486],⟨areaIndex (1,3,9),true,(236893/1000000)⟩⟩, .regular ⟨.polynomial 7,[12, 495, 70, 511, 34],⟨areaIndex (0,3,8),true,(18947/100000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(18947/100000)⟩, ⟨areaIndex (1,3,9),true,(236893/1000000)⟩, ⟨areaIndex (2,3,8),true,(26239/200000)⟩,
   ⟨areaIndex (1,2,3),true,(196383/1000000)⟩, ⟨areaIndex (0,5,7),true,(94407/1000000)⟩, ⟨areaIndex (2,5,9),true,(395423/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(81583/200000)⟩, ⟨areaIndex (2,3,7),true,(27453/62500)⟩, ⟨areaIndex (3,5,8),false,(301751/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(404561/1000000)⟩, ⟨areaIndex (1,3,4),true,(27839/62500)⟩, ⟨areaIndex (0,2,8),true,(473419/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 105,[71, 1, 525, 56, 491],⟨areaIndex (3,7,9),true,(73733/200000)⟩⟩, .regular ⟨.polynomial 8,[1, 2, 526, 513, 492],⟨areaIndex (3,8,9),true,(129993/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[12, 498, 514, 21, 37],⟨areaIndex (3,4,8),true,(129933/1000000)⟩⟩, .regular ⟨.polynomial 97,[524, 73, 523, 80, 24],⟨areaIndex (0,1,7),true,(35649/200000)⟩⟩,
   .regular ⟨.polynomial 77,[75, 37, 524, 11, 64],⟨areaIndex (0,2,7),true,(84421/500000)⟩⟩, .regular ⟨.polynomial 106,[16, 501, 526, 7, 32],⟨areaIndex (0,3,8),true,(191531/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[518, 21, 24, 502, 14],⟨areaIndex (1,7,8),true,(201391/1000000)⟩⟩, .regular ⟨.polynomial 107,[24, 500, 39, 31, 29],⟨areaIndex (2,4,8),true,(11903/62500)⟩⟩,
   .regular ⟨.polynomial 79,[505, 540, 13, 21, 481, 497, 421],⟨areaIndex (0,1,9),true,(164217/500000)⟩⟩, .regular ⟨.polynomial 108,[527, 530, 519, 20, 43, 23, 40],⟨areaIndex (2,4,7),true,(15391/100000)⟩⟩,
   .regular ⟨.polynomial 99,[524, 531, 30, 4, 66, 56, 41],⟨areaIndex (3,5,7),true,(9267/31250)⟩⟩, .regular ⟨.polynomial 27,[507, 428, 532, 518, 5, 514, 39],⟨areaIndex (0,3,7),true,(200311/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(200311/1000000)⟩, ⟨areaIndex (3,5,7),true,(9267/31250)⟩, ⟨areaIndex (2,4,7),true,(15391/100000)⟩,
   ⟨areaIndex (0,1,9),true,(164217/500000)⟩, ⟨areaIndex (2,4,8),true,(11903/62500)⟩, ⟨areaIndex (1,7,8),true,(201391/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(191531/1000000)⟩, ⟨areaIndex (0,2,7),true,(84421/500000)⟩, ⟨areaIndex (0,1,7),true,(35649/200000)⟩,
   ⟨areaIndex (3,4,8),true,(129933/1000000)⟩, ⟨areaIndex (3,8,9),true,(129993/1000000)⟩, ⟨areaIndex (3,7,9),true,(73733/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 81,[68, 17, 11, 57, 13, 515, 425],⟨areaIndex (1,7,9),true,(53611/200000)⟩⟩, .regular ⟨.polynomial 109,[16, 37, 527, 5, 58, 10, 426],⟨areaIndex (1,4,8),true,(47677/200000)⟩⟩,
   .regular ⟨.polynomial 36,[514, 46, 20, 12, 521, 507, 58],⟨areaIndex (5,8,9),true,(238649/1000000)⟩⟩, .regular ⟨.polynomial 101,[11, 3, 71],⟨areaIndex (0,1,3),true,(94911/125000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 537, 9],⟨areaIndex (0,1,8),true,(118159/250000)⟩⟩, .regular ⟨.polynomial 85,[12, 5, 24],⟨areaIndex (0,2,3),true,(808401/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 539, 34],⟨areaIndex (0,2,8),true,(239769/500000)⟩⟩, .regular ⟨.polynomial 39,[7, 502, 539],⟨areaIndex (3,7,9),false,(119417/250000)⟩⟩,
   .regular ⟨.polynomial 110,[62, 541, 43],⟨areaIndex (0,5,8),false,(274017/1000000)⟩⟩, .regular ⟨.polynomial 111,[25, 541, 513],⟨areaIndex (0,5,9),true,(280407/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[1, 51, 7],⟨areaIndex (0,5,9),false,(233001/500000)⟩⟩, .regular ⟨.polynomial 41,[535, 9, 20],⟨areaIndex (1,3,4),true,(230659/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(230659/500000)⟩, ⟨areaIndex (0,5,9),false,(233001/500000)⟩, ⟨areaIndex (0,5,9),true,(280407/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(274017/1000000)⟩, ⟨areaIndex (3,7,9),false,(119417/250000)⟩, ⟨areaIndex (0,2,8),true,(239769/500000)⟩,
   ⟨areaIndex (0,2,3),true,(808401/1000000)⟩, ⟨areaIndex (0,1,8),true,(118159/250000)⟩, ⟨areaIndex (0,1,3),true,(94911/125000)⟩,
   ⟨areaIndex (5,8,9),true,(238649/1000000)⟩, ⟨areaIndex (1,4,8),true,(47677/200000)⟩, ⟨areaIndex (1,7,9),true,(53611/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 42,[536, 17, 520],⟨areaIndex (1,3,7),true,(387391/1000000)⟩⟩, .regular ⟨.polynomial 44,[45, 12, 517],⟨areaIndex (1,5,9),true,(506399/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[439, 529, 15],⟨areaIndex (2,3,7),false,(32341/62500)⟩⟩, .regular ⟨.polynomial 113,[29, 44, 52],⟨areaIndex (2,3,5),true,(415941/500000)⟩⟩,
   .regular ⟨.polynomial 93,[441, 33, 525],⟨areaIndex (2,3,9),true,(26361/250000)⟩⟩, .regular ⟨.polynomial 68,[31, 45, 525],⟨areaIndex (2,3,7),true,(441891/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[20, 533, 66],⟨areaIndex (2,4,5),true,(413127/1000000)⟩⟩, .support 50 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [9, 502] ⟨areaIndex (0,2,5),true,(8919/62500)⟩,
   .support 95 ⟨areaIndex (0,5,9), areaIndex (0,8,9), areaIndex (0,5,8), (1023/1000)⟩ [10, 61] ⟨areaIndex (0,5,8),true,(162369/1000000)⟩, .regular ⟨.polynomial 53,[36],⟨areaIndex (1,2,5),true,(196383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[525, 9, 22, 30, 525],⟨areaIndex (0,1,7),false,(127039/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[526, 10, 23, 31, 3, 1, 448],⟨areaIndex (2,5,7),false,(161359/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(161359/1000000)⟩, ⟨areaIndex (0,1,7),false,(127039/500000)⟩, ⟨areaIndex (1,2,5),true,(196383/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(162369/1000000)⟩, ⟨areaIndex (0,2,5),true,(8919/62500)⟩, ⟨areaIndex (2,4,5),true,(413127/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(441891/1000000)⟩, ⟨areaIndex (2,3,9),true,(26361/250000)⟩, ⟨areaIndex (2,3,5),true,(415941/500000)⟩,
   ⟨areaIndex (2,3,7),false,(32341/62500)⟩, ⟨areaIndex (1,5,9),true,(506399/1000000)⟩, ⟨areaIndex (1,3,7),true,(387391/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[527, 548, 30, 19, 18, 39],⟨areaIndex (2,3,8),true,(26799/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[528, 549, 31, 20, 562, 38],⟨areaIndex (3,8,9),true,(130573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,9, true⟩,[69, 31, 559, 34, 29, 67],⟨areaIndex (0,7,9),false,(148311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[70, 32, 560, 35, 563, 48, 63],⟨areaIndex (4,5,7),true,(42363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,3, true⟩,[528, 10, 28, 35, 531, 43],⟨areaIndex (1,3,7),false,(449697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[18, 533, 561, 45, 573, 7, 556],⟨areaIndex (1,2,7),true,(57461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[520, 31, 62, 17, 557, 13, 47],⟨areaIndex (2,7,9),true,(214169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,1, true⟩,[2, 539, 36, 555, 534, 8],⟨areaIndex (0,1,8),false,(109231/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[3, 540, 37, 556, 28, 32],⟨areaIndex (0,3,8),true,(3969/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,9, true⟩,[4, 541, 38, 557, 36, 528, 6],⟨areaIndex (0,8,9),false,(414843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,2,5, false⟩,[5, 542, 39, 558, 12, 459, 10],⟨areaIndex (2,5,8),false,(524611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,2,7, false⟩,[6, 543, 40, 559, 5, 20],⟨areaIndex (2,7,8),false,(17479/62500)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(17479/62500)⟩, ⟨areaIndex (2,5,8),false,(524611/1000000)⟩, ⟨areaIndex (0,8,9),false,(414843/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(3969/20000)⟩, ⟨areaIndex (0,1,8),false,(109231/200000)⟩, ⟨areaIndex (2,7,9),true,(214169/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(57461/500000)⟩, ⟨areaIndex (1,3,7),false,(449697/1000000)⟩, ⟨areaIndex (4,5,7),true,(42363/250000)⟩,
   ⟨areaIndex (0,7,9),false,(148311/1000000)⟩, ⟨areaIndex (3,8,9),true,(130573/1000000)⟩, ⟨areaIndex (2,3,8),true,(26799/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,3,4, false⟩,[7, 544, 41, 560, 24, 67],⟨areaIndex (3,4,8),true,(17139/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[8, 545, 42, 561, 563, 38],⟨areaIndex (3,5,8),true,(11649/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,7,9, true⟩,[9, 546, 43, 562, 37, 30],⟨areaIndex (7,8,9),false,(28083/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[521, 544, 13, 2, 565, 60, 25],⟨areaIndex (1,5,8),true,(256237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[522, 545, 14, 3, 24, 21, 57],⟨areaIndex (2,5,8),true,(48191/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[523, 546, 15, 4, 23, 43, 10],⟨areaIndex (2,7,8),true,(56139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[524, 547, 16, 5, 43, 14, 546],⟨areaIndex (5,7,8),true,(37821/250000)⟩⟩, .regular ⟨.polynomial 114,[36, 10, 18],⟨areaIndex (0,2,3),true,(811983/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[51, 577, 2],⟨areaIndex (0,2,8),true,(243199/500000)⟩⟩, .regular ⟨.polynomial 115,[569, 5, 7],⟨areaIndex (1,3,5),true,(419227/500000)⟩⟩,
   .regular ⟨.polynomial 70,[21, 5, 8],⟨areaIndex (2,3,5),true,(169777/200000)⟩⟩, .regular ⟨.polynomial 70,[472, 22, 6],⟨areaIndex (3,5,8),false,(58219/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(58219/200000)⟩, ⟨areaIndex (2,3,5),true,(169777/200000)⟩, ⟨areaIndex (1,3,5),true,(419227/500000)⟩,
   ⟨areaIndex (0,2,8),true,(243199/500000)⟩, ⟨areaIndex (0,2,3),true,(811983/1000000)⟩, ⟨areaIndex (5,7,8),true,(37821/250000)⟩,
   ⟨areaIndex (2,7,8),true,(56139/250000)⟩, ⟨areaIndex (2,5,8),true,(48191/100000)⟩, ⟨areaIndex (1,5,8),true,(256237/500000)⟩,
   ⟨areaIndex (7,8,9),false,(28083/125000)⟩, ⟨areaIndex (3,5,8),true,(11649/50000)⟩, ⟨areaIndex (3,4,8),true,(17139/125000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 96,[592, 31, 4, 575, 545],⟨areaIndex (1,2,3),true,(20229/100000)⟩⟩, .regular ⟨.polynomial 4,[5, 573, 16, 0, 552],⟨areaIndex (2,3,8),true,(68699/500000)⟩⟩,
   .regular ⟨.polynomial 14,[28, 51, 4, 565, 475],⟨areaIndex (1,5,7),true,(150179/1000000)⟩⟩, .regular ⟨.polynomial 97,[584, 50, 583, 56, 12],⟨areaIndex (0,1,7),true,(194327/1000000)⟩⟩,
   .regular ⟨.polynomial 116,[585, 21, 584, 10, 13],⟨areaIndex (0,2,7),true,(18161/100000)⟩⟩, .regular ⟨.polynomial 117,[586, 557, 585, 10, 14],⟨areaIndex (0,5,7),true,(101121/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[9, 562, 587, 4, 18],⟨areaIndex (0,3,8),true,(103719/500000)⟩⟩, .regular ⟨.polynomial 78,[579, 12, 15, 563, 7],⟨areaIndex (1,7,8),true,(212059/1000000)⟩⟩,
   .regular ⟨.polynomial 118,[6, 13, 15, 564, 8],⟨areaIndex (2,7,8),true,(28171/125000)⟩⟩, .regular ⟨.polynomial 99,[11, 590, 6, 2, 44, 36, 25],⟨areaIndex (3,5,7),true,(157491/500000)⟩⟩,
   .regular ⟨.polynomial 27,[566, 38, 591, 11, 3, 573, 23],⟨areaIndex (0,3,7),true,(53139/250000)⟩⟩, .regular ⟨.polynomial 67,[562, 4, 583],⟨areaIndex (0,1,8),false,(270671/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(270671/500000)⟩, ⟨areaIndex (0,3,7),true,(53139/250000)⟩, ⟨areaIndex (3,5,7),true,(157491/500000)⟩,
   ⟨areaIndex (2,7,8),true,(28171/125000)⟩, ⟨areaIndex (1,7,8),true,(212059/1000000)⟩, ⟨areaIndex (0,3,8),true,(103719/500000)⟩,
   ⟨areaIndex (0,5,7),true,(101121/1000000)⟩, ⟨areaIndex (0,2,7),true,(18161/100000)⟩, ⟨areaIndex (0,1,7),true,(194327/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(150179/1000000)⟩, ⟨areaIndex (2,3,8),true,(68699/500000)⟩, ⟨areaIndex (1,2,3),true,(20229/100000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 111,[6, 592, 564],⟨areaIndex (0,5,9),true,(287121/1000000)⟩⟩, .regular ⟨.polynomial 119,[48, 10, 3],⟨areaIndex (1,3,5),true,(106569/125000)⟩⟩,
   .regular ⟨.polynomial 42,[586, 6, 570],⟨areaIndex (1,3,7),true,(398059/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 7, 20],⟨areaIndex (1,5,8),true,(256761/500000)⟩⟩,
   .regular ⟨.polynomial 68,[14, 7, 572],⟨areaIndex (2,3,7),true,(227883/500000)⟩⟩, .support 50 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [4, 548] ⟨areaIndex (0,2,5),true,(146121/1000000)⟩,
   .support 95 ⟨areaIndex (0,5,9), areaIndex (0,8,9), areaIndex (0,5,8), (1023/1000)⟩ [5, 32] ⟨areaIndex (0,5,8),true,(2667/15625)⟩, .regular ⟨.polynomial 53,[18],⟨areaIndex (1,2,5),true,(20229/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[571, 5, 9, 16, 2, 0, 493],⟨areaIndex (2,5,7),false,(64449/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[9, 13, 602, 17, 2, 5],⟨areaIndex (5,7,8),true,(155083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,3, true⟩,[570, 5, 11, 17, 573, 21],⟨areaIndex (1,3,7),false,(422017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,2,3, false⟩,[0, 579, 15, 595, 22, 6],⟨areaIndex (2,3,8),true,(29003/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(29003/200000)⟩, ⟨areaIndex (1,3,7),false,(422017/1000000)⟩, ⟨areaIndex (5,7,8),true,(155083/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(64449/500000)⟩, ⟨areaIndex (1,2,5),true,(20229/100000)⟩, ⟨areaIndex (0,5,8),true,(2667/15625)⟩,
   ⟨areaIndex (0,2,5),true,(146121/1000000)⟩, ⟨areaIndex (2,3,7),true,(227883/500000)⟩, ⟨areaIndex (1,5,8),true,(256761/500000)⟩,
   ⟨areaIndex (1,3,7),true,(398059/1000000)⟩, ⟨areaIndex (1,3,5),true,(106569/125000)⟩, ⟨areaIndex (0,5,9),true,(287121/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,2,5, false⟩,[1, 580, 16, 596, 4, 497, 3],⟨areaIndex (2,5,8),false,(19643/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[2, 581, 17, 597, 11, 15],⟨areaIndex (3,5,8),true,(257289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[499, 0, 33, 2, 499],⟨areaIndex (3,5,8),false,(11203/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, false⟩,[2, 5, 18, 590, 3, 0],⟨areaIndex (3,7,8),false,(9279/100000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(9279/100000)⟩, ⟨areaIndex (3,5,8),false,(11203/40000)⟩, ⟨areaIndex (3,5,8),true,(257289/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(19643/40000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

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
  exact false_of_endpoints (l := 584) (u := 0)
    (index := areaIndex (3,7,8)) (low := (93/1000))
    (high := (9279/100000)) hb47
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmmpmpStage0
