module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((185353/1000000),(305431/500000)), ((122739/1000000),(11197/40000)), ((112061/200000),(440721/500000)), ((816963/1000000),(907/1000)), ((122739/1000000),(11197/40000)), ((816963/1000000),(471001/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((449333/1000000),(145911/200000)), ((29069/125000),(16003/31250)), ((535721/1000000),(789699/1000000)), ((236089/500000),(375861/500000)), ((149261/200000),(1)), ((4903/40000),(212539/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (5,8,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(346861223167/500000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,8),false,(318641600999/500000000000)⟩,
   ⟨areaIndex (2,3,4),false,(418283681/500000000)⟩, ⟨areaIndex (1,4,5),false,(11197/40000)⟩, ⟨areaIndex (1,3,9),false,(27525818397/40000000000)⟩,
   ⟨areaIndex (1,3,5),false,(468852944761/500000000000)⟩, ⟨areaIndex (1,3,4),false,(877261/1000000)⟩, ⟨areaIndex (1,2,4),false,(758703/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(688143621/1000000000)⟩, ⟨areaIndex (0,3,9),false,(31377/40000)⟩, ⟨areaIndex (0,2,8),false,(129118900569/200000000000)⟩,
   ⟨areaIndex (0,2,3),false,(217972617749/250000000000)⟩, ⟨areaIndex (0,1,4),false,(11197/40000)⟩, ⟨areaIndex (0,1,3),false,(13875168593/20000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(37029238217/250000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(816963/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(122739/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(816963/1000000)⟩, ⟨areaIndex (1,3,4),true,(28803/40000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(11453004297/50000000000)⟩, ⟨areaIndex (1,2,4),true,(14019/50000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(46743746257/250000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(6124831407/20000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(73253139527/250000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(24151347803/200000000000)⟩,
   ⟨areaIndex (0,1,8),true,(33625527047/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(122739/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (346861223167/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (318641600999/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (418283681/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (11197/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (27525818397/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (468852944761/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (877261/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (758703/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (688143621/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (31377/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (129118900569/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (217972617749/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (11197/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (13875168593/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (37029238217/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (816963/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (122739/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (816963/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (28803/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (11453004297/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (14019/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (46743746257/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (6124831407/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (73253139527/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (24151347803/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (33625527047/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (122739/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,4,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 9 2 3 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 2 4 5 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 3 2 4 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 2 5 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 4 0 1 3 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 7 1 3 4 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 8 0 3 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 9 0 3 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 8 0 2 3 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,1,3,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,2,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,3,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,2,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,2,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,3,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,4,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (1,2,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,2,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,3,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 3 0 2 7 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,2,3,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,2,3) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,2,8) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 2 5 0 1 3 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 5 1 3 7 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (3,5,7) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,3,5,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 1 5 0 2 3 4

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (3,4,7) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 4 8 1 2 3 5

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,3,4,7)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (3,5,7,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 19],⟨areaIndex (7,8,9),false,(7383/40000)⟩⟩, .regular ⟨.polynomial 1,[55, 48, 36],⟨areaIndex (0,1,3),true,(160251/500000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 49, 20],⟨areaIndex (0,8,9),false,(23937/40000)⟩⟩, .regular ⟨.polynomial 3,[47, 46, 19],⟨areaIndex (0,4,9),true,(186487/500000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 49, 59, 53, 17],⟨areaIndex (0,3,5),true,(6507/31250)⟩⟩, .regular ⟨.polynomial 5,[57, 48, 55, 53, 15],⟨areaIndex (0,2,7),true,(115357/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 29, 0, 35, 17],⟨areaIndex (2,3,7),true,(11659/100000)⟩⟩, .regular ⟨.polynomial 7,[37, 33, 0, 34, 10],⟨areaIndex (2,5,7),true,(111463/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 31, 37, 0, 10],⟨areaIndex (2,3,7),true,(135487/1000000)⟩⟩, .regular ⟨.polynomial 9,[58, 44, 56, 47, 23],⟨areaIndex (3,4,8),true,(6879/50000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 45, 57, 47, 24],⟨areaIndex (3,5,8),true,(34357/250000)⟩⟩, .regular ⟨.polynomial 11,[41, 30, 2, 0, 11],⟨areaIndex (2,3,8),true,(136361/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(136361/1000000)⟩, ⟨areaIndex (3,5,8),true,(34357/250000)⟩, ⟨areaIndex (3,4,8),true,(6879/50000)⟩,
   ⟨areaIndex (2,3,7),true,(135487/1000000)⟩, ⟨areaIndex (2,5,7),true,(111463/1000000)⟩, ⟨areaIndex (2,3,7),true,(11659/100000)⟩,
   ⟨areaIndex (0,2,7),true,(115357/1000000)⟩, ⟨areaIndex (0,3,5),true,(6507/31250)⟩, ⟨areaIndex (0,4,9),true,(186487/500000)⟩,
   ⟨areaIndex (0,8,9),false,(23937/40000)⟩, ⟨areaIndex (0,1,3),true,(160251/500000)⟩, ⟨areaIndex (7,8,9),false,(7383/40000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[67, 42, 7, 52, 18],⟨areaIndex (0,2,5),true,(131889/1000000)⟩⟩, .regular ⟨.polynomial 13,[68, 33, 58, 50, 17],⟨areaIndex (0,3,5),true,(151159/500000)⟩⟩,
   .regular ⟨.polynomial 14,[47, 36, 46, 37, 13],⟨areaIndex (1,2,7),true,(46859/500000)⟩⟩, .regular ⟨.polynomial 15,[68, 43, 61, 54, 20],⟨areaIndex (0,2,9),true,(11011/100000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 0, 39, 62, 4, 59, 13],⟨areaIndex (2,3,7),true,(36539/250000)⟩⟩, .regular ⟨.polynomial 17,[44, 52, 34, 59, 42, 54, 24],⟨areaIndex (2,5,8),true,(152551/500000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 53, 41, 56, 43, 54, 27],⟨areaIndex (4,7,8),true,(147589/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 54, 42, 56, 1, 55, 28],⟨areaIndex (5,7,8),true,(83353/500000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 45, 55, 71, 67, 61, 23],⟨areaIndex (0,1,8),true,(21329/125000)⟩⟩, .regular ⟨.polynomial 21,[41, 6, 55, 4, 58, 47, 28],⟨areaIndex (2,5,7),true,(116991/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[70, 43, 65, 10, 68, 45, 33],⟨areaIndex (3,7,9),true,(159807/1000000)⟩⟩, .regular ⟨.polynomial 23,[71, 38, 42, 19, 70, 39, 24],⟨areaIndex (0,7,8),true,(9983/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(9983/100000)⟩, ⟨areaIndex (3,7,9),true,(159807/1000000)⟩, ⟨areaIndex (2,5,7),true,(116991/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(21329/125000)⟩, ⟨areaIndex (5,7,8),true,(83353/500000)⟩, ⟨areaIndex (4,7,8),true,(147589/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(152551/500000)⟩, ⟨areaIndex (2,3,7),true,(36539/250000)⟩, ⟨areaIndex (0,2,9),true,(11011/100000)⟩,
   ⟨areaIndex (1,2,7),true,(46859/500000)⟩, ⟨areaIndex (0,3,5),true,(151159/500000)⟩, ⟨areaIndex (0,2,5),true,(131889/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[52, 0, 70, 47, 8, 43, 36],⟨areaIndex (7,8,9),true,(48209/500000)⟩⟩, .regular ⟨.polynomial 25,[4, 72, 60],⟨areaIndex (0,1,3),true,(44579/125000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 2, 49],⟨areaIndex (0,2,8),true,(308187/1000000)⟩⟩, .regular ⟨.polynomial 27,[74, 3, 46],⟨areaIndex (0,3,7),true,(28583/100000)⟩⟩,
   .regular ⟨.polynomial 28,[38, 71, 5],⟨areaIndex (0,3,7),false,(265809/500000)⟩⟩, .regular ⟨.polynomial 29,[5, 72, 4],⟨areaIndex (0,8,9),true,(9039/31250)⟩⟩,
   .regular ⟨.polynomial 30,[15, 66, 13],⟨areaIndex (1,2,3),true,(166437/500000)⟩⟩, .regular ⟨.polynomial 31,[16, 64, 54],⟨areaIndex (1,2,8),true,(139859/500000)⟩⟩,
   .regular ⟨.polynomial 32,[68, 64, 9],⟨areaIndex (1,3,9),true,(345807/1000000)⟩⟩, .regular ⟨.polynomial 33,[59, 56, 14],⟨areaIndex (2,4,8),true,(333589/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 57, 14],⟨areaIndex (2,5,8),true,(376697/1000000)⟩⟩, .regular ⟨.polynomial 35,[25, 54, 16],⟨areaIndex (3,4,7),true,(378169/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(378169/1000000)⟩, ⟨areaIndex (2,5,8),true,(376697/1000000)⟩, ⟨areaIndex (2,4,8),true,(333589/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(345807/1000000)⟩, ⟨areaIndex (1,2,8),true,(139859/500000)⟩, ⟨areaIndex (1,2,3),true,(166437/500000)⟩,
   ⟨areaIndex (0,8,9),true,(9039/31250)⟩, ⟨areaIndex (0,3,7),false,(265809/500000)⟩, ⟨areaIndex (0,3,7),true,(28583/100000)⟩,
   ⟨areaIndex (0,2,8),true,(308187/1000000)⟩, ⟨areaIndex (0,1,3),true,(44579/125000)⟩, ⟨areaIndex (7,8,9),true,(48209/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(166437/500000)⟩⟩, .regular ⟨.polynomial 37,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 38,[69],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[53, 74, 86, 18, 96, 51],⟨areaIndex (0,2,8),false,(312833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[54, 75, 87, 19, 92, 9],⟨areaIndex (2,3,8),true,(68827/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[55, 76, 88, 20, 28, 4, 3],⟨areaIndex (2,5,8),false,(601527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[56, 77, 89, 21, 28, 79],⟨areaIndex (3,5,8),true,(75021/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[57, 78, 90, 22, 89, 10],⟨areaIndex (3,8,9),true,(34847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[56, 3, 91, 17, 89, 71, 64],⟨areaIndex (4,5,8),true,(98879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 68, 21, 39, 91, 73, 1],⟨areaIndex (3,7,9),true,(95443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[17, 65, 22, 93, 98, 29],⟨areaIndex (2,3,8),true,(73487/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[18, 66, 23, 94, 93, 1],⟨areaIndex (3,8,9),true,(154799/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(154799/1000000)⟩, ⟨areaIndex (2,3,8),true,(73487/500000)⟩, ⟨areaIndex (3,7,9),true,(95443/500000)⟩,
   ⟨areaIndex (4,5,8),true,(98879/1000000)⟩, ⟨areaIndex (3,8,9),true,(34847/250000)⟩, ⟨areaIndex (3,5,8),true,(75021/500000)⟩,
   ⟨areaIndex (2,5,8),false,(601527/1000000)⟩, ⟨areaIndex (2,3,8),true,(68827/500000)⟩, ⟨areaIndex (0,2,8),false,(312833/500000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(166437/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[58, 2, 91, 20, 58],⟨areaIndex (0,3,7),false,(500539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[59, 1, 19, 96, 59],⟨areaIndex (0,8,9),false,(268313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 25, 93, 26, 107, 18, 89],⟨areaIndex (1,2,7),true,(125359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[54, 15, 77, 34, 13, 71],⟨areaIndex (3,5,7),false,(631461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[55, 42, 18, 5, 109, 26, 108],⟨areaIndex (0,1,8),true,(4067/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[11, 33, 76, 31, 83, 6],⟨areaIndex (2,3,7),true,(38723/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 34, 73, 11, 84, 0],⟨areaIndex (2,3,8),true,(39281/250000)⟩⟩, .regular ⟨.polynomial 0,[74, 30],⟨areaIndex (0,3,9),true,(174067/250000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 103, 91],⟨areaIndex (0,1,3),true,(7787/20000)⟩⟩, .regular ⟨.polynomial 39,[6, 93, 3],⟨areaIndex (1,2,3),true,(373251/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 91, 81],⟨areaIndex (1,2,8),true,(311359/1000000)⟩⟩, .regular ⟨.polynomial 41,[21, 4, 16],⟨areaIndex (2,5,8),false,(299917/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(299917/500000)⟩, ⟨areaIndex (1,2,8),true,(311359/1000000)⟩, ⟨areaIndex (1,2,3),true,(373251/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(7787/20000)⟩, ⟨areaIndex (0,3,9),true,(174067/250000)⟩, ⟨areaIndex (2,3,8),true,(39281/250000)⟩,
   ⟨areaIndex (2,3,7),true,(38723/250000)⟩, ⟨areaIndex (0,1,8),true,(4067/20000)⟩, ⟨areaIndex (3,5,7),false,(631461/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(125359/1000000)⟩, ⟨areaIndex (0,8,9),false,(268313/500000)⟩, ⟨areaIndex (0,3,7),false,(500539/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[117, 4, 3, 44, 72],⟨areaIndex (0,1,9),true,(123437/1000000)⟩⟩, .regular ⟨.polynomial 43,[113, 87, 112, 7, 64],⟨areaIndex (0,2,7),true,(65701/500000)⟩⟩,
   .regular ⟨.polynomial 44,[114, 28, 113, 7, 65],⟨areaIndex (0,2,8),true,(82943/250000)⟩⟩, .regular ⟨.polynomial 45,[5, 90, 26, 94, 25],⟨areaIndex (1,2,4),true,(63131/200000)⟩⟩,
   .regular ⟨.polynomial 7,[94, 90, 10, 91, 67],⟨areaIndex (2,5,7),true,(29561/250000)⟩⟩, .regular ⟨.polynomial 8,[95, 88, 10, 0, 5],⟨areaIndex (2,3,7),true,(157637/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[118, 85, 113, 0, 17],⟨areaIndex (2,3,8),true,(158233/1000000)⟩⟩, .regular ⟨.polynomial 47,[114, 21, 11, 86, 18],⟨areaIndex (3,8,9),true,(5151/31250)⟩⟩,
   .regular ⟨.polynomial 12,[123, 98, 54, 31, 74],⟨areaIndex (0,2,5),true,(23543/125000)⟩⟩, .regular ⟨.polynomial 48,[0, 89, 114, 99, 30],⟨areaIndex (0,3,5),true,(152767/500000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 98, 14, 109, 75],⟨areaIndex (0,2,9),true,(110779/1000000)⟩⟩, .regular ⟨.polynomial 16,[90, 0, 94, 15, 4, 114, 21],⟨areaIndex (2,3,7),true,(167287/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(167287/1000000)⟩, ⟨areaIndex (0,2,9),true,(110779/1000000)⟩, ⟨areaIndex (0,3,5),true,(152767/500000)⟩,
   ⟨areaIndex (0,2,5),true,(23543/125000)⟩, ⟨areaIndex (3,8,9),true,(5151/31250)⟩, ⟨areaIndex (2,3,8),true,(158233/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(157637/1000000)⟩, ⟨areaIndex (2,5,7),true,(29561/250000)⟩, ⟨areaIndex (1,2,4),true,(63131/200000)⟩,
   ⟨areaIndex (0,2,8),true,(82943/250000)⟩, ⟨areaIndex (0,2,7),true,(65701/500000)⟩, ⟨areaIndex (0,1,9),true,(123437/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[10, 107, 95, 15, 9, 108, 81],⟨areaIndex (0,7,8),true,(23043/200000)⟩⟩, .regular ⟨.polynomial 18,[99, 108, 96, 111, 39, 109, 82],⟨areaIndex (4,7,8),true,(154967/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 109, 97, 111, 39, 110, 83],⟨areaIndex (5,7,8),true,(88649/500000)⟩⟩, .regular ⟨.polynomial 20,[18, 41, 110, 126, 122, 11, 78],⟨areaIndex (0,1,8),true,(222921/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[96, 25, 110, 4, 113, 102, 83],⟨areaIndex (2,5,7),true,(61651/500000)⟩⟩, .regular ⟨.polynomial 24,[105, 4, 21, 100, 6, 96, 89],⟨areaIndex (7,8,9),true,(24593/250000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 125, 113],⟨areaIndex (0,1,3),true,(408921/1000000)⟩⟩, .regular ⟨.polynomial 50,[91, 126, 12],⟨areaIndex (0,2,8),false,(310329/500000)⟩⟩,
   .regular ⟨.polynomial 27,[127, 7, 99],⟨areaIndex (0,3,7),true,(60243/200000)⟩⟩, .regular ⟨.polynomial 29,[8, 124, 3],⟨areaIndex (0,8,9),true,(306587/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[31, 118, 10],⟨areaIndex (1,2,3),true,(192823/500000)⟩⟩, .regular ⟨.polynomial 33,[109, 106, 9],⟨areaIndex (2,4,8),true,(340967/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(340967/1000000)⟩, ⟨areaIndex (1,2,3),true,(192823/500000)⟩, ⟨areaIndex (0,8,9),true,(306587/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(60243/200000)⟩, ⟨areaIndex (0,2,8),false,(310329/500000)⟩, ⟨areaIndex (0,1,3),true,(408921/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(24593/250000)⟩, ⟨areaIndex (2,5,7),true,(61651/500000)⟩, ⟨areaIndex (0,1,8),true,(222921/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(88649/500000)⟩, ⟨areaIndex (4,7,8),true,(154967/1000000)⟩, ⟨areaIndex (0,7,8),true,(23043/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 34,[7, 107, 9],⟨areaIndex (2,5,8),true,(246/625)⟩⟩, .regular ⟨.polynomial 35,[75, 104, 11],⟨areaIndex (3,4,7),true,(385547/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3],⟨areaIndex (1,2,5),true,(192823/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[101, 122, 134, 11, 17, 124],⟨areaIndex (3,5,8),true,(150473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[8, 111, 15, 26, 32, 116, 20],⟨areaIndex (3,7,9),true,(99301/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[40, 108, 16, 136, 141, 17],⟨areaIndex (2,3,8),true,(80013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[41, 109, 17, 137, 34, 1],⟨areaIndex (3,8,9),true,(83133/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[101, 2, 134, 10, 101],⟨areaIndex (0,3,7),false,(492823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[102, 1, 10, 139, 102],⟨areaIndex (0,8,9),false,(525159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 15, 136, 20, 150, 34, 132],⟨areaIndex (1,2,7),true,(131669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[97, 8, 120, 22, 146, 145],⟨areaIndex (0,2,7),true,(2121/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[98, 9, 121, 23, 57, 115],⟨areaIndex (3,5,7),false,(303101/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(303101/500000)⟩, ⟨areaIndex (0,2,7),true,(2121/15625)⟩, ⟨areaIndex (1,2,7),true,(131669/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(525159/1000000)⟩, ⟨areaIndex (0,3,7),false,(492823/1000000)⟩, ⟨areaIndex (3,8,9),true,(83133/500000)⟩,
   ⟨areaIndex (2,3,8),true,(80013/500000)⟩, ⟨areaIndex (3,7,9),true,(99301/500000)⟩, ⟨areaIndex (3,5,8),true,(150473/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(192823/500000)⟩, ⟨areaIndex (3,4,7),true,(385547/1000000)⟩, ⟨areaIndex (2,5,8),true,(246/625)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[58, 8, 11, 6, 153, 17, 151],⟨areaIndex (0,1,8),true,(14381/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 22, 116, 9, 127, 25],⟨areaIndex (2,3,8),true,(83429/500000)⟩⟩,
   .regular ⟨.polynomial 0,[117, 20],⟨areaIndex (0,3,9),true,(349111/500000)⟩⟩, .regular ⟨.polynomial 1,[2, 146, 134],⟨areaIndex (0,1,3),true,(13003/31250)⟩⟩,
   .regular ⟨.polynomial 51,[112, 147, 2],⟨areaIndex (0,2,8),false,(612033/1000000)⟩⟩, .regular ⟨.polynomial 52,[6, 28, 124],⟨areaIndex (0,2,8),true,(343959/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 138, 30],⟨areaIndex (1,2,3),true,(97989/250000)⟩⟩, .regular ⟨.polynomial 40,[9, 136, 126],⟨areaIndex (1,2,8),true,(317669/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[161, 5, 4, 33, 116],⟨areaIndex (0,1,9),true,(127343/1000000)⟩⟩, .regular ⟨.polynomial 45,[2, 132, 18, 136, 67],⟨areaIndex (1,2,4),true,(22443/62500)⟩⟩,
   .regular ⟨.polynomial 47,[153, 17, 7, 125, 14],⟨areaIndex (3,8,9),true,(84619/500000)⟩⟩, .regular ⟨.polynomial 12,[162, 137, 37, 20, 113],⟨areaIndex (0,2,5),true,(5167/25000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(5167/25000)⟩, ⟨areaIndex (3,8,9),true,(84619/500000)⟩, ⟨areaIndex (1,2,4),true,(22443/62500)⟩,
   ⟨areaIndex (0,1,9),true,(127343/1000000)⟩, ⟨areaIndex (1,2,8),true,(317669/1000000)⟩, ⟨areaIndex (1,2,3),true,(97989/250000)⟩,
   ⟨areaIndex (0,2,8),true,(343959/1000000)⟩, ⟨areaIndex (0,2,8),false,(612033/1000000)⟩, ⟨areaIndex (0,1,3),true,(13003/31250)⟩,
   ⟨areaIndex (0,3,9),true,(349111/500000)⟩, ⟨areaIndex (2,3,8),true,(83429/500000)⟩, ⟨areaIndex (0,1,8),true,(14381/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 48,[0, 128, 153, 138, 69],⟨areaIndex (0,3,5),true,(311107/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 137, 10, 148, 114],⟨areaIndex (0,2,9),true,(111571/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[129, 0, 133, 11, 12, 153, 17],⟨areaIndex (2,3,7),true,(86477/500000)⟩⟩, .regular ⟨.polynomial 49,[16, 146, 134, 11, 9, 147, 120],⟨areaIndex (0,7,8),true,(121063/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[138, 147, 135, 150, 28, 148, 121],⟨areaIndex (4,7,8),true,(38991/250000)⟩⟩, .regular ⟨.polynomial 19,[36, 148, 136, 150, 28, 149, 122],⟨areaIndex (5,7,8),true,(90133/500000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 30, 149, 165, 161, 8, 117],⟨areaIndex (0,1,8),true,(60521/250000)⟩⟩, .regular ⟨.polynomial 21,[135, 21, 149, 4, 152, 141, 122],⟨areaIndex (2,5,7),true,(31191/250000)⟩⟩,
   .regular ⟨.polynomial 24,[144, 4, 17, 139, 6, 135, 128],⟨areaIndex (7,8,9),true,(99289/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 164, 152],⟨areaIndex (0,1,3),true,(107021/250000)⟩⟩,
   .regular ⟨.polynomial 27,[165, 6, 137],⟨areaIndex (0,3,7),true,(307063/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 162, 2],⟨areaIndex (0,8,9),true,(39169/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(39169/125000)⟩, ⟨areaIndex (0,3,7),true,(307063/1000000)⟩, ⟨areaIndex (0,1,3),true,(107021/250000)⟩,
   ⟨areaIndex (7,8,9),true,(99289/1000000)⟩, ⟨areaIndex (2,5,7),true,(31191/250000)⟩, ⟨areaIndex (0,1,8),true,(60521/250000)⟩,
   ⟨areaIndex (5,7,8),true,(90133/500000)⟩, ⟨areaIndex (4,7,8),true,(38991/250000)⟩, ⟨areaIndex (0,7,8),true,(121063/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(86477/500000)⟩, ⟨areaIndex (0,2,9),true,(111571/1000000)⟩, ⟨areaIndex (0,3,5),true,(311107/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 30,[26, 156, 9],⟨areaIndex (1,2,3),true,(397623/1000000)⟩⟩, .regular ⟨.polynomial 33,[147, 144, 8],⟨areaIndex (2,4,8),true,(85491/250000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 145, 8],⟨areaIndex (2,5,8),true,(39803/100000)⟩⟩, .regular ⟨.polynomial 35,[113, 142, 10],⟨areaIndex (3,4,7),true,(24159/62500)⟩⟩,
   .regular ⟨.polynomial 36,[3],⟨areaIndex (1,2,5),true,(397623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[139, 160, 172, 10, 16, 162],⟨areaIndex (3,5,8),true,(7561/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[25, 149, 14, 31, 27, 154, 19],⟨areaIndex (3,7,9),true,(100937/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[35, 146, 15, 174, 28, 0],⟨areaIndex (3,8,9),true,(33971/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[138, 1, 171, 9, 138],⟨areaIndex (0,3,7),false,(489551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[139, 1, 9, 176, 139],⟨areaIndex (0,8,9),false,(52157/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 13, 173, 18, 187, 26, 169],⟨areaIndex (1,2,7),true,(6653/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[134, 7, 157, 20, 183, 182],⟨areaIndex (0,2,7),true,(137729/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(137729/1000000)⟩, ⟨areaIndex (1,2,7),true,(6653/50000)⟩, ⟨areaIndex (0,8,9),false,(52157/100000)⟩,
   ⟨areaIndex (0,3,7),false,(489551/1000000)⟩, ⟨areaIndex (3,8,9),true,(33971/200000)⟩, ⟨areaIndex (3,7,9),true,(100937/500000)⟩,
   ⟨areaIndex (3,5,8),true,(7561/50000)⟩, ⟨areaIndex (1,2,5),true,(397623/1000000)⟩, ⟨areaIndex (3,4,7),true,(24159/62500)⟩,
   ⟨areaIndex (2,5,8),true,(39803/100000)⟩, ⟨areaIndex (2,4,8),true,(85491/250000)⟩, ⟨areaIndex (1,2,3),true,(397623/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[135, 8, 158, 21, 94, 152],⟨areaIndex (3,5,7),false,(149857/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[0, 19, 152, 7, 163, 22],⟨areaIndex (2,3,8),true,(170381/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[153, 17],⟨areaIndex (0,3,9),true,(699139/1000000)⟩⟩, .regular ⟨.polynomial 51,[147, 182, 1],⟨areaIndex (0,2,8),false,(60851/100000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 24, 159],⟨areaIndex (0,2,8),true,(21987/62500)⟩⟩, .regular ⟨.polynomial 42,[194, 2, 19, 27, 149],⟨areaIndex (0,1,9),true,(129353/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[190, 158, 29, 169, 100],⟨areaIndex (0,3,4),true,(154603/500000)⟩⟩, .regular ⟨.polynomial 47,[186, 12, 4, 158, 10],⟨areaIndex (3,8,9),true,(34233/200000)⟩⟩,
   .regular ⟨.polynomial 12,[195, 170, 31, 15, 146],⟨areaIndex (0,2,5),true,(106473/500000)⟩⟩, .regular ⟨.polynomial 48,[0, 161, 186, 171, 102],⟨areaIndex (0,3,5),true,(313011/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 170, 7, 181, 147],⟨areaIndex (0,2,9),true,(111967/1000000)⟩⟩, .regular ⟨.polynomial 16,[162, 0, 166, 8, 9, 186, 13],⟨areaIndex (2,3,7),true,(87503/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(87503/500000)⟩, ⟨areaIndex (0,2,9),true,(111967/1000000)⟩, ⟨areaIndex (0,3,5),true,(313011/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(106473/500000)⟩, ⟨areaIndex (3,8,9),true,(34233/200000)⟩, ⟨areaIndex (0,3,4),true,(154603/500000)⟩,
   ⟨areaIndex (0,1,9),true,(129353/1000000)⟩, ⟨areaIndex (0,2,8),true,(21987/62500)⟩, ⟨areaIndex (0,2,8),false,(60851/100000)⟩,
   ⟨areaIndex (0,3,9),true,(699139/1000000)⟩, ⟨areaIndex (2,3,8),true,(170381/1000000)⟩, ⟨areaIndex (3,5,7),false,(149857/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 49,[12, 179, 167, 26, 7, 180, 153],⟨areaIndex (0,7,8),true,(12401/100000)⟩⟩, .regular ⟨.polynomial 18,[171, 180, 168, 183, 23, 181, 154],⟨areaIndex (4,7,8),true,(156099/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[30, 181, 169, 183, 23, 182, 155],⟨areaIndex (5,7,8),true,(181063/1000000)⟩⟩, .regular ⟨.polynomial 54,[29, 24, 182, 6, 194, 22, 109],⟨areaIndex (0,1,8),true,(125233/500000)⟩⟩,
   .regular ⟨.polynomial 55,[184, 25, 167, 23, 183, 32, 110],⟨areaIndex (1,7,8),true,(151/1600)⟩⟩, .regular ⟨.polynomial 21,[169, 18, 183, 5, 186, 175, 156],⟨areaIndex (2,5,7),true,(125199/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[178, 5, 15, 173, 7, 169, 162],⟨areaIndex (7,8,9),true,(99743/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 198, 186],⟨areaIndex (0,1,3),true,(218233/500000)⟩⟩,
   .regular ⟨.polynomial 27,[199, 7, 171],⟨areaIndex (0,3,7),true,(31001/100000)⟩⟩, .regular ⟨.polynomial 29,[8, 196, 2],⟨areaIndex (0,8,9),true,(316753/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 190, 10],⟨areaIndex (1,2,3),true,(200533/500000)⟩⟩, .regular ⟨.polynomial 31,[24, 6, 178],⟨areaIndex (1,2,8),true,(64087/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(64087/200000)⟩, ⟨areaIndex (1,2,3),true,(200533/500000)⟩, ⟨areaIndex (0,8,9),true,(316753/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(31001/100000)⟩, ⟨areaIndex (0,1,3),true,(218233/500000)⟩, ⟨areaIndex (7,8,9),true,(99743/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(125199/1000000)⟩, ⟨areaIndex (1,7,8),true,(151/1600)⟩, ⟨areaIndex (0,1,8),true,(125233/500000)⟩,
   ⟨areaIndex (5,7,8),true,(181063/1000000)⟩, ⟨areaIndex (4,7,8),true,(156099/1000000)⟩, ⟨areaIndex (0,7,8),true,(12401/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[182, 179, 10],⟨areaIndex (2,4,8),true,(342099/1000000)⟩⟩, .regular ⟨.polynomial 34,[7, 180, 10],⟨areaIndex (2,5,8),true,(199631/500000)⟩⟩,
   .regular ⟨.polynomial 35,[148, 177, 12],⟨areaIndex (3,4,7),true,(386679/1000000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (1,2,5),true,(200533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[174, 195, 207, 12, 21, 198],⟨areaIndex (3,4,8),true,(137977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[175, 196, 208, 13, 19, 198],⟨areaIndex (3,5,8),true,(6059/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[26, 185, 17, 30, 27, 190, 22],⟨areaIndex (3,7,9),true,(203329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[34, 182, 18, 210, 28, 0],⟨areaIndex (3,8,9),true,(171441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[174, 1, 207, 11, 174],⟨areaIndex (0,3,7),false,(15253/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[175, 1, 11, 212, 175],⟨areaIndex (0,8,9),false,(32499/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 15, 209, 21, 223, 10, 205],⟨areaIndex (1,2,7),true,(133677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[170, 8, 193, 23, 219, 218],⟨areaIndex (0,2,7),true,(138447/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(138447/1000000)⟩, ⟨areaIndex (1,2,7),true,(133677/1000000)⟩, ⟨areaIndex (0,8,9),false,(32499/62500)⟩,
   ⟨areaIndex (0,3,7),false,(15253/31250)⟩, ⟨areaIndex (3,8,9),true,(171441/1000000)⟩, ⟨areaIndex (3,7,9),true,(203329/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(6059/40000)⟩, ⟨areaIndex (3,4,8),true,(137977/1000000)⟩, ⟨areaIndex (1,2,5),true,(200533/500000)⟩,
   ⟨areaIndex (3,4,7),true,(386679/1000000)⟩, ⟨areaIndex (2,5,8),true,(199631/500000)⟩, ⟨areaIndex (2,4,8),true,(342099/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[171, 9, 194, 24, 130, 188],⟨areaIndex (3,5,7),false,(23879/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[0, 22, 188, 7, 199, 25],⟨areaIndex (2,3,8),true,(42919/250000)⟩⟩,
   .regular ⟨.polynomial 0,[189, 19],⟨areaIndex (0,3,9),true,(699593/1000000)⟩⟩, .regular ⟨.polynomial 51,[183, 218, 1],⟨areaIndex (0,2,8),false,(121443/200000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 27, 195],⟨areaIndex (0,2,8),true,(355457/1000000)⟩⟩, .regular ⟨.polynomial 56,[11, 192, 26],⟨areaIndex (3,5,7),true,(212769/500000)⟩⟩,
   .regular ⟨.polynomial 42,[231, 3, 22, 31, 186],⟨areaIndex (0,1,9),true,(8167/62500)⟩⟩, .regular ⟨.polynomial 53,[227, 195, 33, 206, 137],⟨areaIndex (0,3,4),true,(310663/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[223, 13, 5, 195, 11],⟨areaIndex (3,8,9),true,(172039/1000000)⟩⟩, .regular ⟨.polynomial 12,[232, 207, 35, 17, 183],⟨areaIndex (0,2,5),true,(107451/500000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 198, 223, 208, 139],⟨areaIndex (0,3,5),true,(156803/500000)⟩⟩, .regular ⟨.polynomial 15,[4, 207, 8, 218, 184],⟨areaIndex (0,2,9),true,(56103/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(56103/500000)⟩, ⟨areaIndex (0,3,5),true,(156803/500000)⟩, ⟨areaIndex (0,2,5),true,(107451/500000)⟩,
   ⟨areaIndex (3,8,9),true,(172039/1000000)⟩, ⟨areaIndex (0,3,4),true,(310663/1000000)⟩, ⟨areaIndex (0,1,9),true,(8167/62500)⟩,
   ⟨areaIndex (3,5,7),true,(212769/500000)⟩, ⟨areaIndex (0,2,8),true,(355457/1000000)⟩, ⟨areaIndex (0,2,8),false,(121443/200000)⟩,
   ⟨areaIndex (0,3,9),true,(699593/1000000)⟩, ⟨areaIndex (2,3,8),true,(42919/250000)⟩, ⟨areaIndex (3,5,7),false,(23879/40000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 16,[199, 0, 203, 9, 10, 223, 14],⟨areaIndex (2,3,7),true,(21987/125000)⟩⟩, .regular ⟨.polynomial 49,[13, 216, 204, 29, 8, 217, 190],⟨areaIndex (0,7,8),true,(25147/200000)⟩⟩,
   .regular ⟨.polynomial 18,[208, 217, 205, 220, 25, 218, 191],⟨areaIndex (4,7,8),true,(156117/1000000)⟩⟩, .regular ⟨.polynomial 19,[33, 218, 206, 220, 25, 219, 192],⟨areaIndex (5,7,8),true,(22661/125000)⟩⟩,
   .regular ⟨.polynomial 54,[32, 26, 219, 6, 231, 24, 146],⟨areaIndex (0,1,8),true,(255291/1000000)⟩⟩, .regular ⟨.polynomial 55,[221, 27, 204, 25, 220, 35, 147],⟨areaIndex (1,7,8),true,(94899/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[206, 19, 220, 5, 223, 212, 193],⟨areaIndex (2,5,7),true,(31347/250000)⟩⟩, .regular ⟨.polynomial 24,[215, 5, 16, 210, 7, 206, 199],⟨areaIndex (7,8,9),true,(100001/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 235, 223],⟨areaIndex (0,1,3),true,(441291/1000000)⟩⟩, .regular ⟨.polynomial 27,[236, 7, 208],⟨areaIndex (0,3,7),true,(62347/200000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 233, 2],⟨areaIndex (0,8,9),true,(19921/62500)⟩⟩, .regular ⟨.polynomial 30,[24, 227, 10],⟨areaIndex (1,2,3),true,(402573/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(402573/1000000)⟩, ⟨areaIndex (0,8,9),true,(19921/62500)⟩, ⟨areaIndex (0,3,7),true,(62347/200000)⟩,
   ⟨areaIndex (0,1,3),true,(441291/1000000)⟩, ⟨areaIndex (7,8,9),true,(100001/1000000)⟩, ⟨areaIndex (2,5,7),true,(31347/250000)⟩,
   ⟨areaIndex (1,7,8),true,(94899/1000000)⟩, ⟨areaIndex (0,1,8),true,(255291/1000000)⟩, ⟨areaIndex (5,7,8),true,(22661/125000)⟩,
   ⟨areaIndex (4,7,8),true,(156117/1000000)⟩, ⟨areaIndex (0,7,8),true,(25147/200000)⟩, ⟨areaIndex (2,3,7),true,(21987/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 31,[25, 6, 215],⟨areaIndex (1,2,8),true,(40197/125000)⟩⟩, .regular ⟨.polynomial 57,[155, 12, 19],⟨areaIndex (2,5,7),false,(152783/500000)⟩⟩,
   .regular ⟨.polynomial 33,[220, 217, 11],⟨areaIndex (2,4,8),true,(342117/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 218, 11],⟨areaIndex (2,5,8),true,(99919/250000)⟩⟩,
   .regular ⟨.polynomial 35,[35, 215, 13],⟨areaIndex (3,4,7),true,(193547/500000)⟩⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(402573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[212, 233, 245, 13, 22, 236],⟨areaIndex (3,4,8),true,(34543/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[213, 234, 246, 14, 20, 236],⟨areaIndex (3,5,8),true,(30311/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[28, 223, 18, 32, 29, 228, 23],⟨areaIndex (3,7,9),true,(8157/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,5, false⟩,[36, 220, 19, 248, 23, 163, 7],⟨areaIndex (2,5,8),false,(289321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[37, 221, 20, 249, 31, 1],⟨areaIndex (3,8,9),true,(21519/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[213, 2, 246, 13, 213],⟨areaIndex (0,3,7),false,(39/80)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(39/80)⟩, ⟨areaIndex (3,8,9),true,(21519/125000)⟩, ⟨areaIndex (2,5,8),false,(289321/500000)⟩,
   ⟨areaIndex (3,7,9),true,(8157/40000)⟩, ⟨areaIndex (3,5,8),true,(30311/200000)⟩, ⟨areaIndex (3,4,8),true,(34543/250000)⟩,
   ⟨areaIndex (1,2,5),true,(402573/1000000)⟩, ⟨areaIndex (3,4,7),true,(193547/500000)⟩, ⟨areaIndex (2,5,8),true,(99919/250000)⟩,
   ⟨areaIndex (2,4,8),true,(342117/1000000)⟩, ⟨areaIndex (2,5,7),false,(152783/500000)⟩, ⟨areaIndex (1,2,8),true,(40197/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[214, 1, 13, 251, 214],⟨areaIndex (0,8,9),false,(519273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[208, 8, 231, 24, 257, 256],⟨areaIndex (0,2,7),true,(138759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[209, 9, 232, 25, 168, 226],⟨areaIndex (3,5,7),false,(595911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 23, 230, 20, 9, 14],⟨areaIndex (1,2,7),true,(26877/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 24, 227, 8, 238, 27],⟨areaIndex (2,3,8),true,(21529/125000)⟩⟩, .regular ⟨.polynomial 0,[228, 21],⟨areaIndex (0,3,9),true,(699851/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[222, 257, 1],⟨areaIndex (0,2,8),false,(606659/1000000)⟩⟩, .regular ⟨.polynomial 52,[5, 29, 234],⟨areaIndex (0,2,8),true,(178747/500000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 26, 235],⟨areaIndex (1,2,8),true,(80571/250000)⟩⟩, .regular ⟨.polynomial 42,[270, 3, 24, 33, 225],⟨areaIndex (0,1,9),true,(1643/12500)⟩⟩,
   .regular ⟨.polynomial 58,[16, 237, 1, 27, 12],⟨areaIndex (1,2,7),true,(67269/500000)⟩⟩, .regular ⟨.polynomial 53,[267, 235, 36, 246, 177],⟨areaIndex (0,3,4),true,(155559/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(155559/500000)⟩, ⟨areaIndex (1,2,7),true,(67269/500000)⟩, ⟨areaIndex (0,1,9),true,(1643/12500)⟩,
   ⟨areaIndex (1,2,8),true,(80571/250000)⟩, ⟨areaIndex (0,2,8),true,(178747/500000)⟩, ⟨areaIndex (0,2,8),false,(606659/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(699851/1000000)⟩, ⟨areaIndex (2,3,8),true,(21529/125000)⟩, ⟨areaIndex (1,2,7),true,(26877/200000)⟩,
   ⟨areaIndex (3,5,7),false,(595911/1000000)⟩, ⟨areaIndex (0,2,7),true,(138759/1000000)⟩, ⟨areaIndex (0,8,9),false,(519273/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 47,[263, 15, 6, 235, 12],⟨areaIndex (3,8,9),true,(43103/250000)⟩⟩, .regular ⟨.polynomial 12,[272, 247, 38, 19, 223],⟨areaIndex (0,2,5),true,(215661/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 238, 263, 248, 179],⟨areaIndex (0,3,5),true,(78459/250000)⟩⟩, .regular ⟨.polynomial 15,[5, 247, 9, 258, 224],⟨areaIndex (0,2,9),true,(22469/200000)⟩⟩,
   .regular ⟨.polynomial 16,[239, 0, 243, 10, 11, 263, 15],⟨areaIndex (2,3,7),true,(176307/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 256, 244, 32, 9, 257, 230],⟨areaIndex (0,7,8),true,(25341/200000)⟩⟩,
   .regular ⟨.polynomial 18,[248, 257, 245, 260, 27, 258, 231],⟨areaIndex (4,7,8),true,(156119/1000000)⟩⟩, .regular ⟨.polynomial 19,[36, 258, 246, 260, 27, 259, 232],⟨areaIndex (5,7,8),true,(181369/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[276, 258, 255, 279, 8, 26, 230],⟨areaIndex (0,2,4),true,(293237/1000000)⟩⟩, .regular ⟨.polynomial 54,[36, 29, 260, 7, 272, 27, 187],⟨areaIndex (0,1,8),true,(257849/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[262, 30, 245, 28, 261, 39, 188],⟨areaIndex (1,7,8),true,(23779/250000)⟩⟩, .regular ⟨.polynomial 21,[247, 12, 261, 6, 264, 253, 234],⟨areaIndex (2,5,7),true,(125537/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(125537/1000000)⟩, ⟨areaIndex (1,7,8),true,(23779/250000)⟩, ⟨areaIndex (0,1,8),true,(257849/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(293237/1000000)⟩, ⟨areaIndex (5,7,8),true,(181369/1000000)⟩, ⟨areaIndex (4,7,8),true,(156119/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(25341/200000)⟩, ⟨areaIndex (2,3,7),true,(176307/1000000)⟩, ⟨areaIndex (0,2,9),true,(22469/200000)⟩,
   ⟨areaIndex (0,3,5),true,(78459/250000)⟩, ⟨areaIndex (0,2,5),true,(215661/1000000)⟩, ⟨areaIndex (3,8,9),true,(43103/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 24,[256, 6, 18, 251, 8, 247, 240],⟨areaIndex (7,8,9),true,(100147/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 276, 264],⟨areaIndex (0,1,3),true,(443849/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[277, 8, 249],⟨areaIndex (0,3,7),true,(62541/200000)⟩⟩, .regular ⟨.polynomial 29,[9, 274, 2],⟨areaIndex (0,8,9),true,(79963/250000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 268, 11],⟨areaIndex (1,2,3),true,(80769/200000)⟩⟩, .regular ⟨.polynomial 31,[18, 6, 256],⟨areaIndex (1,2,8),true,(161327/500000)⟩⟩,
   .regular ⟨.polynomial 33,[260, 257, 11],⟨areaIndex (2,4,8),true,(342119/1000000)⟩⟩, .regular ⟨.polynomial 34,[33, 258, 11],⟨areaIndex (2,5,7),false,(304273/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 259, 12],⟨areaIndex (2,5,8),true,(199953/500000)⟩⟩, .regular ⟨.polynomial 35,[38, 256, 14],⟨areaIndex (3,4,7),true,(387291/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(80769/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[253, 274, 286, 13, 23, 277],⟨areaIndex (3,4,8),true,(138233/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(138233/1000000)⟩, ⟨areaIndex (1,2,5),true,(80769/200000)⟩, ⟨areaIndex (3,4,7),true,(387291/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(199953/500000)⟩, ⟨areaIndex (2,5,7),false,(304273/1000000)⟩, ⟨areaIndex (2,4,8),true,(342119/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(161327/500000)⟩, ⟨areaIndex (1,2,3),true,(80769/200000)⟩, ⟨areaIndex (0,8,9),true,(79963/250000)⟩,
   ⟨areaIndex (0,3,7),true,(62541/200000)⟩, ⟨areaIndex (0,1,3),true,(443849/1000000)⟩, ⟨areaIndex (7,8,9),true,(100147/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[254, 275, 287, 14, 21, 277],⟨areaIndex (3,5,8),true,(75793/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[30, 264, 19, 35, 31, 269, 24],⟨areaIndex (3,7,9),true,(204193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,5, false⟩,[38, 261, 20, 289, 24, 204, 6],⟨areaIndex (2,5,8),false,(11557/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[39, 262, 21, 290, 33, 1],⟨areaIndex (3,8,9),true,(172463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[254, 2, 287, 13, 254],⟨areaIndex (0,3,7),false,(7613/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[255, 1, 13, 292, 255],⟨areaIndex (0,8,9),false,(259481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[249, 8, 272, 25, 298, 21],⟨areaIndex (0,2,7),true,(2779/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[250, 9, 273, 26, 209, 267],⟨areaIndex (3,5,7),false,(29771/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 24, 271, 20, 9, 14],⟨areaIndex (1,2,7),true,(135091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 25, 268, 8, 279, 28],⟨areaIndex (2,3,8),true,(21561/125000)⟩⟩,
   .regular ⟨.polynomial 0,[269, 21],⟨areaIndex (0,3,9),true,(699997/1000000)⟩⟩, .regular ⟨.polynomial 51,[263, 298, 1],⟨areaIndex (0,2,8),false,(606403/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(606403/1000000)⟩, ⟨areaIndex (0,3,9),true,(699997/1000000)⟩, ⟨areaIndex (2,3,8),true,(21561/125000)⟩,
   ⟨areaIndex (1,2,7),true,(135091/1000000)⟩, ⟨areaIndex (3,5,7),false,(29771/50000)⟩, ⟨areaIndex (0,2,7),true,(2779/20000)⟩,
   ⟨areaIndex (0,8,9),false,(259481/500000)⟩, ⟨areaIndex (0,3,7),false,(7613/15625)⟩, ⟨areaIndex (3,8,9),true,(172463/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(11557/20000)⟩, ⟨areaIndex (3,7,9),true,(204193/1000000)⟩, ⟨areaIndex (3,5,8),true,(75793/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 52,[5, 30, 275],⟨areaIndex (0,2,8),true,(71731/200000)⟩⟩, .regular ⟨.polynomial 40,[4, 26, 276],⟨areaIndex (1,2,8),true,(323207/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[311, 3, 24, 34, 266],⟨areaIndex (0,1,9),true,(26371/200000)⟩⟩, .regular ⟨.polynomial 58,[16, 278, 1, 27, 12],⟨areaIndex (1,2,7),true,(135211/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[308, 276, 37, 287, 218],⟨areaIndex (0,3,4),true,(155647/500000)⟩⟩, .regular ⟨.polynomial 47,[304, 15, 6, 276, 12],⟨areaIndex (3,8,9),true,(86293/500000)⟩⟩,
   .regular ⟨.polynomial 12,[313, 288, 39, 19, 264],⟨areaIndex (0,2,5),true,(43237/200000)⟩⟩, .regular ⟨.polynomial 48,[0, 279, 304, 289, 220],⟨areaIndex (0,3,5),true,(62799/200000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 288, 9, 299, 265],⟨areaIndex (0,2,9),true,(112421/1000000)⟩⟩, .regular ⟨.polynomial 16,[280, 0, 284, 10, 11, 304, 15],⟨areaIndex (2,3,7),true,(88249/500000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 297, 285, 32, 9, 298, 271],⟨areaIndex (0,7,8),true,(127233/1000000)⟩⟩, .regular ⟨.polynomial 18,[289, 298, 286, 301, 28, 299, 272],⟨areaIndex (4,7,8),true,(3903/25000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(3903/25000)⟩, ⟨areaIndex (0,7,8),true,(127233/1000000)⟩, ⟨areaIndex (2,3,7),true,(88249/500000)⟩,
   ⟨areaIndex (0,2,9),true,(112421/1000000)⟩, ⟨areaIndex (0,3,5),true,(62799/200000)⟩, ⟨areaIndex (0,2,5),true,(43237/200000)⟩,
   ⟨areaIndex (3,8,9),true,(86293/500000)⟩, ⟨areaIndex (0,3,4),true,(155647/500000)⟩, ⟨areaIndex (1,2,7),true,(135211/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(26371/200000)⟩, ⟨areaIndex (1,2,8),true,(323207/1000000)⟩, ⟨areaIndex (0,2,8),true,(71731/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 19,[36, 299, 287, 301, 27, 300, 273],⟨areaIndex (5,7,8),true,(181421/1000000)⟩⟩, .regular ⟨.polynomial 59,[317, 299, 296, 320, 8, 26, 271],⟨areaIndex (0,2,4),true,(58747/200000)⟩⟩,
   .regular ⟨.polynomial 54,[36, 29, 301, 7, 313, 27, 228],⟨areaIndex (0,1,8),true,(259273/1000000)⟩⟩, .regular ⟨.polynomial 55,[303, 30, 286, 28, 302, 39, 229],⟨areaIndex (1,7,8),true,(19057/200000)⟩⟩,
   .regular ⟨.polynomial 21,[288, 12, 302, 6, 305, 294, 275],⟨areaIndex (2,5,7),true,(25127/200000)⟩⟩, .regular ⟨.polynomial 24,[297, 6, 18, 292, 8, 288, 281],⟨areaIndex (7,8,9),true,(100227/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 317, 305],⟨areaIndex (0,1,3),true,(445273/1000000)⟩⟩, .regular ⟨.polynomial 27,[318, 8, 290],⟨areaIndex (0,3,7),true,(313233/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 315, 2],⟨areaIndex (0,8,9),true,(16023/50000)⟩⟩, .regular ⟨.polynomial 30,[17, 309, 11],⟨areaIndex (1,2,3),true,(404709/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[18, 6, 297],⟨areaIndex (1,2,8),true,(40437/125000)⟩⟩, .regular ⟨.polynomial 33,[301, 298, 11],⟨areaIndex (2,4,8),true,(8553/25000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(8553/25000)⟩, ⟨areaIndex (1,2,8),true,(40437/125000)⟩, ⟨areaIndex (1,2,3),true,(404709/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(16023/50000)⟩, ⟨areaIndex (0,3,7),true,(313233/1000000)⟩, ⟨areaIndex (0,1,3),true,(445273/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(100227/1000000)⟩, ⟨areaIndex (2,5,7),true,(25127/200000)⟩, ⟨areaIndex (1,7,8),true,(19057/200000)⟩,
   ⟨areaIndex (0,1,8),true,(259273/1000000)⟩, ⟨areaIndex (0,2,4),true,(58747/200000)⟩, ⟨areaIndex (5,7,8),true,(181421/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 34,[33, 299, 11],⟨areaIndex (2,5,7),false,(303429/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 300, 12],⟨areaIndex (2,5,8),true,(50007/125000)⟩⟩,
   .regular ⟨.polynomial 35,[38, 297, 14],⟨areaIndex (3,4,7),true,(387353/1000000)⟩⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(404709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[294, 315, 327, 13, 23, 318],⟨areaIndex (3,4,8),true,(138257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[295, 316, 328, 14, 21, 318],⟨areaIndex (3,5,8),true,(151607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[30, 305, 19, 35, 31, 310, 24],⟨areaIndex (3,7,9),true,(204327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,5, false⟩,[38, 302, 20, 330, 24, 245, 6],⟨areaIndex (2,5,8),false,(577407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[39, 303, 21, 331, 33, 1],⟨areaIndex (3,8,9),true,(43153/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[295, 2, 328, 13, 295],⟨areaIndex (0,3,7),false,(243549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[296, 1, 13, 333, 296],⟨areaIndex (0,8,9),false,(518813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[290, 8, 313, 25, 339, 21],⟨areaIndex (0,2,7),true,(69561/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(69561/500000)⟩, ⟨areaIndex (0,8,9),false,(518813/1000000)⟩, ⟨areaIndex (0,3,7),false,(243549/500000)⟩,
   ⟨areaIndex (3,8,9),true,(43153/250000)⟩, ⟨areaIndex (2,5,8),false,(577407/1000000)⟩, ⟨areaIndex (3,7,9),true,(204327/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(151607/1000000)⟩, ⟨areaIndex (3,4,8),true,(138257/1000000)⟩, ⟨areaIndex (1,2,5),true,(404709/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(387353/1000000)⟩, ⟨areaIndex (2,5,8),true,(50007/125000)⟩, ⟨areaIndex (2,5,7),false,(303429/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[291, 9, 314, 26, 250, 308],⟨areaIndex (3,5,7),false,(74399/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 24, 312, 20, 9, 14],⟨areaIndex (1,2,7),true,(33893/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 25, 309, 8, 320, 28],⟨areaIndex (2,3,8),true,(172609/1000000)⟩⟩, .regular ⟨.polynomial 0,[310, 21],⟨areaIndex (0,3,9),true,(700077/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[304, 339, 1],⟨areaIndex (0,2,8),false,(303141/500000)⟩⟩, .regular ⟨.polynomial 52,[5, 30, 316],⟨areaIndex (0,2,8),true,(71871/200000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 26, 317],⟨areaIndex (1,2,8),true,(323857/1000000)⟩⟩, .regular ⟨.polynomial 60,[14, 314, 31],⟨areaIndex (3,4,7),true,(387377/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[353, 4, 25, 35, 308],⟨areaIndex (0,1,9),true,(66043/500000)⟩⟩, .regular ⟨.polynomial 58,[17, 320, 2, 28, 13],⟨areaIndex (1,2,7),true,(2713/20000)⟩⟩,
   .regular ⟨.polynomial 53,[350, 318, 38, 329, 260],⟨areaIndex (0,3,4),true,(38927/125000)⟩⟩, .regular ⟨.polynomial 47,[346, 16, 7, 318, 13],⟨areaIndex (3,8,9),true,(86337/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(86337/500000)⟩, ⟨areaIndex (0,3,4),true,(38927/125000)⟩, ⟨areaIndex (1,2,7),true,(2713/20000)⟩,
   ⟨areaIndex (0,1,9),true,(66043/500000)⟩, ⟨areaIndex (3,4,7),true,(387377/1000000)⟩, ⟨areaIndex (1,2,8),true,(323857/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(71871/200000)⟩, ⟨areaIndex (0,2,8),false,(303141/500000)⟩, ⟨areaIndex (0,3,9),true,(700077/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(172609/1000000)⟩, ⟨areaIndex (1,2,7),true,(33893/250000)⟩, ⟨areaIndex (3,5,7),false,(74399/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 12,[355, 330, 40, 20, 306],⟨areaIndex (0,2,5),true,(216543/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 321, 346, 331, 262],⟨areaIndex (0,3,5),true,(39263/125000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 330, 10, 341, 307],⟨areaIndex (0,2,9),true,(112463/1000000)⟩⟩, .regular ⟨.polynomial 16,[322, 0, 326, 11, 12, 346, 16],⟨areaIndex (2,3,7),true,(176593/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 339, 327, 33, 10, 340, 313],⟨areaIndex (0,7,8),true,(15943/125000)⟩⟩, .regular ⟨.polynomial 19,[36, 340, 328, 342, 27, 341, 314],⟨areaIndex (5,7,8),true,(90727/500000)⟩⟩,
   .regular ⟨.polynomial 59,[358, 340, 337, 361, 7, 26, 312],⟨areaIndex (0,2,4),true,(147037/500000)⟩⟩, .regular ⟨.polynomial 54,[36, 29, 342, 6, 354, 27, 269],⟨areaIndex (0,1,8),true,(260099/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[344, 30, 327, 28, 343, 39, 270],⟨areaIndex (1,7,8),true,(95399/1000000)⟩⟩, .regular ⟨.polynomial 21,[329, 11, 343, 5, 346, 335, 316],⟨areaIndex (2,5,7),true,(25139/200000)⟩⟩,
   .regular ⟨.polynomial 24,[338, 5, 18, 333, 7, 329, 322],⟨areaIndex (7,8,9),true,(100273/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 358, 346],⟨areaIndex (0,1,3),true,(446099/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(446099/1000000)⟩, ⟨areaIndex (7,8,9),true,(100273/1000000)⟩, ⟨areaIndex (2,5,7),true,(25139/200000)⟩,
   ⟨areaIndex (1,7,8),true,(95399/1000000)⟩, ⟨areaIndex (0,1,8),true,(260099/1000000)⟩, ⟨areaIndex (0,2,4),true,(147037/500000)⟩,
   ⟨areaIndex (5,7,8),true,(90727/500000)⟩, ⟨areaIndex (0,7,8),true,(15943/125000)⟩, ⟨areaIndex (2,3,7),true,(176593/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(112463/1000000)⟩, ⟨areaIndex (0,3,5),true,(39263/125000)⟩, ⟨areaIndex (0,2,5),true,(216543/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 27,[359, 7, 331],⟨areaIndex (0,3,7),true,(39193/125000)⟩⟩, .regular ⟨.polynomial 29,[8, 356, 2],⟨areaIndex (0,8,9),true,(320817/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 350, 10],⟨areaIndex (1,2,3),true,(405243/1000000)⟩⟩, .regular ⟨.polynomial 31,[17, 6, 338],⟨areaIndex (1,2,8),true,(324049/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[32, 339, 10],⟨areaIndex (2,5,7),false,(302953/1000000)⟩⟩, .regular ⟨.polynomial 34,[7, 340, 11],⟨areaIndex (2,5,8),true,(400149/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3],⟨areaIndex (1,2,5),true,(405243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[333, 354, 366, 11, 20, 357],⟨areaIndex (3,4,8),true,(138273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[334, 355, 367, 12, 18, 357],⟨areaIndex (3,5,8),true,(75811/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[28, 344, 16, 33, 29, 349, 21],⟨areaIndex (3,7,9),true,(51101/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,5, false⟩,[36, 341, 17, 369, 21, 284, 5],⟨areaIndex (2,5,8),false,(577157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[37, 342, 18, 370, 31, 1],⟨areaIndex (3,8,9),true,(172689/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(172689/1000000)⟩, ⟨areaIndex (2,5,8),false,(577157/1000000)⟩, ⟨areaIndex (3,7,9),true,(51101/250000)⟩,
   ⟨areaIndex (3,5,8),true,(75811/500000)⟩, ⟨areaIndex (3,4,8),true,(138273/1000000)⟩, ⟨areaIndex (1,2,5),true,(405243/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(400149/1000000)⟩, ⟨areaIndex (2,5,7),false,(302953/1000000)⟩, ⟨areaIndex (1,2,8),true,(324049/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(405243/1000000)⟩, ⟨areaIndex (0,8,9),true,(320817/1000000)⟩, ⟨areaIndex (0,3,7),true,(39193/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[334, 2, 367, 11, 334],⟨areaIndex (0,3,7),false,(487021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[335, 1, 11, 372, 335],⟨areaIndex (0,8,9),false,(32421/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[329, 30, 352, 22, 378, 19],⟨areaIndex (0,2,7),true,(139227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[330, 31, 353, 23, 289, 347],⟨areaIndex (3,5,7),false,(297539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 22, 351, 18, 9, 12],⟨areaIndex (1,2,7),true,(135871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 23, 348, 8, 359, 25],⟨areaIndex (2,3,8),true,(172671/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[349, 19],⟨areaIndex (0,3,9),true,(700123/1000000)⟩⟩, .regular ⟨.polynomial 51,[343, 378, 1],⟨areaIndex (0,2,8),false,(30311/50000)⟩⟩,
   .regular ⟨.polynomial 52,[5, 27, 355],⟨areaIndex (0,2,8),true,(359771/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 24, 356],⟨areaIndex (1,2,8),true,(32427/100000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 353, 70],⟨areaIndex (3,4,7),true,(387393/1000000)⟩⟩, .regular ⟨.polynomial 42,[392, 4, 23, 32, 347],⟨areaIndex (0,1,9),true,(132219/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(132219/1000000)⟩, ⟨areaIndex (3,4,7),true,(387393/1000000)⟩, ⟨areaIndex (1,2,8),true,(32427/100000)⟩,
   ⟨areaIndex (0,2,8),true,(359771/1000000)⟩, ⟨areaIndex (0,2,8),false,(30311/50000)⟩, ⟨areaIndex (0,3,9),true,(700123/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(172671/1000000)⟩, ⟨areaIndex (1,2,7),true,(135871/1000000)⟩, ⟨areaIndex (3,5,7),false,(297539/500000)⟩,
   ⟨areaIndex (0,2,7),true,(139227/1000000)⟩, ⟨areaIndex (0,8,9),false,(32421/62500)⟩, ⟨areaIndex (0,3,7),false,(487021/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 58,[17, 359, 2, 26, 13],⟨areaIndex (1,2,7),true,(135919/1000000)⟩⟩, .regular ⟨.polynomial 53,[389, 357, 35, 368, 299],⟨areaIndex (0,3,4),true,(311499/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[385, 16, 7, 357, 13],⟨areaIndex (3,8,9),true,(6909/40000)⟩⟩, .regular ⟨.polynomial 12,[394, 369, 37, 20, 345],⟨areaIndex (0,2,5),true,(216769/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 360, 385, 370, 301],⟨areaIndex (0,3,5),true,(314173/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 369, 10, 380, 346],⟨areaIndex (0,2,9),true,(112487/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[361, 0, 365, 11, 12, 385, 16],⟨areaIndex (2,3,7),true,(176643/1000000)⟩⟩, .regular ⟨.polynomial 49,[16, 378, 366, 31, 10, 379, 352],⟨areaIndex (0,7,8),true,(63863/500000)⟩⟩,
   .regular ⟨.polynomial 19,[34, 379, 367, 381, 26, 380, 353],⟨areaIndex (5,7,8),true,(7259/40000)⟩⟩, .regular ⟨.polynomial 59,[397, 379, 376, 400, 7, 26, 351],⟨areaIndex (0,2,4),true,(18393/62500)⟩⟩,
   .regular ⟨.polynomial 54,[34, 28, 381, 6, 393, 27, 308],⟨areaIndex (0,1,8),true,(260587/1000000)⟩⟩, .regular ⟨.polynomial 55,[383, 29, 366, 28, 382, 37, 309],⟨areaIndex (1,7,8),true,(95469/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(95469/1000000)⟩, ⟨areaIndex (0,1,8),true,(260587/1000000)⟩, ⟨areaIndex (0,2,4),true,(18393/62500)⟩,
   ⟨areaIndex (5,7,8),true,(7259/40000)⟩, ⟨areaIndex (0,7,8),true,(63863/500000)⟩, ⟨areaIndex (2,3,7),true,(176643/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(112487/1000000)⟩, ⟨areaIndex (0,3,5),true,(314173/1000000)⟩, ⟨areaIndex (0,2,5),true,(216769/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(6909/40000)⟩, ⟨areaIndex (0,3,4),true,(311499/1000000)⟩, ⟨areaIndex (1,2,7),true,(135919/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 21,[368, 11, 382, 5, 385, 374, 355],⟨areaIndex (2,5,7),true,(125731/1000000)⟩⟩, .regular ⟨.polynomial 24,[377, 5, 18, 372, 7, 368, 361],⟨areaIndex (7,8,9),true,(1003/10000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 397, 385],⟨areaIndex (0,1,3),true,(446587/1000000)⟩⟩, .regular ⟨.polynomial 27,[398, 7, 370],⟨areaIndex (0,3,7),true,(156863/500000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 395, 2],⟨areaIndex (0,8,9),true,(160513/500000)⟩⟩, .regular ⟨.polynomial 30,[16, 389, 10],⟨areaIndex (1,2,3),true,(202781/500000)⟩⟩,
   .regular ⟨.polynomial 31,[17, 6, 377],⟨areaIndex (1,2,8),true,(81097/250000)⟩⟩, .regular ⟨.polynomial 34,[32, 378, 10],⟨areaIndex (2,5,7),false,(151341/500000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 379, 11],⟨areaIndex (2,5,8),true,(200103/500000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (1,2,5),true,(202781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[372, 393, 405, 11, 20, 396],⟨areaIndex (3,4,8),true,(34571/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[373, 394, 406, 12, 18, 396],⟨areaIndex (3,5,8),true,(151631/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(151631/1000000)⟩, ⟨areaIndex (3,4,8),true,(34571/250000)⟩, ⟨areaIndex (1,2,5),true,(202781/500000)⟩,
   ⟨areaIndex (2,5,8),true,(200103/500000)⟩, ⟨areaIndex (2,5,7),false,(151341/500000)⟩, ⟨areaIndex (1,2,8),true,(81097/250000)⟩,
   ⟨areaIndex (1,2,3),true,(202781/500000)⟩, ⟨areaIndex (0,8,9),true,(160513/500000)⟩, ⟨areaIndex (0,3,7),true,(156863/500000)⟩,
   ⟨areaIndex (0,1,3),true,(446587/1000000)⟩, ⟨areaIndex (7,8,9),true,(1003/10000)⟩, ⟨areaIndex (2,5,7),true,(125731/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[28, 383, 16, 33, 29, 388, 21],⟨areaIndex (3,7,9),true,(6389/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,5, false⟩,[36, 380, 17, 408, 21, 323, 5],⟨areaIndex (2,5,8),false,(57701/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[37, 381, 18, 409, 31, 1],⟨areaIndex (3,8,9),true,(86367/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[373, 2, 406, 11, 373],⟨areaIndex (0,3,7),false,(486977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[374, 1, 11, 411, 374],⟨areaIndex (0,8,9),false,(518691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[368, 30, 391, 22, 417, 19],⟨areaIndex (0,2,7),true,(13929/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[369, 31, 392, 23, 328, 386],⟨areaIndex (3,5,7),false,(297509/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 22, 390, 18, 9, 12],⟨areaIndex (1,2,7),true,(136051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 23, 387, 8, 398, 25],⟨areaIndex (2,3,8),true,(5397/31250)⟩⟩, .regular ⟨.polynomial 0,[388, 19],⟨areaIndex (0,3,9),true,(14003/20000)⟩⟩,
   .regular ⟨.polynomial 51,[382, 417, 1],⟨areaIndex (0,2,8),false,(606187/1000000)⟩⟩, .regular ⟨.polynomial 52,[5, 27, 394],⟨areaIndex (0,2,8),true,(22501/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(22501/62500)⟩, ⟨areaIndex (0,2,8),false,(606187/1000000)⟩, ⟨areaIndex (0,3,9),true,(14003/20000)⟩,
   ⟨areaIndex (2,3,8),true,(5397/31250)⟩, ⟨areaIndex (1,2,7),true,(136051/1000000)⟩, ⟨areaIndex (3,5,7),false,(297509/500000)⟩,
   ⟨areaIndex (0,2,7),true,(13929/100000)⟩, ⟨areaIndex (0,8,9),false,(518691/1000000)⟩, ⟨areaIndex (0,3,7),false,(486977/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(86367/500000)⟩, ⟨areaIndex (2,5,8),false,(57701/100000)⟩, ⟨areaIndex (3,7,9),true,(6389/31250)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 39,[4, 408, 29],⟨areaIndex (1,2,3),true,(202847/500000)⟩⟩, .regular ⟨.polynomial 40,[5, 25, 396],⟨areaIndex (1,2,8),true,(8113/25000)⟩⟩,
   .regular ⟨.polynomial 60,[15, 393, 110],⟨areaIndex (3,4,7),true,(96851/250000)⟩⟩, .regular ⟨.polynomial 42,[432, 5, 24, 33, 387],⟨areaIndex (0,1,9),true,(132297/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[18, 399, 2, 27, 14],⟨areaIndex (1,2,7),true,(136079/1000000)⟩⟩, .regular ⟨.polynomial 53,[429, 397, 36, 408, 339],⟨areaIndex (0,3,4),true,(4868/15625)⟩⟩,
   .regular ⟨.polynomial 47,[425, 17, 8, 397, 14],⟨areaIndex (3,8,9),true,(86377/500000)⟩⟩, .regular ⟨.polynomial 12,[434, 409, 38, 21, 385],⟨areaIndex (0,2,5),true,(108453/500000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 408, 10, 419, 385],⟨areaIndex (0,2,9),true,(112501/1000000)⟩⟩, .regular ⟨.polynomial 16,[400, 0, 404, 11, 12, 424, 16],⟨areaIndex (2,3,7),true,(176671/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 417, 405, 31, 10, 418, 391],⟨areaIndex (0,7,8),true,(127833/1000000)⟩⟩, .regular ⟨.polynomial 19,[34, 418, 406, 420, 26, 419, 392],⟨areaIndex (5,7,8),true,(181487/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(181487/1000000)⟩, ⟨areaIndex (0,7,8),true,(127833/1000000)⟩, ⟨areaIndex (2,3,7),true,(176671/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(112501/1000000)⟩, ⟨areaIndex (0,2,5),true,(108453/500000)⟩, ⟨areaIndex (3,8,9),true,(86377/500000)⟩,
   ⟨areaIndex (0,3,4),true,(4868/15625)⟩, ⟨areaIndex (1,2,7),true,(136079/1000000)⟩, ⟨areaIndex (0,1,9),true,(132297/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(96851/250000)⟩, ⟨areaIndex (1,2,8),true,(8113/25000)⟩, ⟨areaIndex (1,2,3),true,(202847/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 54,[33, 27, 419, 4, 431, 26, 346],⟨areaIndex (0,1,8),true,(260877/1000000)⟩⟩, .regular ⟨.polynomial 55,[421, 28, 404, 27, 420, 36, 347],⟨areaIndex (1,7,8),true,(11939/125000)⟩⟩,
   .regular ⟨.polynomial 21,[406, 9, 420, 4, 423, 412, 393],⟨areaIndex (2,5,7),true,(15719/125000)⟩⟩, .regular ⟨.polynomial 61,[14, 342, 424, 111, 29, 28, 349],⟨areaIndex (1,4,8),true,(414219/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[416, 5, 18, 411, 7, 407, 400],⟨areaIndex (7,8,9),true,(25079/250000)⟩⟩, .regular ⟨.polynomial 25,[4, 436, 424],⟨areaIndex (0,1,3),true,(446877/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[437, 7, 409],⟨areaIndex (0,3,7),true,(313833/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 434, 2],⟨areaIndex (0,8,9),true,(321149/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[395, 10, 418],⟨areaIndex (3,4,7),false,(566897/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 416, 9],⟨areaIndex (2,5,8),true,(400239/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[34, 413, 10],⟨areaIndex (3,5,7),true,(213059/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[409, 430, 442, 10, 17, 433],⟨areaIndex (3,4,8),true,(34573/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(34573/250000)⟩, ⟨areaIndex (3,5,7),true,(213059/500000)⟩, ⟨areaIndex (2,5,8),true,(400239/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(566897/1000000)⟩, ⟨areaIndex (0,8,9),true,(321149/1000000)⟩, ⟨areaIndex (0,3,7),true,(313833/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(446877/1000000)⟩, ⟨areaIndex (7,8,9),true,(25079/250000)⟩, ⟨areaIndex (1,4,8),true,(414219/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(15719/125000)⟩, ⟨areaIndex (1,7,8),true,(11939/125000)⟩, ⟨areaIndex (0,1,8),true,(260877/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[25, 419, 13, 30, 26, 424, 17],⟨areaIndex (3,7,9),true,(204473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[33, 416, 14, 444, 27, 0],⟨areaIndex (3,8,9),true,(172759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[401, 23, 424, 16, 360, 418],⟨areaIndex (3,5,7),false,(118997/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[6, 135, 418, 3, 419, 0],⟨areaIndex (3,5,8),false,(159133/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(159133/500000)⟩, ⟨areaIndex (3,5,7),false,(118997/200000)⟩, ⟨areaIndex (3,8,9),true,(172759/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(204473/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(446877/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(313833/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(14003/20000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(321149/1000000)⟩, ⟨areaIndex (1,2,4),false,(758703/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(414219/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(11939/125000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(8553/25000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(400239/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(213059/500000)⟩,
   ⟨areaIndex (3,5,8),false,(159133/500000)⟩, ⟨areaIndex (3,8,9),true,(172759/1000000)⟩]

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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmmStage1
