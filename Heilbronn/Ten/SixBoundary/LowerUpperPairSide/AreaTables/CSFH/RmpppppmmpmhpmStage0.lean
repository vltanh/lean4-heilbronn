module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppmmpmHpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((410779/1000000),(318567/500000)), ((210719/1000000),(114151/200000)), ((639127/1000000),(878879/1000000)), ((368383/500000),(907/1000)), ((639127/1000000),(866667/1000000)), ((771127/1000000),(1)), ((31567/200000),(268019/500000)), ((34797/250000),(3237/6250)), ((103857/250000),(782703/1000000)), ((52151/200000),(635173/1000000)), ((31567/200000),(135863/250000)), ((625393/1000000),(446161/500000)), ((398521/500000),(1)), ((34797/250000),(548559/1000000))]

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
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) false,
   Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (0,3,6) false, Bracket.fact (0,6,8) true,
   Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true, Bracket.fact (3,5,7) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (0,6,9) true,
   Bracket.fact (5,6,9) true, Bracket.fact (6,8,9) false, Bracket.fact (2,6,7) false,
   Bracket.fact (0,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (1,4,6) true,
   Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(393343547/500000000)⟩, ⟨areaIndex (3,4,5),false,(258652544787/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(217365499269/250000000000)⟩,
   ⟨areaIndex (2,3,5),false,(940561189/1000000000)⟩, ⟨areaIndex (1,8,9),false,(366651397319/500000000000)⟩, ⟨areaIndex (1,4,9),false,(22801617103/31250000000)⟩,
   ⟨areaIndex (1,4,5),false,(866667/1000000)⟩, ⟨areaIndex (1,3,5),false,(980403133/1000000000)⟩, ⟨areaIndex (1,3,4),false,(29602784467/62500000000)⟩,
   ⟨areaIndex (1,2,8),false,(116448021/195312500)⟩, ⟨areaIndex (0,5,9),false,(589221/1000000)⟩, ⟨areaIndex (0,4,5),false,(510658396407/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(589221/1000000)⟩, ⟨areaIndex (0,2,9),false,(23220933039/40000000000)⟩, ⟨areaIndex (0,2,4),false,(218465641713/250000000000)⟩,
   ⟨areaIndex (0,2,3),false,(437156780107/500000000000)⟩, ⟨areaIndex (0,1,9),false,(24738782583/40000000000)⟩, ⟨areaIndex (0,1,4),false,(47455662263/62500000000)⟩,
   ⟨areaIndex (0,1,3),false,(79116136883/100000000000)⟩, ⟨areaIndex (0,1,2),false,(83145987/195312500)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(296177535139/1000000000000)⟩,
   ⟨areaIndex (2,3,5),true,(740927838681/1000000000000)⟩, ⟨areaIndex (1,6,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(67634496977/125000000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(150303057489/200000000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(345830116397/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(64491021689/500000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(639127/1000000)⟩, ⟨areaIndex (0,2,3),true,(619126093349/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(18772162087/200000000000)⟩,
   ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (393343547/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (258652544787/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (217365499269/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (940561189/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (366651397319/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (22801617103/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (866667/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (980403133/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (29602784467/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (116448021/195312500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (589221/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (510658396407/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (589221/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (23220933039/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (218465641713/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (437156780107/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (24738782583/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (47455662263/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (79116136883/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (83145987/195312500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (296177535139/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (740927838681/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (67634496977/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (150303057489/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (345830116397/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (64491021689/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (639127/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (619126093349/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (18772162087/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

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

def relation2 : Relation := .fan (1,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,6⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,3,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,2,4,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨2,0,1,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨7,0,1,5,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 1 2 3 5 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 3 1 2 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 4 3 5 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 4 3 5 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 5 1 3 4 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 6 1 2 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 8 1 3 4 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 2 0 5 7 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 1 4 0 5 7 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 1 7 0 2 4 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 3 5 0 4 8 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 4 7 0 1 3 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 4 8 0 1 3 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 5 8 1 3 4 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 7 8 0 2 4 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,1,6,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,3,5,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,4,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,7,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,3,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,5,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (3,5,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (3,5,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (4,5,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((1),[(0,1,7),(0,1,2)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,2,7)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 2) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((1),[(0,1,7),(1,7,8)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms44 : SignedPoly := [((0),[]), ((1),[(1,2,3)]), ((-1),[(0,1,2)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.contact_orders.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (0,1,7) 6

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,4,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (0,8,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (1,2,4) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (2,3,5) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,4,8) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (2,8,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (3,5,7) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (3,5,9) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (4,5,7) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 1 3 0 2 4 5

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 1 3 2 5 7 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 1 4 3 5 7 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 7 9 0 1 2 3

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (2,3,5,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 1 3 0 2 7 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (2,3,7,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 3 5 0 4 7 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (4,5,7,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (0,1,3,7)

def clause72 : Clause := [(relation72.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 23],⟨areaIndex (1,7,8),false,(190277/500000)⟩⟩, .regular ⟨.polynomial 1,[11, 57, 23],⟨areaIndex (0,5,7),false,(403221/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 51, 47],⟨areaIndex (3,4,7),false,(57529/200000)⟩⟩, .regular ⟨.polynomial 3,[78, 71, 76, 73, 22],⟨areaIndex (0,3,6),true,(57373/200000)⟩⟩,
   .regular ⟨.polynomial 4,[80, 67, 78, 73, 21],⟨areaIndex (0,2,5),true,(113/625)⟩⟩, .regular ⟨.polynomial 5,[80, 67, 76, 72, 22],⟨areaIndex (0,3,8),true,(100947/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[75, 65, 1, 68, 17],⟨areaIndex (0,2,8),true,(149323/1000000)⟩⟩, .regular ⟨.polynomial 7,[83, 55, 82, 59, 23],⟨areaIndex (1,2,3),true,(146311/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[83, 55, 82, 59, 15],⟨areaIndex (0,1,4),true,(204739/500000)⟩⟩, .regular ⟨.polynomial 9,[59, 54, 58, 56, 17],⟨areaIndex (1,5,7),true,(1269/5000)⟩⟩,
   .regular ⟨.polynomial 10,[86, 49, 5, 64, 24],⟨areaIndex (1,2,5),true,(279299/1000000)⟩⟩, .regular ⟨.polynomial 11,[87, 45, 4, 63, 24],⟨areaIndex (1,2,8),true,(158009/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(158009/1000000)⟩, ⟨areaIndex (1,2,5),true,(279299/1000000)⟩, ⟨areaIndex (1,5,7),true,(1269/5000)⟩,
   ⟨areaIndex (0,1,4),true,(204739/500000)⟩, ⟨areaIndex (1,2,3),true,(146311/1000000)⟩, ⟨areaIndex (0,2,8),true,(149323/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(100947/1000000)⟩, ⟨areaIndex (0,2,5),true,(113/625)⟩, ⟨areaIndex (0,3,6),true,(57373/200000)⟩,
   ⟨areaIndex (3,4,7),false,(57529/200000)⟩, ⟨areaIndex (0,5,7),false,(403221/1000000)⟩, ⟨areaIndex (1,7,8),false,(190277/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[87, 45, 78, 63, 19],⟨areaIndex (0,3,4),true,(145229/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 42, 62, 55, 20],⟨areaIndex (2,3,7),true,(1399/12500)⟩⟩,
   .regular ⟨.polynomial 14,[5, 40, 77, 59, 20],⟨areaIndex (0,4,7),true,(161759/1000000)⟩⟩, .regular ⟨.polynomial 15,[57, 36, 51, 43, 15],⟨areaIndex (2,5,8),true,(120573/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[88, 38, 72, 6, 14],⟨areaIndex (1,7,9),true,(61443/500000)⟩⟩, .regular ⟨.polynomial 17,[2, 39, 73, 43, 15],⟨areaIndex (4,7,9),true,(101657/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[46, 94, 2, 93, 59, 92, 21],⟨areaIndex (0,1,8),true,(145837/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 83, 53, 94, 71, 13, 34],⟨areaIndex (1,8,9),true,(14131/50000)⟩⟩,
   .regular ⟨.polynomial 20,[49, 82, 43, 7, 48, 5, 31],⟨areaIndex (3,7,8),true,(53359/500000)⟩⟩, .regular ⟨.polynomial 21,[49, 82, 42, 8, 48, 83, 32],⟨areaIndex (3,8,9),true,(140241/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[54, 96, 67, 88, 71, 85, 30],⟨areaIndex (0,5,7),true,(127823/1000000)⟩⟩, .regular ⟨.polynomial 23,[57, 96, 3, 91, 75, 80, 32],⟨areaIndex (0,6,9),true,(10211/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(10211/100000)⟩, ⟨areaIndex (0,5,7),true,(127823/1000000)⟩, ⟨areaIndex (3,8,9),true,(140241/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(53359/500000)⟩, ⟨areaIndex (1,8,9),true,(14131/50000)⟩, ⟨areaIndex (0,1,8),true,(145837/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(101657/1000000)⟩, ⟨areaIndex (1,7,9),true,(61443/500000)⟩, ⟨areaIndex (2,5,8),true,(120573/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(161759/1000000)⟩, ⟨areaIndex (2,3,7),true,(1399/12500)⟩, ⟨areaIndex (0,3,4),true,(145229/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[75, 83, 57, 5, 74, 86, 30],⟨areaIndex (0,3,8),true,(126231/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 77, 47, 101, 81, 14, 35],⟨areaIndex (1,2,7),true,(54147/500000)⟩⟩,
   .regular ⟨.polynomial 26,[48, 17, 82, 73, 84, 71, 31],⟨areaIndex (0,5,7),true,(39179/250000)⟩⟩, .regular ⟨.polynomial 27,[66, 99, 90, 1, 22, 72, 41],⟨areaIndex (1,5,7),true,(275391/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[90, 55, 83, 61, 89, 56, 40],⟨areaIndex (4,8,9),true,(2229/15625)⟩⟩, .regular ⟨.polynomial 29,[104, 55, 95, 74, 103, 61, 36],⟨areaIndex (0,4,7),true,(232783/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[105, 55, 80, 92, 104, 61, 42],⟨areaIndex (1,4,8),true,(15177/62500)⟩⟩, .regular ⟨.polynomial 31,[82, 54, 76, 59, 80, 56, 28],⟨areaIndex (1,5,8),true,(150341/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[101, 55, 95, 67, 27, 56, 34],⟨areaIndex (0,7,8),true,(14693/125000)⟩⟩, .regular ⟨.polynomial 33,[106, 9, 76],⟨areaIndex (0,1,9),true,(28811/100000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 93, 62],⟨areaIndex (0,3,5),true,(312231/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 91, 17],⟨areaIndex (0,4,9),true,(5343/12500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(5343/12500)⟩, ⟨areaIndex (0,3,5),true,(312231/1000000)⟩, ⟨areaIndex (0,1,9),true,(28811/100000)⟩,
   ⟨areaIndex (0,7,8),true,(14693/125000)⟩, ⟨areaIndex (1,5,8),true,(150341/1000000)⟩, ⟨areaIndex (1,4,8),true,(15177/62500)⟩,
   ⟨areaIndex (0,4,7),true,(232783/1000000)⟩, ⟨areaIndex (4,8,9),true,(2229/15625)⟩, ⟨areaIndex (1,5,7),true,(275391/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(39179/250000)⟩, ⟨areaIndex (1,2,7),true,(54147/500000)⟩, ⟨areaIndex (0,3,8),true,(126231/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[3, 92, 56],⟨areaIndex (0,8,9),true,(37943/125000)⟩⟩, .regular ⟨.polynomial 37,[44, 5, 65],⟨areaIndex (1,3,8),false,(737063/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 21, 60],⟨areaIndex (1,5,9),true,(491277/1000000)⟩⟩, .regular ⟨.polynomial 39,[67, 18, 62],⟨areaIndex (3,5,7),true,(146359/500000)⟩⟩,
   .regular ⟨.polynomial 40,[68, 18, 61],⟨areaIndex (3,5,9),true,(326241/1000000)⟩⟩, .regular ⟨.polynomial 41,[66, 12, 62],⟨areaIndex (4,5,9),true,(20541/62500)⟩⟩,
   .support 42 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [114, 61] ⟨areaIndex (0,2,7),true,(162897/1000000)⟩, .support 43 ⟨areaIndex (0,1,7), areaIndex (1,7,8), areaIndex (0,1,8), (1023/1000)⟩ [115, 42] ⟨areaIndex (0,1,8),true,(43803/250000)⟩,
   .regular ⟨.polynomial 44,[120],⟨areaIndex (1,2,3),true,(279/1000)⟩⟩, .regular ⟨.polynomial 45,[108],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 46,[79],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 47,[86],⟨areaIndex (2,3,4),false,(153/500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(43803/250000)⟩, ⟨areaIndex (0,2,7),true,(162897/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(20541/62500)⟩, ⟨areaIndex (3,5,9),true,(326241/1000000)⟩, ⟨areaIndex (3,5,7),true,(146359/500000)⟩,
   ⟨areaIndex (1,5,9),true,(491277/1000000)⟩, ⟨areaIndex (1,3,8),false,(737063/1000000)⟩, ⟨areaIndex (0,8,9),true,(37943/125000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,4,5, false⟩,[67, 101, 116, 121, 111, 95, 87],⟨areaIndex (4,5,6),true,(426913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[64, 35, 114, 6, 111, 86, 80],⟨areaIndex (4,7,8),true,(7049/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[61, 75, 109, 112, 125, 101, 100],⟨areaIndex (1,3,8),true,(55079/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[62, 76, 110, 113, 123, 96, 23],⟨areaIndex (1,7,8),true,(16009/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[63, 77, 111, 114, 117, 84, 12],⟨areaIndex (3,7,8),true,(32343/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[64, 78, 112, 115, 117, 83, 12],⟨areaIndex (3,8,9),true,(169351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[64, 76, 110, 27, 130, 43, 106],⟨areaIndex (1,2,7),true,(75881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[65, 77, 111, 28, 21, 16],⟨areaIndex (1,7,9),true,(61507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[66, 78, 112, 29, 43, 89, 86],⟨areaIndex (3,4,7),true,(101243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[67, 79, 113, 30, 21, 15],⟨areaIndex (4,7,9),true,(59669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[66, 1, 103, 107, 132, 23, 121],⟨areaIndex (0,5,7),true,(172567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[67, 2, 104, 108, 67],⟨areaIndex (1,3,7),false,(139701/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(139701/500000)⟩, ⟨areaIndex (0,5,7),true,(172567/1000000)⟩, ⟨areaIndex (4,7,9),true,(59669/500000)⟩,
   ⟨areaIndex (3,4,7),true,(101243/1000000)⟩, ⟨areaIndex (1,7,9),true,(61507/500000)⟩, ⟨areaIndex (1,2,7),true,(75881/500000)⟩,
   ⟨areaIndex (3,8,9),true,(169351/1000000)⟩, ⟨areaIndex (3,7,8),true,(32343/250000)⟩, ⟨areaIndex (1,7,8),true,(16009/100000)⟩,
   ⟨areaIndex (1,3,8),true,(55079/125000)⟩, ⟨areaIndex (4,7,8),true,(7049/62500)⟩, ⟨areaIndex (4,5,6),true,(426913/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[68, 3, 105, 109, 67, 93],⟨areaIndex (3,5,7),false,(577139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[69, 4, 106, 110, 67, 62],⟨areaIndex (4,5,7),false,(288557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[69, 22, 34, 111, 17, 104],⟨areaIndex (2,3,7),true,(9599/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[70, 91, 31, 12, 18, 105],⟨areaIndex (2,3,8),true,(359467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[26, 11, 12, 113, 116, 104, 98],⟨areaIndex (2,7,9),true,(29117/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[70, 7, 9, 110, 21, 127, 28],⟨areaIndex (0,7,8),true,(133281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[70, 86, 10, 14, 117, 97, 96],⟨areaIndex (3,4,7),true,(116589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,6, false⟩,[20, 95, 51, 3, 135, 63, 127],⟨areaIndex (0,6,8),true,(118771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[21, 96, 52, 4, 21],⟨areaIndex (2,3,8),false,(693427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[22, 97, 53, 5, 21, 70],⟨areaIndex (3,4,8),false,(246557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[1, 17, 105, 7, 138, 66, 2],⟨areaIndex (0,6,7),true,(31177/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 18, 106, 8, 113, 55],⟨areaIndex (2,5,7),true,(5043/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(5043/40000)⟩, ⟨areaIndex (0,6,7),true,(31177/250000)⟩, ⟨areaIndex (3,4,8),false,(246557/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(693427/1000000)⟩, ⟨areaIndex (0,6,8),true,(118771/1000000)⟩, ⟨areaIndex (3,4,7),true,(116589/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(133281/1000000)⟩, ⟨areaIndex (2,7,9),true,(29117/250000)⟩, ⟨areaIndex (2,3,8),true,(359467/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(9599/62500)⟩, ⟨areaIndex (4,5,7),false,(288557/500000)⟩, ⟨areaIndex (3,5,7),false,(577139/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[3, 19, 107, 9, 24, 2],⟨areaIndex (3,4,7),false,(50359/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[75, 99, 1, 111, 113, 103, 32],⟨areaIndex (3,7,9),true,(29487/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[13, 97, 21, 102, 149, 148, 146],⟨areaIndex (0,1,8),true,(27477/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[14, 98, 22, 103, 71, 135, 4],⟨areaIndex (0,6,8),true,(32337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[15, 99, 23, 104, 83, 16],⟨areaIndex (1,3,8),false,(709463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[16, 100, 24, 105, 119, 5],⟨areaIndex (2,5,8),true,(34927/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[16, 101, 28, 103, 79, 5],⟨areaIndex (3,4,8),false,(215867/1000000)⟩⟩, .regular ⟨.polynomial 0,[27, 102],⟨areaIndex (1,3,5),true,(37997/50000)⟩⟩,
   .regular ⟨.polynomial 48,[153, 9, 124],⟨areaIndex (0,1,7),true,(77677/250000)⟩⟩, .regular ⟨.polynomial 49,[51, 137, 23],⟨areaIndex (0,4,9),true,(445121/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 138, 102],⟨areaIndex (0,8,9),true,(319281/1000000)⟩⟩, .regular ⟨.polynomial 51,[28, 128, 121],⟨areaIndex (1,2,4),true,(168881/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(168881/500000)⟩, ⟨areaIndex (0,8,9),true,(319281/1000000)⟩, ⟨areaIndex (0,4,9),true,(445121/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(77677/250000)⟩, ⟨areaIndex (1,3,5),true,(37997/50000)⟩, ⟨areaIndex (3,4,8),false,(215867/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(34927/250000)⟩, ⟨areaIndex (1,3,8),false,(709463/1000000)⟩, ⟨areaIndex (0,6,8),true,(32337/250000)⟩,
   ⟨areaIndex (0,1,8),true,(27477/125000)⟩, ⟨areaIndex (3,7,9),true,(29487/250000)⟩, ⟨areaIndex (3,4,7),false,(50359/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 2,[133, 129, 17],⟨areaIndex (1,3,4),true,(302589/1000000)⟩⟩, .regular ⟨.polynomial 2,[93, 130, 18],⟨areaIndex (1,3,7),false,(33007/125000)⟩⟩,
   .regular ⟨.polynomial 52,[39, 8, 114],⟨areaIndex (2,3,8),false,(168573/250000)⟩⟩, .regular ⟨.polynomial 53,[125, 122, 37],⟨areaIndex (2,4,8),true,(9337/31250)⟩⟩,
   .regular ⟨.polynomial 54,[123, 23, 108],⟨areaIndex (2,8,9),true,(75617/250000)⟩⟩, .regular ⟨.polynomial 55,[117, 36, 112],⟨areaIndex (3,5,7),true,(78843/250000)⟩⟩,
   .regular ⟨.polynomial 56,[118, 36, 111],⟨areaIndex (3,5,9),true,(355351/1000000)⟩⟩, .regular ⟨.polynomial 57,[116, 41, 114],⟨areaIndex (4,5,7),true,(9337/31250)⟩⟩,
   .regular ⟨.polynomial 10,[168, 131, 46, 8, 106],⟨areaIndex (1,2,5),true,(82353/250000)⟩⟩, .regular ⟨.polynomial 58,[135, 128, 30, 15, 6],⟨areaIndex (2,5,7),true,(134011/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[49, 4, 143, 136, 101],⟨areaIndex (2,3,7),true,(160031/1000000)⟩⟩, .regular ⟨.polynomial 59,[50, 4, 15, 135, 48],⟨areaIndex (1,3,9),true,(187229/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(187229/1000000)⟩, ⟨areaIndex (2,3,7),true,(160031/1000000)⟩, ⟨areaIndex (2,5,7),true,(134011/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(82353/250000)⟩, ⟨areaIndex (4,5,7),true,(9337/31250)⟩, ⟨areaIndex (3,5,9),true,(355351/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(78843/250000)⟩, ⟨areaIndex (2,8,9),true,(75617/250000)⟩, ⟨areaIndex (2,4,8),true,(9337/31250)⟩,
   ⟨areaIndex (2,3,8),false,(168573/250000)⟩, ⟨areaIndex (1,3,7),false,(33007/125000)⟩, ⟨areaIndex (1,3,4),true,(302589/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 60,[45, 5, 0, 124, 103],⟨areaIndex (3,8,9),true,(177469/1000000)⟩⟩, .regular ⟨.polynomial 61,[139, 120, 3, 125, 36],⟨areaIndex (2,5,8),true,(140987/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[68, 120, 154, 6, 96],⟨areaIndex (4,7,9),true,(61301/500000)⟩⟩, .regular ⟨.polynomial 24,[14, 158, 132, 24, 19, 161, 105],⟨areaIndex (0,3,8),true,(27521/200000)⟩⟩,
   .regular ⟨.polynomial 62,[139, 175, 163, 55, 54, 15, 107],⟨areaIndex (0,2,4),true,(656769/1000000)⟩⟩, .regular ⟨.polynomial 63,[124, 56, 136, 21, 3, 150, 24],⟨areaIndex (2,5,7),true,(15467/100000)⟩⟩,
   .regular ⟨.polynomial 64,[12, 71, 125, 17, 130, 147, 108],⟨areaIndex (3,7,8),true,(65407/500000)⟩⟩, .regular ⟨.polynomial 27,[142, 22, 166, 48, 57, 148, 117],⟨areaIndex (1,5,7),true,(162451/500000)⟩⟩,
   .regular ⟨.polynomial 28,[166, 13, 21, 137, 22, 132, 116],⟨areaIndex (4,8,9),true,(5523/31250)⟩⟩, .regular ⟨.polynomial 29,[180, 13, 70, 150, 179, 38, 112],⟨areaIndex (0,4,7),true,(126089/500000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 129, 151, 134, 155, 131, 33],⟨areaIndex (1,5,8),true,(180459/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 130, 170, 142, 61, 57, 109],⟨areaIndex (0,7,8),true,(136283/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(136283/1000000)⟩, ⟨areaIndex (1,5,8),true,(180459/1000000)⟩, ⟨areaIndex (0,4,7),true,(126089/500000)⟩,
   ⟨areaIndex (4,8,9),true,(5523/31250)⟩, ⟨areaIndex (1,5,7),true,(162451/500000)⟩, ⟨areaIndex (3,7,8),true,(65407/500000)⟩,
   ⟨areaIndex (2,5,7),true,(15467/100000)⟩, ⟨areaIndex (0,2,4),true,(656769/1000000)⟩, ⟨areaIndex (0,3,8),true,(27521/200000)⟩,
   ⟨areaIndex (4,7,9),true,(61301/500000)⟩, ⟨areaIndex (2,5,8),true,(140987/1000000)⟩, ⟨areaIndex (3,8,9),true,(177469/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 65,[184, 34, 63, 164, 183, 43, 123],⟨areaIndex (1,7,9),true,(159763/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 168, 137],⟨areaIndex (0,3,5),true,(64721/200000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 166, 11],⟨areaIndex (0,4,9),true,(23389/50000)⟩⟩, .regular ⟨.polynomial 36,[3, 167, 131],⟨areaIndex (0,8,9),true,(322283/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[119, 5, 140],⟨areaIndex (1,3,8),false,(141389/200000)⟩⟩, .regular ⟨.polynomial 66,[66, 15, 141],⟨areaIndex (2,3,8),false,(673013/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[142, 11, 137],⟨areaIndex (3,5,7),true,(158407/500000)⟩⟩, .regular ⟨.polynomial 40,[143, 18, 136],⟨areaIndex (3,5,9),true,(363469/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[141, 11, 137],⟨areaIndex (4,5,9),true,(22671/62500)⟩⟩, .support 42 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [36, 136] ⟨areaIndex (0,2,7),true,(181411/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, true⟩,[136, 167, 183, 37, 130, 125],⟨areaIndex (3,5,7),false,(549393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[134, 24, 184, 1, 181, 31, 150],⟨areaIndex (4,7,8),true,(114889/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(114889/1000000)⟩, ⟨areaIndex (3,5,7),false,(549393/1000000)⟩, ⟨areaIndex (0,2,7),true,(181411/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(22671/62500)⟩, ⟨areaIndex (3,5,9),true,(363469/1000000)⟩, ⟨areaIndex (3,5,7),true,(158407/500000)⟩,
   ⟨areaIndex (2,3,8),false,(673013/1000000)⟩, ⟨areaIndex (1,3,8),false,(141389/200000)⟩, ⟨areaIndex (0,8,9),true,(322283/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(23389/50000)⟩, ⟨areaIndex (0,3,5),true,(64721/200000)⟩, ⟨areaIndex (1,7,9),true,(159763/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[131, 145, 179, 182, 195, 35, 40],⟨areaIndex (1,3,8),true,(457163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[132, 146, 180, 183, 40, 166, 17],⟨areaIndex (1,7,8),true,(174881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[133, 147, 181, 184, 187, 55, 7],⟨areaIndex (3,7,8),true,(17257/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[133, 145, 179, 64, 199, 30, 175],⟨areaIndex (1,2,7),true,(159671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[134, 146, 180, 65, 13, 7],⟨areaIndex (4,7,9),true,(32771/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[133, 58, 170, 174, 199, 15, 188],⟨areaIndex (0,5,7),true,(437/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[133, 11, 22, 175, 81, 168],⟨areaIndex (2,3,7),true,(160441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[134, 155, 20, 6, 31, 11],⟨areaIndex (3,8,9),true,(93623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[15, 5, 6, 177, 180, 168, 39],⟨areaIndex (2,7,9),true,(24111/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[134, 4, 20, 174, 54, 191, 17],⟨areaIndex (0,7,8),true,(72503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[134, 150, 21, 8, 45, 161, 160],⟨areaIndex (3,4,7),true,(5979/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[17, 8, 166, 4, 199, 127, 55],⟨areaIndex (0,6,7),true,(64227/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(64227/500000)⟩, ⟨areaIndex (3,4,7),true,(5979/50000)⟩, ⟨areaIndex (0,7,8),true,(72503/500000)⟩,
   ⟨areaIndex (2,7,9),true,(24111/200000)⟩, ⟨areaIndex (3,8,9),true,(93623/500000)⟩, ⟨areaIndex (2,3,7),true,(160441/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(437/2500)⟩, ⟨areaIndex (4,7,9),true,(32771/250000)⟩, ⟨areaIndex (1,2,7),true,(159671/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(17257/125000)⟩, ⟨areaIndex (1,7,8),true,(174881/1000000)⟩, ⟨areaIndex (1,3,8),true,(457163/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[18, 9, 167, 5, 84, 53],⟨areaIndex (3,4,7),false,(242229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[135, 41, 31, 171, 173, 163, 17],⟨areaIndex (3,7,9),true,(12193/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[15, 157, 11, 162, 209, 208, 53],⟨areaIndex (0,1,8),true,(231589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[16, 158, 12, 163, 205, 89, 17],⟨areaIndex (0,2,8),true,(280029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[17, 159, 13, 164, 132, 196, 4],⟨areaIndex (0,6,8),true,(65909/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[18, 160, 14, 165, 144, 51],⟨areaIndex (1,3,8),false,(346591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[19, 161, 15, 166, 180, 36],⟨areaIndex (2,5,8),true,(37901/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[20, 162, 16, 167, 140, 6],⟨areaIndex (3,4,8),false,(212089/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[18, 163],⟨areaIndex (1,3,5),true,(774731/1000000)⟩⟩, .regular ⟨.polynomial 48,[214, 9, 185],⟨areaIndex (0,1,7),true,(157227/500000)⟩⟩,
   .regular ⟨.polynomial 49,[36, 198, 17],⟨areaIndex (0,4,9),true,(238131/500000)⟩⟩, .regular ⟨.polynomial 50,[13, 199, 163],⟨areaIndex (0,8,9),true,(165503/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(165503/500000)⟩, ⟨areaIndex (0,4,9),true,(238131/500000)⟩, ⟨areaIndex (0,1,7),true,(157227/500000)⟩,
   ⟨areaIndex (1,3,5),true,(774731/1000000)⟩, ⟨areaIndex (3,4,8),false,(212089/1000000)⟩, ⟨areaIndex (2,5,8),true,(37901/250000)⟩,
   ⟨areaIndex (1,3,8),false,(346591/500000)⟩, ⟨areaIndex (0,6,8),true,(65909/500000)⟩, ⟨areaIndex (0,2,8),true,(280029/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(231589/1000000)⟩, ⟨areaIndex (3,7,9),true,(12193/100000)⟩, ⟨areaIndex (3,4,7),false,(242229/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 51,[20, 189, 182],⟨areaIndex (1,2,4),true,(345671/1000000)⟩⟩, .regular ⟨.polynomial 2,[194, 190, 14],⟨areaIndex (1,3,4),true,(15279/50000)⟩⟩,
   .regular ⟨.polynomial 52,[99, 7, 174],⟨areaIndex (2,3,8),false,(165599/250000)⟩⟩, .regular ⟨.polynomial 53,[185, 182, 27],⟨areaIndex (2,4,8),true,(300889/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[183, 19, 168],⟨areaIndex (2,8,9),true,(61311/200000)⟩⟩, .regular ⟨.polynomial 55,[177, 26, 172],⟨areaIndex (3,5,7),true,(40507/125000)⟩⟩,
   .regular ⟨.polynomial 56,[178, 22, 171],⟨areaIndex (3,5,9),true,(186623/500000)⟩⟩, .regular ⟨.polynomial 57,[176, 31, 174],⟨areaIndex (4,5,7),true,(300889/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[228, 191, 106, 7, 166],⟨areaIndex (1,2,5),true,(165969/500000)⟩⟩, .regular ⟨.polynomial 13,[108, 3, 202, 195, 160],⟨areaIndex (2,3,7),true,(81251/500000)⟩⟩,
   .regular ⟨.polynomial 59,[109, 3, 13, 194, 107],⟨areaIndex (1,3,9),true,(777/4000)⟩⟩, .regular ⟨.polynomial 60,[34, 4, 0, 183, 162],⟨areaIndex (3,8,9),true,(192471/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(192471/1000000)⟩, ⟨areaIndex (1,3,9),true,(777/4000)⟩, ⟨areaIndex (2,3,7),true,(81251/500000)⟩,
   ⟨areaIndex (1,2,5),true,(165969/500000)⟩, ⟨areaIndex (4,5,7),true,(300889/1000000)⟩, ⟨areaIndex (3,5,9),true,(186623/500000)⟩,
   ⟨areaIndex (3,5,7),true,(40507/125000)⟩, ⟨areaIndex (2,8,9),true,(61311/200000)⟩, ⟨areaIndex (2,4,8),true,(300889/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(165599/250000)⟩, ⟨areaIndex (1,3,4),true,(15279/50000)⟩, ⟨areaIndex (1,2,4),true,(345671/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 67,[13, 178, 212, 39, 166],⟨areaIndex (4,7,9),true,(132423/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 216, 190, 22, 16, 219, 163],⟨areaIndex (0,3,8),true,(17597/125000)⟩⟩,
   .regular ⟨.polynomial 68,[193, 233, 28, 113, 22, 207, 20],⟨areaIndex (0,2,7),true,(189043/1000000)⟩⟩, .regular ⟨.polynomial 63,[182, 114, 194, 18, 20, 208, 21],⟨areaIndex (2,5,7),true,(10107/62500)⟩⟩,
   .regular ⟨.polynomial 27,[199, 18, 223, 36, 114, 205, 174],⟨areaIndex (1,5,7),true,(165201/500000)⟩⟩, .regular ⟨.polynomial 28,[223, 10, 17, 194, 18, 189, 173],⟨areaIndex (4,8,9),true,(186327/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[237, 10, 52, 207, 236, 31, 169],⟨areaIndex (0,4,7),true,(25503/100000)⟩⟩, .regular ⟨.polynomial 31,[17, 186, 208, 191, 212, 188, 30],⟨areaIndex (1,5,8),true,(94367/500000)⟩⟩,
   .regular ⟨.polynomial 65,[240, 30, 119, 220, 239, 35, 179],⟨areaIndex (1,7,9),true,(82139/500000)⟩⟩, .regular ⟨.polynomial 34,[7, 224, 193],⟨areaIndex (0,3,5),true,(40847/125000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 222, 9],⟨areaIndex (0,4,9),true,(480453/1000000)⟩⟩, .regular ⟨.polynomial 69,[13, 202, 44],⟨areaIndex (2,3,8),true,(196779/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(196779/500000)⟩, ⟨areaIndex (0,4,9),true,(480453/1000000)⟩, ⟨areaIndex (0,3,5),true,(40847/125000)⟩,
   ⟨areaIndex (1,7,9),true,(82139/500000)⟩, ⟨areaIndex (1,5,8),true,(94367/500000)⟩, ⟨areaIndex (0,4,7),true,(25503/100000)⟩,
   ⟨areaIndex (4,8,9),true,(186327/1000000)⟩, ⟨areaIndex (1,5,7),true,(165201/500000)⟩, ⟨areaIndex (2,5,7),true,(10107/62500)⟩,
   ⟨areaIndex (0,2,7),true,(189043/1000000)⟩, ⟨areaIndex (0,3,8),true,(17597/125000)⟩, ⟨areaIndex (4,7,9),true,(132423/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 40,[196, 12, 189],⟨areaIndex (3,5,9),true,(378471/1000000)⟩⟩, .regular ⟨.polynomial 41,[194, 7, 190],⟨areaIndex (4,5,9),true,(372327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, true⟩,[188, 219, 235, 28, 182, 177],⟨areaIndex (3,5,7),false,(544751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[186, 17, 236, 12, 233, 23, 202],⟨areaIndex (4,7,8),true,(14389/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[183, 197, 231, 234, 247, 26, 31],⟨areaIndex (1,3,8),true,(230879/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[184, 198, 232, 235, 31, 218, 12],⟨areaIndex (1,7,8),true,(35313/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[185, 199, 233, 236, 239, 43, 24],⟨areaIndex (3,7,8),true,(1749/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[185, 197, 231, 49, 251, 22, 227],⟨areaIndex (1,2,7),true,(16007/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[186, 198, 232, 50, 9, 6],⟨areaIndex (4,7,9),true,(67299/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[185, 46, 222, 226, 251, 11, 240],⟨areaIndex (0,5,7),true,(87711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[185, 206, 14, 5, 23, 9],⟨areaIndex (3,8,9),true,(196681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[41, 4, 5, 228, 231, 219, 30],⟨areaIndex (2,7,9),true,(121651/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(121651/1000000)⟩, ⟨areaIndex (3,8,9),true,(196681/1000000)⟩, ⟨areaIndex (0,5,7),true,(87711/500000)⟩,
   ⟨areaIndex (4,7,9),true,(67299/500000)⟩, ⟨areaIndex (1,2,7),true,(16007/100000)⟩, ⟨areaIndex (3,7,8),true,(1749/12500)⟩,
   ⟨areaIndex (1,7,8),true,(35313/200000)⟩, ⟨areaIndex (1,3,8),true,(230879/500000)⟩, ⟨areaIndex (4,7,8),true,(14389/125000)⟩,
   ⟨areaIndex (3,5,7),false,(544751/1000000)⟩, ⟨areaIndex (4,5,9),true,(372327/1000000)⟩, ⟨areaIndex (3,5,9),true,(378471/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[185, 3, 15, 225, 45, 242, 36],⟨areaIndex (0,7,8),true,(148901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[185, 201, 16, 7, 35, 212, 211],⟨areaIndex (3,4,7),true,(2999/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[135, 210, 43, 14, 137, 189],⟨areaIndex (1,3,8),false,(171849/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[36, 8, 218, 29, 251, 179, 46],⟨areaIndex (0,6,7),true,(129741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[37, 9, 219, 30, 136, 44],⟨areaIndex (3,4,7),false,(6/25)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[187, 33, 25, 223, 225, 215, 16],⟨areaIndex (3,7,9),true,(61767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[15, 209, 11, 214, 261, 260, 44],⟨areaIndex (0,1,8),true,(233409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[16, 210, 12, 215, 183, 247, 3],⟨areaIndex (0,6,8),true,(132369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[17, 211, 13, 216, 230, 28],⟨areaIndex (2,5,8),true,(77049/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[18, 212, 14, 217, 190, 4],⟨areaIndex (3,4,8),false,(211311/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[16, 213],⟨areaIndex (1,3,5),true,(155283/200000)⟩⟩, .regular ⟨.polynomial 48,[264, 7, 235],⟨areaIndex (0,1,7),true,(315741/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(315741/1000000)⟩, ⟨areaIndex (1,3,5),true,(155283/200000)⟩, ⟨areaIndex (3,4,8),false,(211311/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(77049/500000)⟩, ⟨areaIndex (0,6,8),true,(132369/1000000)⟩, ⟨areaIndex (0,1,8),true,(233409/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(61767/500000)⟩, ⟨areaIndex (3,4,7),false,(6/25)⟩, ⟨areaIndex (0,6,7),true,(129741/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(171849/250000)⟩, ⟨areaIndex (3,4,7),true,(2999/25000)⟩, ⟨areaIndex (0,7,8),true,(148901/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 49,[29, 248, 15],⟨areaIndex (0,4,9),true,(120657/250000)⟩⟩, .regular ⟨.polynomial 50,[12, 249, 213],⟨areaIndex (0,8,9),true,(334901/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[18, 239, 232],⟨areaIndex (1,2,4),true,(34607/100000)⟩⟩, .regular ⟨.polynomial 2,[244, 240, 13],⟨areaIndex (1,3,4),true,(7649/25000)⟩⟩,
   .regular ⟨.polynomial 52,[149, 7, 224],⟨areaIndex (2,3,8),false,(329951/500000)⟩⟩, .regular ⟨.polynomial 54,[232, 17, 217],⟨areaIndex (2,8,9),true,(307651/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[226, 23, 221],⟨areaIndex (3,5,7),true,(2037/6250)⟩⟩, .regular ⟨.polynomial 56,[227, 20, 220],⟨areaIndex (3,5,9),true,(382681/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[225, 28, 223],⟨areaIndex (4,5,7),true,(37639/125000)⟩⟩, .regular ⟨.polynomial 10,[277, 240, 155, 6, 215],⟨areaIndex (1,2,5),true,(66413/200000)⟩⟩,
   .regular ⟨.polynomial 13,[157, 3, 251, 244, 209],⟨areaIndex (2,3,7),true,(20379/125000)⟩⟩, .regular ⟨.polynomial 59,[158, 3, 12, 243, 156],⟨areaIndex (1,3,9),true,(7893/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(7893/40000)⟩, ⟨areaIndex (2,3,7),true,(20379/125000)⟩, ⟨areaIndex (1,2,5),true,(66413/200000)⟩,
   ⟨areaIndex (4,5,7),true,(37639/125000)⟩, ⟨areaIndex (3,5,9),true,(382681/1000000)⟩, ⟨areaIndex (3,5,7),true,(2037/6250)⟩,
   ⟨areaIndex (2,8,9),true,(307651/1000000)⟩, ⟨areaIndex (2,3,8),false,(329951/500000)⟩, ⟨areaIndex (1,3,4),true,(7649/25000)⟩,
   ⟨areaIndex (1,2,4),true,(34607/100000)⟩, ⟨areaIndex (0,8,9),true,(334901/1000000)⟩, ⟨areaIndex (0,4,9),true,(120657/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 60,[31, 4, 0, 232, 211],⟨areaIndex (3,8,9),true,(49739/250000)⟩⟩, .regular ⟨.polynomial 67,[12, 227, 261, 35, 215],⟨areaIndex (4,7,9),true,(67471/500000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 265, 239, 19, 15, 268, 212],⟨areaIndex (0,3,8),true,(141193/1000000)⟩⟩, .regular ⟨.polynomial 63,[230, 162, 242, 16, 18, 256, 24],⟨areaIndex (2,5,7),true,(81819/500000)⟩⟩,
   .regular ⟨.polynomial 27,[247, 16, 271, 32, 162, 253, 222],⟨areaIndex (1,5,7),true,(331551/1000000)⟩⟩, .regular ⟨.polynomial 70,[46, 237, 28, 242, 271, 10, 221],⟨areaIndex (4,7,8),true,(28799/250000)⟩⟩,
   .regular ⟨.polynomial 28,[272, 10, 16, 243, 17, 238, 222],⟨areaIndex (4,8,9),true,(37887/200000)⟩⟩, .regular ⟨.polynomial 29,[286, 10, 45, 256, 285, 29, 218],⟨areaIndex (0,4,7),true,(10221/40000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 235, 257, 240, 261, 237, 27],⟨areaIndex (1,5,8),true,(95317/500000)⟩⟩, .regular ⟨.polynomial 65,[289, 27, 168, 269, 288, 33, 228],⟨areaIndex (1,7,9),true,(165659/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 273, 242],⟨areaIndex (0,3,5),true,(327193/1000000)⟩⟩, .regular ⟨.polynomial 35,[3, 271, 9],⟨areaIndex (0,4,9),true,(483467/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(483467/1000000)⟩, ⟨areaIndex (0,3,5),true,(327193/1000000)⟩, ⟨areaIndex (1,7,9),true,(165659/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(95317/500000)⟩, ⟨areaIndex (0,4,7),true,(10221/40000)⟩, ⟨areaIndex (4,8,9),true,(37887/200000)⟩,
   ⟨areaIndex (4,7,8),true,(28799/250000)⟩, ⟨areaIndex (1,5,7),true,(331551/1000000)⟩, ⟨areaIndex (2,5,7),true,(81819/500000)⟩,
   ⟨areaIndex (0,3,8),true,(141193/1000000)⟩, ⟨areaIndex (4,7,9),true,(67471/500000)⟩, ⟨areaIndex (3,8,9),true,(49739/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 69,[13, 251, 41],⟨areaIndex (2,3,8),true,(24747/62500)⟩⟩, .regular ⟨.polynomial 40,[245, 12, 238],⟨areaIndex (3,5,9),true,(96239/250000)⟩⟩,
   .regular ⟨.polynomial 71,[243, 8, 241],⟨areaIndex (4,5,7),true,(75299/250000)⟩⟩, .regular ⟨.polynomial 41,[244, 8, 240],⟨areaIndex (4,5,9),true,(75087/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, true⟩,[238, 269, 285, 28, 232, 227],⟨areaIndex (3,5,7),false,(135789/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[232, 246, 280, 283, 296, 25, 30],⟨areaIndex (1,3,8),true,(462307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[233, 247, 281, 284, 30, 267, 13],⟨areaIndex (1,7,8),true,(177009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[234, 248, 282, 285, 288, 41, 24],⟨areaIndex (3,7,8),true,(17541/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[234, 246, 280, 46, 300, 22, 276],⟨areaIndex (1,2,7),true,(16009/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[235, 247, 281, 47, 9, 5],⟨areaIndex (4,7,9),true,(27113/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[234, 44, 271, 275, 300, 11, 289],⟨areaIndex (0,5,7),true,(10969/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[234, 255, 14, 5, 23, 9],⟨areaIndex (3,8,9),true,(200243/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(200243/1000000)⟩, ⟨areaIndex (0,5,7),true,(10969/62500)⟩, ⟨areaIndex (4,7,9),true,(27113/200000)⟩,
   ⟨areaIndex (1,2,7),true,(16009/100000)⟩, ⟨areaIndex (3,7,8),true,(17541/125000)⟩, ⟨areaIndex (1,7,8),true,(177009/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(462307/1000000)⟩, ⟨areaIndex (3,5,7),false,(135789/250000)⟩, ⟨areaIndex (4,5,9),true,(75087/200000)⟩,
   ⟨areaIndex (4,5,7),true,(75299/250000)⟩, ⟨areaIndex (3,5,9),true,(96239/250000)⟩, ⟨areaIndex (2,3,8),true,(24747/62500)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[45, 4, 5, 277, 280, 268, 30],⟨areaIndex (2,7,9),true,(3051/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[234, 3, 15, 274, 42, 291, 35],⟨areaIndex (0,7,8),true,(149919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[234, 250, 16, 7, 34, 261, 260],⟨areaIndex (3,4,7),true,(15001/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[184, 259, 42, 14, 186, 238],⟨areaIndex (1,3,8),false,(684701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[35, 8, 267, 29, 300, 228, 44],⟨areaIndex (0,6,7),true,(130047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[36, 9, 268, 30, 185, 43],⟨areaIndex (3,4,7),false,(239483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[236, 15, 26, 272, 274, 264, 16],⟨areaIndex (3,7,9),true,(31057/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[14, 258, 11, 263, 310, 309, 43],⟨areaIndex (0,1,8),true,(117021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[15, 259, 12, 264, 232, 296, 3],⟨areaIndex (0,6,8),true,(132537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[16, 260, 13, 265, 279, 29],⟨areaIndex (2,5,8),true,(154881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[17, 261, 14, 266, 239, 4],⟨areaIndex (3,4,8),false,(52771/250000)⟩⟩, .regular ⟨.polynomial 0,[16, 262],⟨areaIndex (1,3,5),true,(776859/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(776859/1000000)⟩, ⟨areaIndex (3,4,8),false,(52771/250000)⟩, ⟨areaIndex (2,5,8),true,(154881/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(132537/1000000)⟩, ⟨areaIndex (0,1,8),true,(117021/500000)⟩, ⟨areaIndex (3,7,9),true,(31057/250000)⟩,
   ⟨areaIndex (3,4,7),false,(239483/1000000)⟩, ⟨areaIndex (0,6,7),true,(130047/1000000)⟩, ⟨areaIndex (1,3,8),false,(684701/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(15001/125000)⟩, ⟨areaIndex (0,7,8),true,(149919/1000000)⟩, ⟨areaIndex (2,7,9),true,(3051/25000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 48,[313, 7, 284],⟨areaIndex (0,1,7),true,(316047/1000000)⟩⟩, .regular ⟨.polynomial 49,[29, 297, 15],⟨areaIndex (0,4,9),true,(48409/100000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 298, 262],⟨areaIndex (0,8,9),true,(335919/1000000)⟩⟩, .regular ⟨.polynomial 51,[18, 288, 281],⟨areaIndex (1,2,4),true,(34609/100000)⟩⟩,
   .regular ⟨.polynomial 2,[293, 289, 13],⟨areaIndex (1,3,4),true,(38251/125000)⟩⟩, .regular ⟨.polynomial 52,[198, 7, 273],⟨areaIndex (2,3,8),false,(659119/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[281, 17, 266],⟨areaIndex (2,8,9),true,(7701/25000)⟩⟩, .regular ⟨.polynomial 55,[275, 23, 270],⟨areaIndex (3,5,7),true,(40791/125000)⟩⟩,
   .regular ⟨.polynomial 56,[276, 20, 269],⟨areaIndex (3,5,9),true,(386243/1000000)⟩⟩, .regular ⟨.polynomial 10,[325, 288, 203, 5, 263],⟨areaIndex (1,2,5),true,(332071/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[205, 2, 299, 292, 257],⟨areaIndex (2,3,7),true,(163149/1000000)⟩⟩, .regular ⟨.polynomial 59,[206, 2, 11, 291, 204],⟨areaIndex (1,3,9),true,(198467/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(198467/1000000)⟩, ⟨areaIndex (2,3,7),true,(163149/1000000)⟩, ⟨areaIndex (1,2,5),true,(332071/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(386243/1000000)⟩, ⟨areaIndex (3,5,7),true,(40791/125000)⟩, ⟨areaIndex (2,8,9),true,(7701/25000)⟩,
   ⟨areaIndex (2,3,8),false,(659119/1000000)⟩, ⟨areaIndex (1,3,4),true,(38251/125000)⟩, ⟨areaIndex (1,2,4),true,(34609/100000)⟩,
   ⟨areaIndex (0,8,9),true,(335919/1000000)⟩, ⟨areaIndex (0,4,9),true,(48409/100000)⟩, ⟨areaIndex (0,1,7),true,(316047/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 60,[30, 3, 0, 280, 259],⟨areaIndex (3,8,9),true,(100479/500000)⟩⟩, .regular ⟨.polynomial 67,[11, 275, 309, 33, 263],⟨areaIndex (4,7,9),true,(135663/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 313, 287, 18, 14, 316, 260],⟨areaIndex (0,3,8),true,(70657/500000)⟩⟩, .regular ⟨.polynomial 63,[278, 210, 290, 15, 17, 304, 23],⟨areaIndex (2,5,7),true,(164449/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[295, 15, 319, 31, 210, 301, 270],⟨areaIndex (1,5,7),true,(331801/1000000)⟩⟩, .regular ⟨.polynomial 70,[45, 285, 27, 290, 319, 9, 269],⟨areaIndex (4,7,8),true,(115499/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[320, 9, 15, 291, 16, 286, 270],⟨areaIndex (4,8,9),true,(190389/1000000)⟩⟩, .regular ⟨.polynomial 29,[334, 40, 44, 304, 333, 28, 266],⟨areaIndex (0,4,7),true,(255629/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 283, 305, 288, 309, 285, 26],⟨areaIndex (1,5,8),true,(23883/125000)⟩⟩, .regular ⟨.polynomial 65,[337, 26, 216, 317, 336, 32, 276],⟨areaIndex (1,7,9),true,(16619/100000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 321, 290],⟨areaIndex (0,3,5),true,(163657/500000)⟩⟩, .regular ⟨.polynomial 35,[3, 319, 9],⟨areaIndex (0,4,9),true,(121073/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(121073/250000)⟩, ⟨areaIndex (0,3,5),true,(163657/500000)⟩, ⟨areaIndex (1,7,9),true,(16619/100000)⟩,
   ⟨areaIndex (1,5,8),true,(23883/125000)⟩, ⟨areaIndex (0,4,7),true,(255629/1000000)⟩, ⟨areaIndex (4,8,9),true,(190389/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(115499/1000000)⟩, ⟨areaIndex (1,5,7),true,(331801/1000000)⟩, ⟨areaIndex (2,5,7),true,(164449/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(70657/500000)⟩, ⟨areaIndex (4,7,9),true,(135663/1000000)⟩, ⟨areaIndex (3,8,9),true,(100479/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 69,[13, 299, 40],⟨areaIndex (2,3,8),true,(396477/1000000)⟩⟩, .regular ⟨.polynomial 40,[293, 12, 286],⟨areaIndex (3,5,9),true,(193479/500000)⟩⟩,
   .regular ⟨.polynomial 71,[291, 8, 289],⟨areaIndex (4,5,7),true,(301499/1000000)⟩⟩, .regular ⟨.polynomial 41,[292, 8, 288],⟨areaIndex (4,5,9),true,(376389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, true⟩,[286, 317, 333, 27, 280, 275],⟨areaIndex (3,5,7),false,(542777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[280, 294, 328, 331, 344, 24, 29],⟨areaIndex (1,3,8),true,(231209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[281, 295, 329, 332, 29, 315, 13],⟨areaIndex (1,7,8),true,(17711/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[282, 296, 330, 333, 336, 40, 23],⟨areaIndex (3,7,8),true,(140411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[282, 294, 328, 45, 348, 22, 324],⟨areaIndex (1,2,7),true,(160091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[283, 295, 329, 46, 9, 5],⟨areaIndex (4,7,9),true,(67923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[282, 43, 319, 323, 348, 11, 337],⟨areaIndex (0,5,7),true,(21941/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[282, 303, 14, 5, 23, 9],⟨areaIndex (3,8,9),true,(201339/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(201339/1000000)⟩, ⟨areaIndex (0,5,7),true,(21941/125000)⟩, ⟨areaIndex (4,7,9),true,(67923/500000)⟩,
   ⟨areaIndex (1,2,7),true,(160091/1000000)⟩, ⟨areaIndex (3,7,8),true,(140411/1000000)⟩, ⟨areaIndex (1,7,8),true,(17711/100000)⟩,
   ⟨areaIndex (1,3,8),true,(231209/500000)⟩, ⟨areaIndex (3,5,7),false,(542777/1000000)⟩, ⟨areaIndex (4,5,9),true,(376389/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(301499/1000000)⟩, ⟨areaIndex (3,5,9),true,(193479/500000)⟩, ⟨areaIndex (2,3,8),true,(396477/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[44, 4, 5, 325, 328, 316, 29],⟨areaIndex (2,7,9),true,(122207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[282, 3, 15, 322, 41, 339, 34],⟨areaIndex (0,7,8),true,(150221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[282, 298, 16, 7, 33, 309, 308],⟨areaIndex (3,4,7),true,(60007/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[232, 307, 41, 14, 234, 286],⟨areaIndex (1,3,8),false,(341927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[34, 8, 315, 29, 348, 276, 43],⟨areaIndex (0,6,7),true,(6507/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[35, 9, 316, 30, 233, 42],⟨areaIndex (3,4,7),false,(239331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[284, 15, 26, 320, 322, 312, 16],⟨areaIndex (3,7,9),true,(62221/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[14, 306, 11, 311, 358, 357, 42],⟨areaIndex (0,1,8),true,(234193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[15, 307, 12, 312, 280, 344, 3],⟨areaIndex (0,6,8),true,(6629/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[16, 308, 13, 313, 327, 29],⟨areaIndex (2,5,8),true,(19391/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[17, 309, 14, 314, 287, 4],⟨areaIndex (3,4,8),false,(8441/40000)⟩⟩, .regular ⟨.polynomial 0,[16, 310],⟨areaIndex (1,3,5),true,(2428/3125)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(2428/3125)⟩, ⟨areaIndex (3,4,8),false,(8441/40000)⟩, ⟨areaIndex (2,5,8),true,(19391/125000)⟩,
   ⟨areaIndex (0,6,8),true,(6629/50000)⟩, ⟨areaIndex (0,1,8),true,(234193/1000000)⟩, ⟨areaIndex (3,7,9),true,(62221/500000)⟩,
   ⟨areaIndex (3,4,7),false,(239331/1000000)⟩, ⟨areaIndex (0,6,7),true,(6507/50000)⟩, ⟨areaIndex (1,3,8),false,(341927/500000)⟩,
   ⟨areaIndex (3,4,7),true,(60007/500000)⟩, ⟨areaIndex (0,7,8),true,(150221/1000000)⟩, ⟨areaIndex (2,7,9),true,(122207/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 48,[361, 7, 332],⟨areaIndex (0,1,7),true,(15807/50000)⟩⟩, .regular ⟨.polynomial 49,[29, 345, 15],⟨areaIndex (0,4,9),true,(19379/40000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 346, 310],⟨areaIndex (0,8,9),true,(336221/1000000)⟩⟩, .regular ⟨.polynomial 2,[340, 336, 12],⟨areaIndex (1,3,4),true,(153007/500000)⟩⟩,
   .regular ⟨.polynomial 52,[245, 6, 320],⟨areaIndex (2,3,8),false,(82359/125000)⟩⟩, .regular ⟨.polynomial 54,[328, 16, 313],⟨areaIndex (2,8,9),true,(308207/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[322, 22, 317],⟨areaIndex (3,5,7),true,(326411/1000000)⟩⟩, .regular ⟨.polynomial 56,[323, 19, 316],⟨areaIndex (3,5,9),true,(387339/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[251, 1, 345, 338, 303],⟨areaIndex (2,3,7),true,(40793/250000)⟩⟩, .regular ⟨.polynomial 59,[252, 1, 9, 337, 250],⟨areaIndex (1,3,9),true,(99407/500000)⟩⟩,
   .regular ⟨.polynomial 60,[28, 2, 0, 326, 305],⟨areaIndex (3,8,9),true,(12597/62500)⟩⟩, .regular ⟨.polynomial 67,[9, 321, 355, 31, 309],⟨areaIndex (4,7,9),true,(67937/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(67937/500000)⟩, ⟨areaIndex (3,8,9),true,(12597/62500)⟩, ⟨areaIndex (1,3,9),true,(99407/500000)⟩,
   ⟨areaIndex (2,3,7),true,(40793/250000)⟩, ⟨areaIndex (3,5,9),true,(387339/1000000)⟩, ⟨areaIndex (3,5,7),true,(326411/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(308207/1000000)⟩, ⟨areaIndex (2,3,8),false,(82359/125000)⟩, ⟨areaIndex (1,3,4),true,(153007/500000)⟩,
   ⟨areaIndex (0,8,9),true,(336221/1000000)⟩, ⟨areaIndex (0,4,9),true,(19379/40000)⟩, ⟨areaIndex (0,1,7),true,(15807/50000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 24,[8, 359, 333, 16, 12, 362, 306],⟨areaIndex (0,3,8),true,(70671/500000)⟩⟩, .regular ⟨.polynomial 63,[324, 256, 336, 13, 15, 350, 21],⟨areaIndex (2,5,7),true,(1647/10000)⟩⟩,
   .regular ⟨.polynomial 27,[341, 13, 365, 29, 256, 347, 316],⟨areaIndex (1,5,7),true,(531/1600)⟩⟩, .regular ⟨.polynomial 70,[43, 331, 25, 336, 365, 8, 315],⟨areaIndex (4,7,8),true,(14447/125000)⟩⟩,
   .regular ⟨.polynomial 28,[366, 8, 13, 337, 14, 332, 316],⟨areaIndex (4,8,9),true,(19067/100000)⟩⟩, .regular ⟨.polynomial 29,[380, 38, 42, 350, 379, 26, 312],⟨areaIndex (0,4,7),true,(51171/200000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 329, 351, 334, 355, 331, 24],⟨areaIndex (1,5,8),true,(47797/250000)⟩⟩, .regular ⟨.polynomial 65,[383, 24, 262, 363, 382, 30, 322],⟨areaIndex (1,7,9),true,(166391/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 367, 336],⟨areaIndex (0,3,5),true,(163671/500000)⟩⟩, .regular ⟨.polynomial 35,[3, 365, 9],⟨areaIndex (0,4,9),true,(484729/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[13, 345, 38],⟨areaIndex (2,3,8),true,(396583/1000000)⟩⟩, .regular ⟨.polynomial 40,[339, 12, 332],⟨areaIndex (3,5,9),true,(12111/31250)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(12111/31250)⟩, ⟨areaIndex (2,3,8),true,(396583/1000000)⟩, ⟨areaIndex (0,4,9),true,(484729/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(163671/500000)⟩, ⟨areaIndex (1,7,9),true,(166391/1000000)⟩, ⟨areaIndex (1,5,8),true,(47797/250000)⟩,
   ⟨areaIndex (0,4,7),true,(51171/200000)⟩, ⟨areaIndex (4,8,9),true,(19067/100000)⟩, ⟨areaIndex (4,7,8),true,(14447/125000)⟩,
   ⟨areaIndex (1,5,7),true,(531/1600)⟩, ⟨areaIndex (2,5,7),true,(1647/10000)⟩, ⟨areaIndex (0,3,8),true,(70671/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 71,[337, 8, 335],⟨areaIndex (4,5,7),true,(37697/125000)⟩⟩, .regular ⟨.polynomial 41,[338, 8, 334],⟨areaIndex (4,5,9),true,(37667/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, true⟩,[332, 363, 379, 25, 326, 321],⟨areaIndex (3,5,7),false,(271331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[326, 340, 374, 377, 390, 23, 27],⟨areaIndex (1,3,8),true,(11561/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[327, 341, 375, 378, 27, 361, 13],⟨areaIndex (1,7,8),true,(177141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[328, 342, 376, 379, 382, 38, 22],⟨areaIndex (3,7,8),true,(35107/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[328, 340, 374, 43, 8, 4],⟨areaIndex (4,7,9),true,(135959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[327, 40, 364, 368, 393, 10, 382],⟨areaIndex (0,5,7),true,(87767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[327, 348, 13, 4, 22, 8],⟨areaIndex (3,8,9),true,(201661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[41, 3, 4, 370, 373, 361, 27],⟨areaIndex (2,7,9),true,(61133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[327, 3, 14, 367, 38, 384, 31],⟨areaIndex (0,7,8),true,(150309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[327, 343, 15, 6, 31, 354, 353],⟨areaIndex (3,4,7),true,(24003/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(24003/200000)⟩, ⟨areaIndex (0,7,8),true,(150309/1000000)⟩, ⟨areaIndex (2,7,9),true,(61133/500000)⟩,
   ⟨areaIndex (3,8,9),true,(201661/1000000)⟩, ⟨areaIndex (0,5,7),true,(87767/500000)⟩, ⟨areaIndex (4,7,9),true,(135959/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(35107/250000)⟩, ⟨areaIndex (1,7,8),true,(177141/1000000)⟩, ⟨areaIndex (1,3,8),true,(11561/25000)⟩,
   ⟨areaIndex (3,5,7),false,(271331/500000)⟩, ⟨areaIndex (4,5,9),true,(37667/100000)⟩, ⟨areaIndex (4,5,7),true,(37697/125000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[277, 352, 38, 13, 279, 331],⟨areaIndex (1,3,8),false,(683587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[32, 7, 360, 28, 393, 321, 40],⟨areaIndex (0,6,7),true,(65083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[33, 8, 361, 29, 278, 39],⟨areaIndex (3,4,7),false,(29911/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[329, 14, 25, 365, 367, 357, 15],⟨areaIndex (3,7,9),true,(62253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[13, 351, 10, 356, 403, 402, 39],⟨areaIndex (0,1,8),true,(117119/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[14, 352, 11, 357, 325, 389, 3],⟨areaIndex (0,6,8),true,(132593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[15, 353, 12, 358, 372, 28],⟨areaIndex (2,5,8),true,(38801/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[16, 354, 13, 359, 332, 4],⟨areaIndex (3,4,8),false,(211007/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[15, 355],⟨areaIndex (1,3,5),true,(776991/1000000)⟩⟩, .regular ⟨.polynomial 48,[406, 7, 377],⟨areaIndex (0,1,7),true,(158083/500000)⟩⟩,
   .regular ⟨.polynomial 49,[28, 390, 15],⟨areaIndex (0,4,9),true,(242407/500000)⟩⟩, .regular ⟨.polynomial 50,[12, 391, 355],⟨areaIndex (0,8,9),true,(336309/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(336309/1000000)⟩, ⟨areaIndex (0,4,9),true,(242407/500000)⟩, ⟨areaIndex (0,1,7),true,(158083/500000)⟩,
   ⟨areaIndex (1,3,5),true,(776991/1000000)⟩, ⟨areaIndex (3,4,8),false,(211007/1000000)⟩, ⟨areaIndex (2,5,8),true,(38801/250000)⟩,
   ⟨areaIndex (0,6,8),true,(132593/1000000)⟩, ⟨areaIndex (0,1,8),true,(117119/500000)⟩, ⟨areaIndex (3,7,9),true,(62253/500000)⟩,
   ⟨areaIndex (3,4,7),false,(29911/125000)⟩, ⟨areaIndex (0,6,7),true,(65083/500000)⟩, ⟨areaIndex (1,3,8),false,(683587/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 2,[385, 381, 12],⟨areaIndex (1,3,4),true,(61203/200000)⟩⟩, .regular ⟨.polynomial 52,[290, 6, 365],⟨areaIndex (2,3,8),false,(164699/250000)⟩⟩,
   .regular ⟨.polynomial 54,[373, 16, 358],⟨areaIndex (2,8,9),true,(154133/500000)⟩⟩, .regular ⟨.polynomial 55,[367, 21, 362],⟨areaIndex (3,5,7),true,(81607/250000)⟩⟩,
   .regular ⟨.polynomial 56,[368, 19, 361],⟨areaIndex (3,5,9),true,(387661/1000000)⟩⟩, .regular ⟨.polynomial 13,[296, 1, 390, 383, 348],⟨areaIndex (2,3,7),true,(163177/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[297, 1, 9, 382, 295],⟨areaIndex (1,3,9),true,(49729/250000)⟩⟩, .regular ⟨.polynomial 60,[27, 2, 0, 371, 350],⟨areaIndex (3,8,9),true,(100861/500000)⟩⟩,
   .regular ⟨.polynomial 67,[9, 366, 400, 30, 354],⟨areaIndex (4,7,9),true,(33993/250000)⟩⟩, .regular ⟨.polynomial 24,[8, 404, 378, 16, 12, 407, 351],⟨areaIndex (0,3,8),true,(2827/20000)⟩⟩,
   .regular ⟨.polynomial 63,[369, 301, 381, 13, 15, 395, 21],⟨areaIndex (2,5,7),true,(164779/1000000)⟩⟩, .regular ⟨.polynomial 27,[386, 13, 410, 74, 301, 392, 361],⟨areaIndex (1,5,7),true,(41487/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(41487/125000)⟩, ⟨areaIndex (2,5,7),true,(164779/1000000)⟩, ⟨areaIndex (0,3,8),true,(2827/20000)⟩,
   ⟨areaIndex (4,7,9),true,(33993/250000)⟩, ⟨areaIndex (3,8,9),true,(100861/500000)⟩, ⟨areaIndex (1,3,9),true,(49729/250000)⟩,
   ⟨areaIndex (2,3,7),true,(163177/1000000)⟩, ⟨areaIndex (3,5,9),true,(387661/1000000)⟩, ⟨areaIndex (3,5,7),true,(81607/250000)⟩,
   ⟨areaIndex (2,8,9),true,(154133/500000)⟩, ⟨areaIndex (2,3,8),false,(164699/250000)⟩, ⟨areaIndex (1,3,4),true,(61203/200000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 70,[42, 376, 25, 381, 410, 8, 360],⟨areaIndex (4,7,8),true,(115629/1000000)⟩⟩, .regular ⟨.polynomial 28,[411, 8, 13, 382, 14, 377, 361],⟨areaIndex (4,8,9),true,(190789/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[425, 37, 41, 395, 424, 26, 357],⟨areaIndex (0,4,7),true,(255913/1000000)⟩⟩, .regular ⟨.polynomial 31,[14, 374, 396, 379, 400, 376, 24],⟨areaIndex (1,5,8),true,(191223/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[428, 24, 307, 408, 427, 30, 367],⟨areaIndex (1,7,9),true,(83229/500000)⟩⟩, .regular ⟨.polynomial 34,[7, 412, 381],⟨areaIndex (0,3,5),true,(6547/20000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 410, 9],⟨areaIndex (0,4,9),true,(96977/200000)⟩⟩, .regular ⟨.polynomial 69,[13, 390, 37],⟨areaIndex (2,3,8),true,(79321/200000)⟩⟩,
   .regular ⟨.polynomial 40,[384, 12, 377],⟨areaIndex (3,5,9),true,(193861/500000)⟩⟩, .regular ⟨.polynomial 71,[382, 8, 380],⟨areaIndex (4,5,7),true,(301629/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[383, 8, 379],⟨areaIndex (4,5,9),true,(376789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, true⟩,[377, 408, 424, 25, 371, 366],⟨areaIndex (3,5,7),false,(542629/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(542629/1000000)⟩, ⟨areaIndex (4,5,9),true,(376789/1000000)⟩, ⟨areaIndex (4,5,7),true,(301629/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(193861/500000)⟩, ⟨areaIndex (2,3,8),true,(79321/200000)⟩, ⟨areaIndex (0,4,9),true,(96977/200000)⟩,
   ⟨areaIndex (0,3,5),true,(6547/20000)⟩, ⟨areaIndex (1,7,9),true,(83229/500000)⟩, ⟨areaIndex (1,5,8),true,(191223/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(255913/1000000)⟩, ⟨areaIndex (4,8,9),true,(190789/1000000)⟩, ⟨areaIndex (4,7,8),true,(115629/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[371, 385, 419, 422, 435, 23, 27],⟨areaIndex (1,3,8),true,(462447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[372, 386, 420, 423, 27, 406, 13],⟨areaIndex (1,7,8),true,(177149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[373, 387, 421, 424, 427, 38, 22],⟨areaIndex (3,7,8),true,(140431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[373, 385, 419, 43, 8, 4],⟨areaIndex (4,7,9),true,(68001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[372, 40, 409, 413, 438, 10, 427],⟨areaIndex (0,5,7),true,(35107/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[372, 393, 13, 4, 22, 8],⟨areaIndex (3,8,9),true,(201753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[41, 3, 4, 415, 418, 406, 27],⟨areaIndex (2,7,9),true,(61143/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[372, 3, 14, 412, 38, 429, 31],⟨areaIndex (0,7,8),true,(150337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[321, 396, 37, 12, 323, 375],⟨areaIndex (1,3,8),false,(136701/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[31, 6, 404, 27, 437, 365, 39],⟨areaIndex (0,6,7),true,(65087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[32, 7, 405, 28, 322, 38],⟨areaIndex (3,4,7),false,(9571/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[373, 13, 24, 409, 411, 401, 14],⟨areaIndex (3,7,9),true,(31131/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(31131/250000)⟩, ⟨areaIndex (3,4,7),false,(9571/40000)⟩, ⟨areaIndex (0,6,7),true,(65087/500000)⟩,
   ⟨areaIndex (1,3,8),false,(136701/200000)⟩, ⟨areaIndex (0,7,8),true,(150337/1000000)⟩, ⟨areaIndex (2,7,9),true,(61143/500000)⟩,
   ⟨areaIndex (3,8,9),true,(201753/1000000)⟩, ⟨areaIndex (0,5,7),true,(35107/200000)⟩, ⟨areaIndex (4,7,9),true,(68001/500000)⟩,
   ⟨areaIndex (3,7,8),true,(140431/1000000)⟩, ⟨areaIndex (1,7,8),true,(177149/1000000)⟩, ⟨areaIndex (1,3,8),true,(462447/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[12, 395, 9, 400, 447, 446, 38],⟨areaIndex (0,1,8),true,(58563/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[13, 396, 10, 401, 369, 433, 3],⟨areaIndex (0,6,8),true,(132597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[14, 397, 11, 402, 416, 27],⟨areaIndex (2,5,8),true,(155227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[15, 398, 12, 403, 376, 4],⟨areaIndex (3,4,8),false,(105501/500000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 399],⟨areaIndex (1,3,5),true,(776999/1000000)⟩⟩, .regular ⟨.polynomial 48,[450, 7, 421],⟨areaIndex (0,1,7),true,(158087/500000)⟩⟩,
   .regular ⟨.polynomial 49,[27, 434, 14],⟨areaIndex (0,4,9),true,(96983/200000)⟩⟩, .regular ⟨.polynomial 50,[11, 435, 399],⟨areaIndex (0,8,9),true,(336337/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[333, 5, 408],⟨areaIndex (2,3,8),false,(658773/1000000)⟩⟩, .regular ⟨.polynomial 54,[416, 14, 401],⟨areaIndex (2,8,9),true,(154143/500000)⟩⟩,
   .regular ⟨.polynomial 55,[410, 19, 405],⟨areaIndex (3,5,7),true,(326431/1000000)⟩⟩, .regular ⟨.polynomial 56,[411, 17, 404],⟨areaIndex (3,5,9),true,(387753/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(387753/1000000)⟩, ⟨areaIndex (3,5,7),true,(326431/1000000)⟩, ⟨areaIndex (2,8,9),true,(154143/500000)⟩,
   ⟨areaIndex (2,3,8),false,(658773/1000000)⟩, ⟨areaIndex (0,8,9),true,(336337/1000000)⟩, ⟨areaIndex (0,4,9),true,(96983/200000)⟩,
   ⟨areaIndex (0,1,7),true,(158087/500000)⟩, ⟨areaIndex (1,3,5),true,(776999/1000000)⟩, ⟨areaIndex (3,4,8),false,(105501/500000)⟩,
   ⟨areaIndex (2,5,8),true,(155227/1000000)⟩, ⟨areaIndex (0,6,8),true,(132597/1000000)⟩, ⟨areaIndex (0,1,8),true,(58563/250000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 13,[339, 1, 433, 426, 391],⟨areaIndex (2,3,7),true,(81589/500000)⟩⟩, .regular ⟨.polynomial 59,[340, 1, 8, 425, 338],⟨areaIndex (1,3,9),true,(39789/200000)⟩⟩,
   .regular ⟨.polynomial 60,[25, 2, 0, 414, 393],⟨areaIndex (3,8,9),true,(201771/1000000)⟩⟩, .regular ⟨.polynomial 67,[8, 409, 443, 28, 397],⟨areaIndex (4,7,9),true,(136007/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[51, 447, 421, 15, 11, 450, 394],⟨areaIndex (0,3,8),true,(17669/125000)⟩⟩, .regular ⟨.polynomial 63,[412, 344, 424, 12, 14, 438, 20],⟨areaIndex (2,5,7),true,(164803/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[429, 12, 453, 117, 344, 435, 404],⟨areaIndex (1,5,7),true,(165951/500000)⟩⟩, .regular ⟨.polynomial 70,[40, 419, 23, 424, 453, 8, 403],⟨areaIndex (4,7,8),true,(115643/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[454, 8, 12, 425, 13, 420, 404],⟨areaIndex (4,8,9),true,(190823/1000000)⟩⟩, .regular ⟨.polynomial 29,[468, 35, 39, 438, 467, 69, 400],⟨areaIndex (0,4,7),true,(255951/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[57, 417, 439, 422, 443, 419, 23],⟨areaIndex (1,5,8),true,(191233/1000000)⟩⟩, .regular ⟨.polynomial 65,[471, 23, 350, 451, 470, 28, 410],⟨areaIndex (1,7,9),true,(166479/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(166479/1000000)⟩, ⟨areaIndex (1,5,8),true,(191233/1000000)⟩, ⟨areaIndex (0,4,7),true,(255951/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(190823/1000000)⟩, ⟨areaIndex (4,7,8),true,(115643/1000000)⟩, ⟨areaIndex (1,5,7),true,(165951/500000)⟩,
   ⟨areaIndex (2,5,7),true,(164803/1000000)⟩, ⟨areaIndex (0,3,8),true,(17669/125000)⟩, ⟨areaIndex (4,7,9),true,(136007/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(201771/1000000)⟩, ⟨areaIndex (1,3,9),true,(39789/200000)⟩, ⟨areaIndex (2,3,7),true,(81589/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 34,[7, 455, 424],⟨areaIndex (0,3,5),true,(40919/125000)⟩⟩, .regular ⟨.polynomial 35,[3, 453, 9],⟨areaIndex (0,4,9),true,(242479/500000)⟩⟩,
   .regular ⟨.polynomial 69,[13, 433, 35],⟨areaIndex (2,3,8),true,(396609/1000000)⟩⟩, .regular ⟨.polynomial 40,[427, 12, 420],⟨areaIndex (3,5,9),true,(387771/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[425, 8, 423],⟨areaIndex (4,5,7),true,(301643/1000000)⟩⟩, .regular ⟨.polynomial 41,[426, 8, 422],⟨areaIndex (4,5,9),true,(376823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, true⟩,[420, 451, 467, 24, 414, 409],⟨areaIndex (3,5,7),false,(542619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[414, 428, 462, 465, 478, 66, 26],⟨areaIndex (1,3,8),true,(28903/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[415, 429, 463, 466, 26, 449, 13],⟨areaIndex (1,7,8),true,(2768/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[415, 427, 461, 40, 7, 3],⟨areaIndex (4,7,9),true,(136019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[414, 82, 451, 455, 480, 9, 469],⟨areaIndex (0,5,7),true,(10971/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[414, 435, 12, 3, 21, 7],⟨areaIndex (3,8,9),true,(10089/50000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(10089/50000)⟩, ⟨areaIndex (0,5,7),true,(10971/62500)⟩, ⟨areaIndex (4,7,9),true,(136019/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(2768/15625)⟩, ⟨areaIndex (1,3,8),true,(28903/62500)⟩, ⟨areaIndex (3,5,7),false,(542619/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(376823/1000000)⟩, ⟨areaIndex (4,5,7),true,(301643/1000000)⟩, ⟨areaIndex (3,5,9),true,(387771/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(396609/1000000)⟩, ⟨areaIndex (0,4,9),true,(242479/500000)⟩, ⟨areaIndex (0,3,5),true,(40919/125000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[39, 45, 3, 457, 460, 448, 26],⟨areaIndex (2,7,9),true,(30573/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[414, 3, 13, 454, 36, 471, 29],⟨areaIndex (0,7,8),true,(75173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[363, 438, 35, 11, 365, 417],⟨areaIndex (1,3,8),false,(17087/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[30, 48, 446, 26, 479, 407, 37],⟨areaIndex (0,6,7),true,(2034/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[31, 49, 447, 27, 364, 36],⟨areaIndex (3,4,7),false,(239271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[10, 436, 50, 441, 488, 487, 35],⟨areaIndex (0,1,8),true,(46851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[11, 437, 51, 442, 410, 474, 2],⟨areaIndex (0,6,8),true,(66299/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[12, 438, 52, 443, 457, 25],⟨areaIndex (2,5,8),true,(77617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[13, 439, 53, 444, 417, 3],⟨areaIndex (3,4,8),false,(211001/1000000)⟩⟩, .regular ⟨.polynomial 0,[12, 440],⟨areaIndex (1,3,5),true,(388501/500000)⟩⟩,
   .regular ⟨.polynomial 48,[491, 6, 462],⟨areaIndex (0,1,7),true,(19761/62500)⟩⟩, .regular ⟨.polynomial 49,[25, 475, 13],⟨areaIndex (0,4,9),true,(48497/100000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(48497/100000)⟩, ⟨areaIndex (0,1,7),true,(19761/62500)⟩, ⟨areaIndex (1,3,5),true,(388501/500000)⟩,
   ⟨areaIndex (3,4,8),false,(211001/1000000)⟩, ⟨areaIndex (2,5,8),true,(77617/500000)⟩, ⟨areaIndex (0,6,8),true,(66299/500000)⟩,
   ⟨areaIndex (0,1,8),true,(46851/200000)⟩, ⟨areaIndex (3,4,7),false,(239271/1000000)⟩, ⟨areaIndex (0,6,7),true,(2034/15625)⟩,
   ⟨areaIndex (1,3,8),false,(17087/25000)⟩, ⟨areaIndex (0,7,8),true,(75173/500000)⟩, ⟨areaIndex (2,7,9),true,(30573/250000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 1,[13, 476, 442],⟨areaIndex (0,5,9),true,(5649/15625)⟩⟩, .regular ⟨.polynomial 50,[11, 477, 441],⟨areaIndex (0,8,9),true,(168173/500000)⟩⟩,
   .regular ⟨.polynomial 52,[375, 6, 450],⟨areaIndex (2,3,8),false,(329383/500000)⟩⟩, .regular ⟨.polynomial 54,[458, 14, 443],⟨areaIndex (2,8,9),true,(77073/250000)⟩⟩,
   .regular ⟨.polynomial 56,[452, 16, 445],⟨areaIndex (3,5,9),true,(19389/50000)⟩⟩, .regular ⟨.polynomial 59,[380, 0, 7, 465, 378],⟨areaIndex (1,3,9),true,(99477/500000)⟩⟩,
   .regular ⟨.polynomial 60,[22, 1, 0, 454, 433],⟨areaIndex (3,8,9),true,(40357/200000)⟩⟩, .regular ⟨.polynomial 67,[7, 449, 483, 25, 437],⟨areaIndex (4,7,9),true,(136021/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[91, 487, 461, 14, 10, 490, 434],⟨areaIndex (0,3,8),true,(141353/1000000)⟩⟩, .regular ⟨.polynomial 63,[452, 384, 464, 11, 13, 478, 18],⟨areaIndex (2,5,7),true,(16481/100000)⟩⟩,
   .regular ⟨.polynomial 27,[469, 11, 493, 157, 384, 475, 444],⟨areaIndex (1,5,7),true,(5186/15625)⟩⟩, .regular ⟨.polynomial 70,[37, 459, 21, 464, 493, 48, 443],⟨areaIndex (4,7,8),true,(2313/20000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(2313/20000)⟩, ⟨areaIndex (1,5,7),true,(5186/15625)⟩, ⟨areaIndex (2,5,7),true,(16481/100000)⟩,
   ⟨areaIndex (0,3,8),true,(141353/1000000)⟩, ⟨areaIndex (4,7,9),true,(136021/1000000)⟩, ⟨areaIndex (3,8,9),true,(40357/200000)⟩,
   ⟨areaIndex (1,3,9),true,(99477/500000)⟩, ⟨areaIndex (3,5,9),true,(19389/50000)⟩, ⟨areaIndex (2,8,9),true,(77073/250000)⟩,
   ⟨areaIndex (2,3,8),false,(329383/500000)⟩, ⟨areaIndex (0,8,9),true,(168173/500000)⟩, ⟨areaIndex (0,5,9),true,(5649/15625)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 28,[494, 7, 10, 465, 12, 460, 444],⟨areaIndex (4,8,9),true,(95419/500000)⟩⟩, .regular ⟨.polynomial 29,[508, 32, 36, 478, 507, 109, 440],⟨areaIndex (0,4,7),true,(255961/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 493, 462],⟨areaIndex (0,3,5),true,(327353/1000000)⟩⟩, .regular ⟨.polynomial 35,[1, 491, 7],⟨areaIndex (0,4,9),true,(242491/500000)⟩⟩,
   .regular ⟨.polynomial 40,[464, 9, 457],⟨areaIndex (3,5,9),true,(77557/200000)⟩⟩, .regular ⟨.polynomial 71,[462, 5, 460],⟨areaIndex (4,5,7),true,(6033/20000)⟩⟩,
   .regular ⟨.polynomial 41,[463, 5, 459],⟨areaIndex (4,5,9),true,(188419/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[450, 464, 498, 501, 20, 484, 8],⟨areaIndex (1,7,8),true,(177153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[450, 462, 496, 33, 4, 1],⟨areaIndex (4,7,9),true,(5441/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[30, 78, 1, 490, 493, 481, 17],⟨areaIndex (2,7,9),true,(61147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[19, 79, 477, 57, 510, 438, 27],⟨areaIndex (0,6,7),true,(130177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[20, 80, 478, 58, 395, 26],⟨areaIndex (3,4,7),false,(23927/100000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(23927/100000)⟩, ⟨areaIndex (0,6,7),true,(130177/1000000)⟩, ⟨areaIndex (2,7,9),true,(61147/500000)⟩,
   ⟨areaIndex (4,7,9),true,(5441/40000)⟩, ⟨areaIndex (1,7,8),true,(177153/1000000)⟩, ⟨areaIndex (4,5,9),true,(188419/500000)⟩,
   ⟨areaIndex (4,5,7),true,(6033/20000)⟩, ⟨areaIndex (3,5,9),true,(77557/200000)⟩, ⟨areaIndex (0,4,9),true,(242491/500000)⟩,
   ⟨areaIndex (0,3,5),true,(327353/1000000)⟩, ⟨areaIndex (0,4,7),true,(255961/1000000)⟩, ⟨areaIndex (4,8,9),true,(95419/500000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[446, 6, 14, 482, 484, 474, 7],⟨areaIndex (3,7,9),true,(12453/100000)⟩⟩, .regular ⟨.polynomial 48,[518, 2, 489],⟨areaIndex (0,1,7),true,(316177/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 502, 5],⟨areaIndex (0,4,9),true,(242493/500000)⟩⟩, .regular ⟨.polynomial 67,[0, 469, 503, 8, 457],⟨areaIndex (4,7,9),true,(68013/500000)⟩⟩,
   .regular ⟨.polynomial 29,[523, 10, 13, 493, 522, 124, 455],⟨areaIndex (0,4,7),true,(127983/500000)⟩⟩, .regular ⟨.polynomial 31,[112, 472, 494, 477, 498, 474, 5],⟨areaIndex (1,5,8),true,(191237/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[526, 5, 405, 506, 525, 8, 465],⟨areaIndex (1,7,9),true,(20811/125000)⟩⟩, .regular ⟨.polynomial 72,[469, 5, 500],⟨areaIndex (0,3,7),false,(76397/200000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 508, 4],⟨areaIndex (0,4,9),true,(7578/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[472, 506, 521, 526, 509, 2, 11],⟨areaIndex (6,7,9),true,(115453/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (6,7,9),true,(115453/1000000)⟩, ⟨areaIndex (0,4,9),true,(7578/15625)⟩, ⟨areaIndex (0,3,7),false,(76397/200000)⟩,
   ⟨areaIndex (1,7,9),true,(20811/125000)⟩, ⟨areaIndex (1,5,8),true,(191237/1000000)⟩, ⟨areaIndex (0,4,7),true,(127983/500000)⟩,
   ⟨areaIndex (4,7,9),true,(68013/500000)⟩, ⟨areaIndex (0,4,9),true,(242493/500000)⟩, ⟨areaIndex (0,1,7),true,(316177/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(12453/100000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(316177/1000000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),false,(76397/200000)⟩, ⟨areaIndex (0,3,8),true,(141353/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(7578/15625)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(5649/15625)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(61203/200000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(191237/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(326431/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(426913/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(115453/1000000)⟩]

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
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhpmStage0
