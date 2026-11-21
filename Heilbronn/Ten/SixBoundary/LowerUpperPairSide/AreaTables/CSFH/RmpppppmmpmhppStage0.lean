module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppmmpmHpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhppStage0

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
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,3,6) false, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true,
   Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true, Bracket.fact (3,5,7) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) false,
   Bracket.fact (5,6,9) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (0,6,9) true, Bracket.fact (1,4,6) true, Bracket.fact (0,6,7) true,
   Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(393343547/500000000)⟩, ⟨areaIndex (2,4,9),false,(360873/1000000)⟩, ⟨areaIndex (2,4,5),false,(217365499269/250000000000)⟩,
   ⟨areaIndex (1,8,9),false,(366651397319/500000000000)⟩, ⟨areaIndex (1,4,9),false,(22801617103/31250000000)⟩, ⟨areaIndex (1,4,5),false,(866667/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(980403133/1000000000)⟩, ⟨areaIndex (1,3,4),false,(29602784467/62500000000)⟩, ⟨areaIndex (0,5,9),false,(589221/1000000)⟩,
   ⟨areaIndex (0,5,6),false,(157922423199/500000000000)⟩, ⟨areaIndex (0,4,9),false,(824599957197/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(510658396407/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(589221/1000000)⟩, ⟨areaIndex (0,3,4),false,(380873906651/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(23220933039/40000000000)⟩,
   ⟨areaIndex (0,2,5),false,(517853963259/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(218465641713/250000000000)⟩, ⟨areaIndex (0,2,3),false,(437156780107/500000000000)⟩,
   ⟨areaIndex (0,1,9),false,(24738782583/40000000000)⟩, ⟨areaIndex (0,1,7),false,(498273473243/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(67260166371/200000000000)⟩,
   ⟨areaIndex (0,1,3),false,(79116136883/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(740927838681/1000000000000)⟩, ⟨areaIndex (2,3,4),true,(16264798299/125000000000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(67634496977/125000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(150303057489/200000000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(345830116397/1000000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(279/1000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩]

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
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (360873/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (589221/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,6) false false
      [((1),[5, 6]), ((-1),[0, 6])] (157922423199/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (824599957197/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (380873906651/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (517853963259/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (498273473243/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (67260166371/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (740927838681/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (16264798299/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (67634496977/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨6,0,2,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,0,1,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 4 3 5 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 4 3 5 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 4 0 5 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 7 0 2 4 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 0 3 4 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 3 5 0 4 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 4 7 0 1 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 8 0 1 3 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 0 2 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,2,6,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,4,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,7,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,2,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (4,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((1),[(0,1,7),(1,7,8)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[(0,2,7),(0,2,5)]), ((-1023/1000),[(0,2,7)]), ((-1023/1000),[(2,5,7)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 7) (c := 8) (d := 5) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,2,5) 6

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,9) 6

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,4,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (0,8,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,2,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,3,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,8,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (3,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (3,5,9) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (4,5,7) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨0,2,5,6,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 8 1 3 4 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 1 3 2 5 7 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 1 4 3 5 7 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 5 8 1 3 4 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 8 0 2 3 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,2,5,6)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,3,5,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 3 5 0 4 7 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,4,7,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (4,5,7,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 26],⟨areaIndex (1,7,8),false,(190277/500000)⟩⟩, .regular ⟨.polynomial 1,[17, 69, 44],⟨areaIndex (0,4,7),false,(501863/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 59, 27],⟨areaIndex (0,5,7),false,(403221/1000000)⟩⟩, .regular ⟨.polynomial 3,[80, 53, 79, 56, 9],⟨areaIndex (0,1,4),true,(204739/500000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 53, 55, 54, 11],⟨areaIndex (1,5,7),true,(1269/5000)⟩⟩, .regular ⟨.polynomial 5,[77, 48, 73, 52, 21],⟨areaIndex (2,3,7),true,(115401/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[83, 44, 73, 59, 12],⟨areaIndex (0,3,4),true,(145229/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 38, 71, 56, 12],⟨areaIndex (0,4,7),true,(161759/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 32, 48, 41, 8],⟨areaIndex (2,5,8),true,(120573/1000000)⟩⟩, .regular ⟨.polynomial 9,[78, 36, 67, 50, 18],⟨areaIndex (2,6,9),true,(54767/500000)⟩⟩,
   .regular ⟨.polynomial 10,[84, 53, 78, 59, 8],⟨areaIndex (1,2,7),true,(51701/500000)⟩⟩, .regular ⟨.polynomial 11,[85, 36, 68, 6, 8],⟨areaIndex (1,7,9),true,(61443/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(61443/500000)⟩, ⟨areaIndex (1,2,7),true,(51701/500000)⟩, ⟨areaIndex (2,6,9),true,(54767/500000)⟩,
   ⟨areaIndex (2,5,8),true,(120573/1000000)⟩, ⟨areaIndex (0,4,7),true,(161759/1000000)⟩, ⟨areaIndex (0,3,4),true,(145229/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(115401/1000000)⟩, ⟨areaIndex (1,5,7),true,(1269/5000)⟩, ⟨areaIndex (0,1,4),true,(204739/500000)⟩,
   ⟨areaIndex (0,5,7),false,(403221/1000000)⟩, ⟨areaIndex (0,4,7),false,(501863/1000000)⟩, ⟨areaIndex (1,7,8),false,(190277/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[4, 37, 69, 43, 9],⟨areaIndex (4,7,9),true,(101657/1000000)⟩⟩, .regular ⟨.polynomial 13,[47, 76, 39, 6, 46, 5, 24],⟨areaIndex (3,7,8),true,(53359/500000)⟩⟩,
   .regular ⟨.polynomial 14,[47, 76, 38, 7, 46, 77, 25],⟨areaIndex (3,8,9),true,(140241/1000000)⟩⟩, .regular ⟨.polynomial 15,[40, 11, 72, 65, 75, 64, 19],⟨areaIndex (0,5,7),true,(39179/250000)⟩⟩,
   .regular ⟨.polynomial 16,[60, 90, 80, 5, 86, 65, 32],⟨areaIndex (1,5,7),true,(7107/25000)⟩⟩, .regular ⟨.polynomial 17,[10, 8, 53, 87, 80, 63, 19],⟨areaIndex (0,3,8),true,(129233/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[81, 50, 74, 56, 80, 51, 30],⟨areaIndex (4,8,9),true,(2229/15625)⟩⟩, .regular ⟨.polynomial 19,[96, 50, 86, 68, 95, 56, 25],⟨areaIndex (0,4,7),true,(232783/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[97, 50, 72, 83, 96, 56, 32],⟨areaIndex (1,4,8),true,(15177/62500)⟩⟩, .regular ⟨.polynomial 21,[92, 47, 85, 60, 91, 49, 23],⟨areaIndex (0,7,8),true,(133917/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[91, 80, 12],⟨areaIndex (0,2,9),true,(147767/500000)⟩⟩, .regular ⟨.polynomial 23,[5, 84, 56],⟨areaIndex (0,3,5),true,(315233/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(315233/1000000)⟩, ⟨areaIndex (0,2,9),true,(147767/500000)⟩, ⟨areaIndex (0,7,8),true,(133917/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(15177/62500)⟩, ⟨areaIndex (0,4,7),true,(232783/1000000)⟩, ⟨areaIndex (4,8,9),true,(2229/15625)⟩,
   ⟨areaIndex (0,3,8),true,(129233/1000000)⟩, ⟨areaIndex (1,5,7),true,(7107/25000)⟩, ⟨areaIndex (0,5,7),true,(39179/250000)⟩,
   ⟨areaIndex (3,8,9),true,(140241/1000000)⟩, ⟨areaIndex (3,7,8),true,(53359/500000)⟩, ⟨areaIndex (4,7,9),true,(101657/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[4, 81, 11],⟨areaIndex (0,4,9),true,(5343/12500)⟩⟩, .regular ⟨.polynomial 25,[9, 82, 50],⟨areaIndex (0,5,9),true,(85679/250000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 83, 48],⟨areaIndex (0,8,9),true,(319917/1000000)⟩⟩, .regular ⟨.polynomial 27,[16, 76, 70],⟨areaIndex (1,2,4),true,(144701/500000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 16, 53],⟨areaIndex (1,5,9),true,(250083/500000)⟩⟩, .regular ⟨.polynomial 29,[62, 15, 55],⟨areaIndex (3,5,7),true,(146359/500000)⟩⟩,
   .regular ⟨.polynomial 30,[63, 15, 54],⟨areaIndex (3,5,9),true,(326241/1000000)⟩⟩, .regular ⟨.polynomial 31,[61, 12, 55],⟨areaIndex (4,5,9),true,(20541/62500)⟩⟩,
   .support 32 ⟨areaIndex (0,1,7), areaIndex (1,7,8), areaIndex (0,1,8), (1023/1000)⟩ [106, 31] ⟨areaIndex (0,1,8),true,(43803/250000)⟩, .support 33 ⟨areaIndex (0,2,7), areaIndex (0,2,5), areaIndex (2,5,7), (1023/1000)⟩ [101, 48] ⟨areaIndex (2,5,7),true,(137767/1000000)⟩,
   .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [6, 41] ⟨areaIndex (1,2,3),true,(15541/100000)⟩, .regular ⟨.polynomial 35,[73],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,3),true,(15541/100000)⟩, ⟨areaIndex (2,5,7),true,(137767/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(43803/250000)⟩, ⟨areaIndex (4,5,9),true,(20541/62500)⟩, ⟨areaIndex (3,5,9),true,(326241/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(146359/500000)⟩, ⟨areaIndex (1,5,9),true,(250083/500000)⟩, ⟨areaIndex (1,2,4),true,(144701/500000)⟩,
   ⟨areaIndex (0,8,9),true,(319917/1000000)⟩, ⟨areaIndex (0,5,9),true,(85679/250000)⟩, ⟨areaIndex (0,4,9),true,(5343/12500)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[80],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[58, 88, 103, 111, 14, 91, 82],⟨areaIndex (2,7,9),true,(116807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[57, 86, 97, 113, 15, 92, 0],⟨areaIndex (2,6,9),true,(27049/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[56, 33, 105, 107, 102, 81, 75],⟨areaIndex (4,7,8),true,(7049/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,5, true⟩,[56, 83, 20, 108, 110, 104],⟨areaIndex (0,5,7),true,(81699/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[57, 84, 21, 109, 54, 4],⟨areaIndex (3,4,7),false,(239327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,5, true⟩,[58, 85, 22, 110, 54, 6, 80],⟨areaIndex (3,5,7),false,(553909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[57, 4, 101, 112, 113, 17],⟨areaIndex (0,5,6),true,(99599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,4,9, false⟩,[58, 5, 102, 113, 54, 45],⟨areaIndex (4,6,9),false,(61821/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[56, 75, 106, 108, 119, 94, 28],⟨areaIndex (1,7,8),true,(161709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[57, 76, 107, 109, 112, 83, 16],⟨areaIndex (3,7,8),true,(32343/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[58, 77, 108, 110, 112, 82, 16],⟨areaIndex (3,8,9),true,(169351/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(169351/1000000)⟩, ⟨areaIndex (3,7,8),true,(32343/250000)⟩, ⟨areaIndex (1,7,8),true,(161709/1000000)⟩,
   ⟨areaIndex (4,6,9),false,(61821/100000)⟩, ⟨areaIndex (0,5,6),true,(99599/1000000)⟩, ⟨areaIndex (3,5,7),false,(553909/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(239327/1000000)⟩, ⟨areaIndex (0,5,7),true,(81699/500000)⟩, ⟨areaIndex (4,7,8),true,(7049/62500)⟩,
   ⟨areaIndex (2,6,9),true,(27049/200000)⟩, ⟨areaIndex (2,7,9),true,(116807/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[56, 73, 105, 7, 68, 66],⟨areaIndex (0,1,7),false,(476317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[57, 74, 106, 8, 122, 20],⟨areaIndex (1,7,9),true,(6149/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[58, 75, 107, 9, 43, 88, 85],⟨areaIndex (3,4,7),true,(101243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[59, 76, 108, 10, 26, 19],⟨areaIndex (4,7,9),true,(59669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[59, 1, 101, 103, 128, 28, 116],⟨areaIndex (0,5,7),true,(43289/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[60, 2, 102, 104, 60],⟨areaIndex (1,3,7),false,(139701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[58, 2, 4, 103, 21, 117, 27],⟨areaIndex (0,7,8),true,(16921/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[58, 77, 5, 9, 108, 91, 90],⟨areaIndex (3,4,7),true,(116589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[13, 82, 9, 89, 133, 132, 130],⟨areaIndex (0,1,8),true,(45027/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[14, 83, 10, 90, 63, 3],⟨areaIndex (1,3,8),false,(6981/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[15, 84, 11, 91, 104, 24],⟨areaIndex (2,5,8),true,(14753/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[14, 82, 7, 88, 31, 114, 113],⟨areaIndex (1,2,7),true,(24509/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(24509/200000)⟩, ⟨areaIndex (2,5,8),true,(14753/100000)⟩, ⟨areaIndex (1,3,8),false,(6981/10000)⟩,
   ⟨areaIndex (0,1,8),true,(45027/200000)⟩, ⟨areaIndex (3,4,7),true,(116589/1000000)⟩, ⟨areaIndex (0,7,8),true,(16921/125000)⟩,
   ⟨areaIndex (1,3,7),false,(139701/500000)⟩, ⟨areaIndex (0,5,7),true,(43289/250000)⟩, ⟨areaIndex (4,7,9),true,(59669/500000)⟩,
   ⟨areaIndex (3,4,7),true,(101243/1000000)⟩, ⟨areaIndex (1,7,9),true,(6149/50000)⟩, ⟨areaIndex (0,1,7),false,(476317/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 0,[14, 86],⟨areaIndex (1,3,5),true,(761559/1000000)⟩⟩, .regular ⟨.polynomial 37,[130, 17, 102],⟨areaIndex (0,2,5),true,(285599/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[131, 120, 23],⟨areaIndex (0,2,9),true,(64249/200000)⟩⟩, .regular ⟨.polynomial 39,[43, 120, 11],⟨areaIndex (0,4,9),true,(445121/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 121, 89],⟨areaIndex (0,5,9),true,(89789/250000)⟩⟩, .regular ⟨.polynomial 40,[10, 122, 87],⟨areaIndex (0,8,9),true,(40171/125000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 115, 109],⟨areaIndex (1,2,4),true,(61709/200000)⟩⟩, .regular ⟨.polynomial 42,[118, 116, 11],⟨areaIndex (1,3,4),true,(302589/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[75, 117, 12],⟨areaIndex (1,3,7),false,(33007/125000)⟩⟩, .regular ⟨.polynomial 43,[112, 108, 29],⟨areaIndex (2,4,8),true,(9337/31250)⟩⟩,
   .regular ⟨.polynomial 44,[109, 32, 92],⟨areaIndex (2,8,9),true,(302807/1000000)⟩⟩, .regular ⟨.polynomial 45,[104, 24, 97],⟨areaIndex (3,5,7),true,(78843/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(78843/250000)⟩, ⟨areaIndex (2,8,9),true,(302807/1000000)⟩, ⟨areaIndex (2,4,8),true,(9337/31250)⟩,
   ⟨areaIndex (1,3,7),false,(33007/125000)⟩, ⟨areaIndex (1,3,4),true,(302589/1000000)⟩, ⟨areaIndex (1,2,4),true,(61709/200000)⟩,
   ⟨areaIndex (0,8,9),true,(40171/125000)⟩, ⟨areaIndex (0,5,9),true,(89789/250000)⟩, ⟨areaIndex (0,4,9),true,(445121/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(64249/200000)⟩, ⟨areaIndex (0,2,5),true,(285599/1000000)⟩, ⟨areaIndex (1,3,5),true,(761559/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[105, 24, 96],⟨areaIndex (3,5,9),true,(355351/1000000)⟩⟩, .regular ⟨.polynomial 47,[103, 33, 99],⟨areaIndex (4,5,7),true,(9337/31250)⟩⟩,
   .regular ⟨.polynomial 48,[12, 132, 143, 9, 88],⟨areaIndex (0,5,6),true,(103289/1000000)⟩⟩, .regular ⟨.polynomial 6,[152, 113, 51, 7, 81],⟨areaIndex (0,3,4),true,(40781/250000)⟩⟩,
   .regular ⟨.polynomial 49,[41, 4, 127, 122, 82],⟨areaIndex (2,3,7),true,(4811/40000)⟩⟩, .regular ⟨.polynomial 11,[151, 102, 134, 60, 74],⟨areaIndex (1,7,9),true,(32479/250000)⟩⟩,
   .regular ⟨.polynomial 12,[58, 103, 135, 4, 75],⟨areaIndex (4,7,9),true,(61301/500000)⟩⟩, .regular ⟨.polynomial 14,[112, 15, 103, 3, 6, 142, 90],⟨areaIndex (3,8,9),true,(2742/15625)⟩⟩,
   .regular ⟨.polynomial 50,[12, 141, 118, 23, 19, 143, 85],⟨areaIndex (0,3,8),true,(138349/1000000)⟩⟩, .regular ⟨.polynomial 51,[107, 46, 120, 20, 22, 132, 23],⟨areaIndex (2,5,7),true,(141811/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 61, 108, 14, 115, 131, 87],⟨areaIndex (3,7,8),true,(65407/500000)⟩⟩, .regular ⟨.polynomial 16,[127, 157, 147, 23, 21, 132, 99],⟨areaIndex (1,5,7),true,(145547/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(145547/500000)⟩, ⟨areaIndex (3,7,8),true,(65407/500000)⟩, ⟨areaIndex (2,5,7),true,(141811/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(138349/1000000)⟩, ⟨areaIndex (3,8,9),true,(2742/15625)⟩, ⟨areaIndex (4,7,9),true,(61301/500000)⟩,
   ⟨areaIndex (1,7,9),true,(32479/250000)⟩, ⟨areaIndex (2,3,7),true,(4811/40000)⟩, ⟨areaIndex (0,3,4),true,(40781/250000)⟩,
   ⟨areaIndex (0,5,6),true,(103289/1000000)⟩, ⟨areaIndex (4,5,7),true,(9337/31250)⟩, ⟨areaIndex (3,5,9),true,(355351/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[147, 11, 18, 122, 20, 117, 96],⟨areaIndex (4,8,9),true,(88533/500000)⟩⟩, .regular ⟨.polynomial 19,[162, 11, 61, 134, 161, 29, 91],⟨areaIndex (0,4,7),true,(252463/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 112, 135, 119, 137, 116, 44],⟨areaIndex (1,5,8),true,(9493/50000)⟩⟩, .regular ⟨.polynomial 54,[159, 113, 63, 126, 25, 4, 51],⟨areaIndex (0,7,8),true,(144673/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[157, 13, 129],⟨areaIndex (0,2,5),true,(289289/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 150, 122],⟨areaIndex (0,3,5),true,(324349/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 147, 11],⟨areaIndex (0,4,9),true,(93613/200000)⟩⟩, .regular ⟨.polynomial 26,[3, 148, 113],⟨areaIndex (0,8,9),true,(330673/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[98, 5, 125],⟨areaIndex (1,3,8),false,(87193/125000)⟩⟩, .regular ⟨.polynomial 29,[126, 10, 119],⟨areaIndex (3,5,7),true,(158407/500000)⟩⟩,
   .regular ⟨.polynomial 30,[127, 14, 118],⟨areaIndex (3,5,9),true,(22593/62500)⟩⟩, .regular ⟨.polynomial 31,[125, 10, 119],⟨areaIndex (4,5,9),true,(181533/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(181533/500000)⟩, ⟨areaIndex (3,5,9),true,(22593/62500)⟩, ⟨areaIndex (3,5,7),true,(158407/500000)⟩,
   ⟨areaIndex (1,3,8),false,(87193/125000)⟩, ⟨areaIndex (0,8,9),true,(330673/1000000)⟩, ⟨areaIndex (0,4,9),true,(93613/200000)⟩,
   ⟨areaIndex (0,3,5),true,(324349/1000000)⟩, ⟨areaIndex (0,2,5),true,(289289/1000000)⟩, ⟨areaIndex (0,7,8),true,(144673/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(9493/50000)⟩, ⟨areaIndex (0,4,7),true,(252463/1000000)⟩, ⟨areaIndex (4,8,9),true,(88533/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [29, 103] ⟨areaIndex (1,2,3),true,(16569/100000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[118, 148, 163, 171, 34, 151, 142],⟨areaIndex (2,7,9),true,(119829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[49, 146, 157, 173, 35, 152, 0],⟨areaIndex (2,6,9),true,(71401/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[116, 22, 165, 167, 162, 29, 135],⟨areaIndex (4,7,8),true,(114889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[116, 143, 14, 168, 113, 63],⟨areaIndex (3,4,7),false,(237641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[115, 2, 159, 170, 12, 36],⟨areaIndex (0,5,6),true,(103881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[113, 132, 163, 165, 179, 34, 41],⟨areaIndex (1,3,8),true,(228729/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[114, 133, 164, 166, 177, 152, 19],⟨areaIndex (1,7,8),true,(3259/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[115, 134, 165, 167, 170, 48, 10],⟨areaIndex (3,7,8),true,(17257/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[113, 130, 162, 52, 14, 9],⟨areaIndex (4,7,9),true,(131181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[113, 50, 155, 157, 182, 16, 170],⟨areaIndex (0,5,7),true,(87473/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[14, 2, 3, 158, 161, 152, 36],⟨areaIndex (2,7,9),true,(30243/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(30243/250000)⟩, ⟨areaIndex (0,5,7),true,(87473/500000)⟩, ⟨areaIndex (4,7,9),true,(131181/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(17257/125000)⟩, ⟨areaIndex (1,7,8),true,(3259/20000)⟩, ⟨areaIndex (1,3,8),true,(228729/500000)⟩,
   ⟨areaIndex (0,5,6),true,(103881/1000000)⟩, ⟨areaIndex (3,4,7),false,(237641/1000000)⟩, ⟨areaIndex (4,7,8),true,(114889/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(71401/500000)⟩, ⟨areaIndex (2,7,9),true,(119829/1000000)⟩, ⟨areaIndex (1,2,3),true,(16569/100000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[112, 2, 30, 157, 51, 171, 16],⟨areaIndex (0,7,8),true,(147049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[112, 131, 31, 5, 41, 145, 144],⟨areaIndex (3,4,7),true,(5979/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[112, 140, 51, 40, 155, 145, 15],⟨areaIndex (3,8,9),true,(185263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[68, 137, 6, 144, 183, 22, 179],⟨areaIndex (0,2,8),true,(351241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[69, 138, 7, 145, 118, 43],⟨areaIndex (1,3,8),false,(695523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[70, 139, 8, 146, 159, 31],⟨areaIndex (2,5,8),true,(148209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[69, 137, 8, 143, 47, 169, 168],⟨areaIndex (1,2,7),true,(5017/40000)⟩⟩, .regular ⟨.polynomial 0,[11, 141],⟨areaIndex (1,3,5),true,(1907/2500)⟩⟩,
   .regular ⟨.polynomial 37,[185, 14, 157],⟨areaIndex (0,2,5),true,(289881/1000000)⟩⟩, .regular ⟨.polynomial 38,[186, 175, 18],⟨areaIndex (0,2,9),true,(164401/500000)⟩⟩,
   .regular ⟨.polynomial 39,[32, 175, 12],⟨areaIndex (0,4,9),true,(119161/250000)⟩⟩, .regular ⟨.polynomial 2,[12, 176, 144],⟨areaIndex (0,5,9),true,(180473/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(180473/500000)⟩, ⟨areaIndex (0,4,9),true,(119161/250000)⟩, ⟨areaIndex (0,2,9),true,(164401/500000)⟩,
   ⟨areaIndex (0,2,5),true,(289881/1000000)⟩, ⟨areaIndex (1,3,5),true,(1907/2500)⟩, ⟨areaIndex (1,2,7),true,(5017/40000)⟩,
   ⟨areaIndex (2,5,8),true,(148209/1000000)⟩, ⟨areaIndex (1,3,8),false,(695523/1000000)⟩, ⟨areaIndex (0,2,8),true,(351241/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(185263/1000000)⟩, ⟨areaIndex (3,4,7),true,(5979/50000)⟩, ⟨areaIndex (0,7,8),true,(147049/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[11, 177, 142],⟨areaIndex (0,8,9),true,(333049/1000000)⟩⟩, .regular ⟨.polynomial 41,[6, 170, 164],⟨areaIndex (1,2,4),true,(12457/40000)⟩⟩,
   .regular ⟨.polynomial 42,[173, 171, 12],⟨areaIndex (1,3,4),true,(15279/50000)⟩⟩, .regular ⟨.polynomial 42,[130, 172, 13],⟨areaIndex (1,3,7),false,(52213/200000)⟩⟩,
   .regular ⟨.polynomial 43,[167, 163, 24],⟨areaIndex (2,4,8),true,(300889/1000000)⟩⟩, .regular ⟨.polynomial 44,[164, 17, 147],⟨areaIndex (2,8,9),true,(76743/250000)⟩⟩,
   .regular ⟨.polynomial 45,[159, 21, 152],⟨areaIndex (3,5,7),true,(40507/125000)⟩⟩, .regular ⟨.polynomial 46,[160, 16, 151],⟨areaIndex (3,5,9),true,(371263/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[158, 28, 154],⟨areaIndex (4,5,7),true,(300889/1000000)⟩⟩, .regular ⟨.polynomial 57,[201, 192, 17, 53, 145],⟨areaIndex (0,3,8),true,(4357/31250)⟩⟩,
   .regular ⟨.polynomial 48,[13, 188, 199, 10, 144],⟨areaIndex (0,5,6),true,(52131/500000)⟩⟩, .regular ⟨.polynomial 6,[208, 169, 41, 8, 137],⟨areaIndex (0,3,4),true,(166927/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(166927/1000000)⟩, ⟨areaIndex (0,5,6),true,(52131/500000)⟩, ⟨areaIndex (0,3,8),true,(4357/31250)⟩,
   ⟨areaIndex (4,5,7),true,(300889/1000000)⟩, ⟨areaIndex (3,5,9),true,(371263/1000000)⟩, ⟨areaIndex (3,5,7),true,(40507/125000)⟩,
   ⟨areaIndex (2,8,9),true,(76743/250000)⟩, ⟨areaIndex (2,4,8),true,(300889/1000000)⟩, ⟨areaIndex (1,3,7),false,(52213/200000)⟩,
   ⟨areaIndex (1,3,4),true,(15279/50000)⟩, ⟨areaIndex (1,2,4),true,(12457/40000)⟩, ⟨areaIndex (0,8,9),true,(333049/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 49,[35, 5, 183, 178, 138],⟨areaIndex (2,3,7),true,(125049/1000000)⟩⟩, .regular ⟨.polynomial 58,[36, 5, 17, 178, 97],⟨areaIndex (1,3,9),true,(36509/250000)⟩⟩,
   .regular ⟨.polynomial 59,[31, 6, 0, 167, 140],⟨areaIndex (3,8,9),true,(46771/250000)⟩⟩, .regular ⟨.polynomial 11,[209, 160, 192, 51, 132],⟨areaIndex (1,7,9),true,(4109/31250)⟩⟩,
   .regular ⟨.polynomial 60,[17, 161, 193, 40, 144],⟨areaIndex (4,7,9),true,(16567/125000)⟩⟩, .regular ⟨.polynomial 51,[163, 40, 176, 21, 23, 188, 24],⟨areaIndex (2,5,7),true,(143967/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[182, 212, 202, 23, 21, 187, 154],⟨areaIndex (1,5,7),true,(292469/1000000)⟩⟩, .regular ⟨.polynomial 18,[202, 11, 18, 177, 20, 172, 151],⟨areaIndex (4,8,9),true,(46599/250000)⟩⟩,
   .regular ⟨.polynomial 19,[217, 11, 50, 189, 216, 30, 146],⟨areaIndex (0,4,7),true,(255101/1000000)⟩⟩, .regular ⟨.polynomial 53,[18, 167, 190, 174, 192, 171, 40],⟨areaIndex (1,5,8),true,(96189/500000)⟩⟩,
   .regular ⟨.polynomial 54,[214, 168, 52, 181, 25, 37, 106],⟨areaIndex (0,7,8),true,(7427/50000)⟩⟩, .regular ⟨.polynomial 55,[212, 12, 184],⟨areaIndex (0,2,5),true,(145131/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(145131/500000)⟩, ⟨areaIndex (0,7,8),true,(7427/50000)⟩, ⟨areaIndex (1,5,8),true,(96189/500000)⟩,
   ⟨areaIndex (0,4,7),true,(255101/1000000)⟩, ⟨areaIndex (4,8,9),true,(46599/250000)⟩, ⟨areaIndex (1,5,7),true,(292469/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(143967/1000000)⟩, ⟨areaIndex (4,7,9),true,(16567/125000)⟩, ⟨areaIndex (1,7,9),true,(4109/31250)⟩,
   ⟨areaIndex (3,8,9),true,(46771/250000)⟩, ⟨areaIndex (1,3,9),true,(36509/250000)⟩, ⟨areaIndex (2,3,7),true,(125049/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[14, 205, 177],⟨areaIndex (0,3,5),true,(20339/62500)⟩⟩, .regular ⟨.polynomial 24,[4, 202, 8],⟨areaIndex (0,4,9),true,(480637/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 203, 168],⟨areaIndex (0,8,9),true,(16727/50000)⟩⟩, .regular ⟨.polynomial 56,[153, 5, 180],⟨areaIndex (1,3,8),false,(347513/500000)⟩⟩,
   .regular ⟨.polynomial 30,[181, 13, 172],⟨areaIndex (3,5,9),true,(93271/250000)⟩⟩, .regular ⟨.polynomial 31,[179, 9, 173],⟨areaIndex (4,5,9),true,(93099/250000)⟩⟩,
   .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [28, 157] ⟨areaIndex (1,2,3),true,(41809/250000)⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[102, 199, 210, 226, 33, 205, 43],⟨areaIndex (2,6,9),true,(144501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[169, 19, 218, 220, 215, 27, 188],⟨areaIndex (4,7,8),true,(14389/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[169, 196, 12, 221, 166, 116],⟨areaIndex (3,4,7),false,(47483/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[168, 2, 212, 223, 10, 34],⟨areaIndex (0,5,6),true,(104323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[166, 185, 216, 218, 232, 32, 39],⟨areaIndex (1,3,8),true,(229793/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(229793/500000)⟩, ⟨areaIndex (0,5,6),true,(104323/1000000)⟩, ⟨areaIndex (3,4,7),false,(47483/200000)⟩,
   ⟨areaIndex (4,7,8),true,(14389/125000)⟩, ⟨areaIndex (2,6,9),true,(144501/1000000)⟩, ⟨areaIndex (1,2,3),true,(41809/250000)⟩,
   ⟨areaIndex (4,5,9),true,(93099/250000)⟩, ⟨areaIndex (3,5,9),true,(93271/250000)⟩, ⟨areaIndex (1,3,8),false,(347513/500000)⟩,
   ⟨areaIndex (0,8,9),true,(16727/50000)⟩, ⟨areaIndex (0,4,9),true,(480637/1000000)⟩, ⟨areaIndex (0,3,5),true,(20339/62500)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[167, 186, 217, 219, 230, 205, 17],⟨areaIndex (1,7,8),true,(102/625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[168, 187, 218, 220, 223, 47, 30],⟨areaIndex (3,7,8),true,(1749/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[166, 183, 215, 51, 12, 8],⟨areaIndex (4,7,9),true,(67319/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[166, 49, 208, 210, 235, 14, 223],⟨areaIndex (0,5,7),true,(175157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[12, 2, 3, 211, 214, 205, 34],⟨areaIndex (2,7,9),true,(121631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[164, 183, 25, 4, 38, 197, 196],⟨areaIndex (3,4,7),true,(2999/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[164, 192, 48, 37, 207, 197, 13],⟨areaIndex (3,8,9),true,(94963/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[120, 189, 5, 196, 235, 19, 231],⟨areaIndex (0,2,8),true,(175761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[121, 190, 6, 197, 170, 40],⟨areaIndex (1,3,8),false,(695021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[122, 191, 7, 198, 211, 27],⟨areaIndex (2,5,8),true,(148571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[121, 189, 7, 195, 44, 221, 220],⟨areaIndex (1,2,7),true,(62929/500000)⟩⟩, .regular ⟨.polynomial 0,[10, 193],⟨areaIndex (1,3,5),true,(15261/20000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(15261/20000)⟩, ⟨areaIndex (1,2,7),true,(62929/500000)⟩, ⟨areaIndex (2,5,8),true,(148571/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(695021/1000000)⟩, ⟨areaIndex (0,2,8),true,(175761/500000)⟩, ⟨areaIndex (3,8,9),true,(94963/500000)⟩,
   ⟨areaIndex (3,4,7),true,(2999/25000)⟩, ⟨areaIndex (2,7,9),true,(121631/1000000)⟩, ⟨areaIndex (0,5,7),true,(175157/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(67319/500000)⟩, ⟨areaIndex (3,7,8),true,(1749/12500)⟩, ⟨areaIndex (1,7,8),true,(102/625)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 37,[237, 13, 209],⟨areaIndex (0,2,5),true,(290323/1000000)⟩⟩, .regular ⟨.polynomial 38,[238, 227, 17],⟨areaIndex (0,2,9),true,(330501/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[29, 227, 11],⟨areaIndex (0,4,9),true,(482739/1000000)⟩⟩, .regular ⟨.polynomial 2,[11, 228, 196],⟨areaIndex (0,5,9),true,(361157/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 221, 215],⟨areaIndex (1,2,4),true,(155929/500000)⟩⟩, .regular ⟨.polynomial 42,[224, 222, 11],⟨areaIndex (1,3,4),true,(7649/25000)⟩⟩,
   .regular ⟨.polynomial 44,[213, 13, 196],⟨areaIndex (2,8,9),true,(307631/1000000)⟩⟩, .regular ⟨.polynomial 45,[208, 17, 201],⟨areaIndex (3,5,7),true,(2037/6250)⟩⟩,
   .regular ⟨.polynomial 46,[209, 13, 200],⟨areaIndex (3,5,9),true,(187963/500000)⟩⟩, .regular ⟨.polynomial 47,[207, 24, 203],⟨areaIndex (4,5,7),true,(37639/125000)⟩⟩,
   .regular ⟨.polynomial 57,[250, 241, 14, 46, 194],⟨areaIndex (0,3,8),true,(70503/500000)⟩⟩, .regular ⟨.polynomial 48,[10, 237, 248, 7, 193],⟨areaIndex (0,5,6),true,(104367/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(104367/1000000)⟩, ⟨areaIndex (0,3,8),true,(70503/500000)⟩, ⟨areaIndex (4,5,7),true,(37639/125000)⟩,
   ⟨areaIndex (3,5,9),true,(187963/500000)⟩, ⟨areaIndex (3,5,7),true,(2037/6250)⟩, ⟨areaIndex (2,8,9),true,(307631/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(7649/25000)⟩, ⟨areaIndex (1,2,4),true,(155929/500000)⟩, ⟨areaIndex (0,5,9),true,(361157/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(482739/1000000)⟩, ⟨areaIndex (0,2,9),true,(330501/1000000)⟩, ⟨areaIndex (0,2,5),true,(290323/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 6,[257, 218, 35, 6, 186],⟨areaIndex (0,3,4),true,(167389/1000000)⟩⟩, .regular ⟨.polynomial 58,[30, 4, 13, 226, 145],⟨areaIndex (1,3,9),true,(73777/500000)⟩⟩,
   .regular ⟨.polynomial 59,[26, 5, 0, 215, 188],⟨areaIndex (3,8,9),true,(9511/50000)⟩⟩, .regular ⟨.polynomial 11,[257, 208, 240, 44, 180],⟨areaIndex (1,7,9),true,(26361/200000)⟩⟩,
   .regular ⟨.polynomial 60,[13, 209, 241, 34, 192],⟨areaIndex (4,7,9),true,(13497/100000)⟩⟩, .regular ⟨.polynomial 51,[211, 34, 224, 17, 19, 236, 20],⟨areaIndex (2,5,7),true,(3609/25000)⟩⟩,
   .regular ⟨.polynomial 16,[230, 260, 250, 19, 17, 235, 202],⟨areaIndex (1,5,7),true,(58531/200000)⟩⟩, .regular ⟨.polynomial 61,[46, 220, 44, 225, 250, 11, 199],⟨areaIndex (4,7,8),true,(2303/20000)⟩⟩,
   .regular ⟨.polynomial 18,[251, 11, 41, 226, 17, 221, 200],⟨areaIndex (4,8,9),true,(18833/100000)⟩⟩, .regular ⟨.polynomial 19,[266, 11, 44, 238, 265, 27, 195],⟨areaIndex (0,4,7),true,(255397/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 216, 239, 223, 241, 220, 36],⟨areaIndex (1,5,8),true,(19271/100000)⟩⟩, .regular ⟨.polynomial 54,[263, 217, 46, 230, 22, 33, 155],⟨areaIndex (0,7,8),true,(74657/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(74657/500000)⟩, ⟨areaIndex (1,5,8),true,(19271/100000)⟩, ⟨areaIndex (0,4,7),true,(255397/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(18833/100000)⟩, ⟨areaIndex (4,7,8),true,(2303/20000)⟩, ⟨areaIndex (1,5,7),true,(58531/200000)⟩,
   ⟨areaIndex (2,5,7),true,(3609/25000)⟩, ⟨areaIndex (4,7,9),true,(13497/100000)⟩, ⟨areaIndex (1,7,9),true,(26361/200000)⟩,
   ⟨areaIndex (3,8,9),true,(9511/50000)⟩, ⟨areaIndex (1,3,9),true,(73777/500000)⟩, ⟨areaIndex (0,3,4),true,(167389/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 55,[261, 12, 233],⟨areaIndex (0,2,5),true,(290367/1000000)⟩⟩, .regular ⟨.polynomial 23,[14, 254, 226],⟨areaIndex (0,3,5),true,(163503/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 251, 9],⟨areaIndex (0,4,9),true,(483367/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 252, 217],⟨areaIndex (0,8,9),true,(167657/500000)⟩⟩,
   .regular ⟨.polynomial 56,[202, 5, 229],⟨areaIndex (1,3,8),false,(347347/500000)⟩⟩, .regular ⟨.polynomial 62,[240, 236, 9],⟨areaIndex (2,4,8),true,(6023/20000)⟩⟩,
   .regular ⟨.polynomial 30,[231, 15, 222],⟨areaIndex (3,5,9),true,(18811/50000)⟩⟩, .regular ⟨.polynomial 63,[229, 11, 225],⟨areaIndex (4,5,7),true,(6023/20000)⟩⟩,
   .regular ⟨.polynomial 31,[230, 11, 224],⟨areaIndex (4,5,9),true,(37433/100000)⟩⟩, .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [28, 208] ⟨areaIndex (1,2,3),true,(167469/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[153, 250, 261, 277, 32, 256, 41],⟨areaIndex (2,6,9),true,(144961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[219, 246, 13, 271, 216, 166],⟨areaIndex (3,4,7),false,(237389/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(237389/1000000)⟩, ⟨areaIndex (2,6,9),true,(144961/1000000)⟩, ⟨areaIndex (1,2,3),true,(167469/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(37433/100000)⟩, ⟨areaIndex (4,5,7),true,(6023/20000)⟩, ⟨areaIndex (3,5,9),true,(18811/50000)⟩,
   ⟨areaIndex (2,4,8),true,(6023/20000)⟩, ⟨areaIndex (1,3,8),false,(347347/500000)⟩, ⟨areaIndex (0,8,9),true,(167657/500000)⟩,
   ⟨areaIndex (0,4,9),true,(483367/1000000)⟩, ⟨areaIndex (0,3,5),true,(163503/500000)⟩, ⟨areaIndex (0,2,5),true,(290367/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[218, 1, 262, 273, 11, 32],⟨areaIndex (0,5,6),true,(52187/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[216, 235, 266, 268, 279, 254, 18],⟨areaIndex (1,7,8),true,(81617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[217, 236, 267, 269, 272, 44, 30],⟨areaIndex (3,7,8),true,(17541/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[215, 232, 264, 47, 12, 6],⟨areaIndex (4,7,9),true,(1083/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[215, 46, 257, 259, 284, 14, 272],⟨areaIndex (0,5,7),true,(43867/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[12, 2, 3, 260, 263, 254, 34],⟨areaIndex (2,7,9),true,(121733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[213, 232, 26, 4, 36, 246, 245],⟨areaIndex (3,4,7),true,(15001/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[213, 241, 45, 13, 256, 246, 12],⟨areaIndex (3,8,9),true,(191097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[169, 238, 5, 245, 284, 19, 280],⟨areaIndex (0,2,8),true,(351557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[170, 239, 6, 246, 259, 27],⟨areaIndex (2,5,8),true,(148637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[169, 237, 6, 243, 41, 269, 268],⟨areaIndex (1,2,7),true,(125923/1000000)⟩⟩, .regular ⟨.polynomial 0,[9, 241],⟨areaIndex (1,3,5),true,(190771/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(190771/250000)⟩, ⟨areaIndex (1,2,7),true,(125923/1000000)⟩, ⟨areaIndex (2,5,8),true,(148637/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(351557/1000000)⟩, ⟨areaIndex (3,8,9),true,(191097/1000000)⟩, ⟨areaIndex (3,4,7),true,(15001/125000)⟩,
   ⟨areaIndex (2,7,9),true,(121733/1000000)⟩, ⟨areaIndex (0,5,7),true,(43867/250000)⟩, ⟨areaIndex (4,7,9),true,(1083/8000)⟩,
   ⟨areaIndex (3,7,8),true,(17541/125000)⟩, ⟨areaIndex (1,7,8),true,(81617/500000)⟩, ⟨areaIndex (0,5,6),true,(52187/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 37,[285, 11, 257],⟨areaIndex (0,2,5),true,(145187/500000)⟩⟩, .regular ⟨.polynomial 38,[286, 275, 14],⟨areaIndex (0,2,9),true,(330961/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[28, 275, 10],⟨areaIndex (0,4,9),true,(120943/250000)⟩⟩, .regular ⟨.polynomial 2,[10, 276, 244],⟨areaIndex (0,5,9),true,(90367/250000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 269, 263],⟨areaIndex (1,2,4),true,(311923/1000000)⟩⟩, .regular ⟨.polynomial 42,[272, 270, 10],⟨areaIndex (1,3,4),true,(38251/125000)⟩⟩,
   .regular ⟨.polynomial 44,[261, 12, 244],⟨areaIndex (2,8,9),true,(307733/1000000)⟩⟩, .regular ⟨.polynomial 45,[256, 16, 249],⟨areaIndex (3,5,7),true,(40791/125000)⟩⟩,
   .regular ⟨.polynomial 46,[257, 12, 248],⟨areaIndex (3,5,9),true,(377097/1000000)⟩⟩, .regular ⟨.polynomial 57,[297, 288, 12, 44, 241],⟨areaIndex (0,3,8),true,(141199/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 284, 295, 6, 240],⟨areaIndex (0,5,6),true,(4177/40000)⟩⟩, .regular ⟨.polynomial 6,[304, 265, 33, 5, 233],⟨areaIndex (0,3,4),true,(83949/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(83949/500000)⟩, ⟨areaIndex (0,5,6),true,(4177/40000)⟩, ⟨areaIndex (0,3,8),true,(141199/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(377097/1000000)⟩, ⟨areaIndex (3,5,7),true,(40791/125000)⟩, ⟨areaIndex (2,8,9),true,(307733/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(38251/125000)⟩, ⟨areaIndex (1,2,4),true,(311923/1000000)⟩, ⟨areaIndex (0,5,9),true,(90367/250000)⟩,
   ⟨areaIndex (0,4,9),true,(120943/250000)⟩, ⟨areaIndex (0,2,9),true,(330961/1000000)⟩, ⟨areaIndex (0,2,5),true,(145187/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 11,[302, 253, 285, 41, 225],⟨areaIndex (1,7,9),true,(16481/125000)⟩⟩, .regular ⟨.polynomial 60,[10, 254, 286, 28, 237],⟨areaIndex (4,7,9),true,(67719/500000)⟩⟩,
   .regular ⟨.polynomial 51,[256, 28, 269, 14, 16, 281, 33],⟨areaIndex (2,5,7),true,(144473/1000000)⟩⟩, .regular ⟨.polynomial 16,[275, 305, 295, 16, 14, 280, 247],⟨areaIndex (1,5,7),true,(292681/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[42, 265, 40, 270, 295, 8, 244],⟨areaIndex (4,7,8),true,(115383/1000000)⟩⟩, .regular ⟨.polynomial 18,[296, 8, 37, 271, 14, 266, 245],⟨areaIndex (4,8,9),true,(118/625)⟩⟩,
   .regular ⟨.polynomial 19,[311, 34, 40, 283, 310, 23, 240],⟨areaIndex (0,4,7),true,(127789/500000)⟩⟩, .regular ⟨.polynomial 53,[13, 261, 284, 268, 286, 265, 31],⟨areaIndex (1,5,8),true,(771/4000)⟩⟩,
   .regular ⟨.polynomial 54,[308, 262, 42, 275, 19, 29, 200],⟨areaIndex (0,7,8),true,(29923/200000)⟩⟩, .regular ⟨.polynomial 55,[306, 10, 278],⟨areaIndex (0,2,5),true,(11617/40000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 299, 271],⟨areaIndex (0,3,5),true,(327199/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 296, 9],⟨areaIndex (0,4,9),true,(30251/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(30251/62500)⟩, ⟨areaIndex (0,3,5),true,(327199/1000000)⟩, ⟨areaIndex (0,2,5),true,(11617/40000)⟩,
   ⟨areaIndex (0,7,8),true,(29923/200000)⟩, ⟨areaIndex (1,5,8),true,(771/4000)⟩, ⟨areaIndex (0,4,7),true,(127789/500000)⟩,
   ⟨areaIndex (4,8,9),true,(118/625)⟩, ⟨areaIndex (4,7,8),true,(115383/1000000)⟩, ⟨areaIndex (1,5,7),true,(292681/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(144473/1000000)⟩, ⟨areaIndex (4,7,9),true,(67719/500000)⟩, ⟨areaIndex (1,7,9),true,(16481/125000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 26,[3, 297, 262],⟨areaIndex (0,8,9),true,(67123/200000)⟩⟩, .regular ⟨.polynomial 56,[247, 5, 274],⟨areaIndex (1,3,8),false,(347327/500000)⟩⟩,
   .regular ⟨.polynomial 62,[285, 281, 9],⟨areaIndex (2,4,8),true,(301383/1000000)⟩⟩, .regular ⟨.polynomial 63,[273, 10, 269],⟨areaIndex (4,5,7),true,(301383/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[274, 10, 268],⟨areaIndex (4,5,9),true,(937/2500)⟩⟩, .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [24, 252] ⟨areaIndex (1,2,3),true,(10469/62500)⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[197, 294, 305, 321, 28, 300, 36],⟨areaIndex (2,6,9),true,(145071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[263, 290, 12, 315, 260, 210],⟨areaIndex (3,4,7),false,(118687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[262, 1, 306, 317, 10, 28],⟨areaIndex (0,5,6),true,(104433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[260, 279, 310, 312, 323, 298, 17],⟨areaIndex (1,7,8),true,(163239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[261, 280, 311, 313, 316, 39, 26],⟨areaIndex (3,7,8),true,(140411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[259, 276, 308, 42, 11, 6],⟨areaIndex (4,7,9),true,(135551/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(135551/1000000)⟩, ⟨areaIndex (3,7,8),true,(140411/1000000)⟩, ⟨areaIndex (1,7,8),true,(163239/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(104433/1000000)⟩, ⟨areaIndex (3,4,7),false,(118687/500000)⟩, ⟨areaIndex (2,6,9),true,(145071/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(10469/62500)⟩, ⟨areaIndex (4,5,9),true,(937/2500)⟩, ⟨areaIndex (4,5,7),true,(301383/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(301383/1000000)⟩, ⟨areaIndex (1,3,8),false,(347327/500000)⟩, ⟨areaIndex (0,8,9),true,(67123/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[259, 41, 301, 303, 328, 13, 316],⟨areaIndex (0,5,7),true,(35101/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[11, 2, 3, 304, 307, 298, 30],⟨areaIndex (2,7,9),true,(30437/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[257, 276, 25, 4, 32, 290, 289],⟨areaIndex (3,4,7),true,(60007/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[257, 285, 41, 12, 300, 290, 30],⟨areaIndex (3,8,9),true,(47869/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[213, 282, 5, 289, 328, 18, 324],⟨areaIndex (0,2,8),true,(351573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[214, 283, 6, 290, 303, 26],⟨areaIndex (2,5,8),true,(9291/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[213, 281, 6, 287, 37, 313, 312],⟨areaIndex (1,2,7),true,(125933/1000000)⟩⟩, .regular ⟨.polynomial 0,[9, 285],⟨areaIndex (1,3,5),true,(763089/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[329, 11, 301],⟨areaIndex (0,2,5),true,(290433/1000000)⟩⟩, .regular ⟨.polynomial 38,[330, 319, 14],⟨areaIndex (0,2,9),true,(331071/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[27, 319, 10],⟨areaIndex (0,4,9),true,(484129/1000000)⟩⟩, .regular ⟨.polynomial 2,[10, 320, 288],⟨areaIndex (0,5,9),true,(72301/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(72301/200000)⟩, ⟨areaIndex (0,4,9),true,(484129/1000000)⟩, ⟨areaIndex (0,2,9),true,(331071/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(290433/1000000)⟩, ⟨areaIndex (1,3,5),true,(763089/1000000)⟩, ⟨areaIndex (1,2,7),true,(125933/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(9291/62500)⟩, ⟨areaIndex (0,2,8),true,(351573/1000000)⟩, ⟨areaIndex (3,8,9),true,(47869/250000)⟩,
   ⟨areaIndex (3,4,7),true,(60007/500000)⟩, ⟨areaIndex (2,7,9),true,(30437/250000)⟩, ⟨areaIndex (0,5,7),true,(35101/200000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 41,[5, 313, 307],⟨areaIndex (1,2,4),true,(311933/1000000)⟩⟩, .regular ⟨.polynomial 42,[316, 314, 10],⟨areaIndex (1,3,4),true,(153007/500000)⟩⟩,
   .regular ⟨.polynomial 44,[305, 12, 288],⟨areaIndex (2,8,9),true,(76937/250000)⟩⟩, .regular ⟨.polynomial 45,[300, 16, 293],⟨areaIndex (3,5,7),true,(326411/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[301, 12, 292],⟨areaIndex (3,5,9),true,(94369/250000)⟩⟩, .regular ⟨.polynomial 57,[341, 332, 12, 41, 285],⟨areaIndex (0,3,8),true,(141407/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 328, 339, 6, 284],⟨areaIndex (0,5,6),true,(2611/25000)⟩⟩, .regular ⟨.polynomial 6,[348, 309, 32, 5, 277],⟨areaIndex (0,3,4),true,(4199/25000)⟩⟩,
   .regular ⟨.polynomial 11,[346, 297, 329, 40, 269],⟨areaIndex (1,7,9),true,(65927/500000)⟩⟩, .regular ⟨.polynomial 60,[10, 298, 330, 28, 281],⟨areaIndex (4,7,9),true,(135569/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[300, 28, 313, 14, 16, 325, 32],⟨areaIndex (2,5,7),true,(144489/1000000)⟩⟩, .regular ⟨.polynomial 16,[319, 349, 339, 16, 14, 324, 291],⟨areaIndex (1,5,7),true,(29269/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(29269/100000)⟩, ⟨areaIndex (2,5,7),true,(144489/1000000)⟩, ⟨areaIndex (4,7,9),true,(135569/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(65927/500000)⟩, ⟨areaIndex (0,3,4),true,(4199/25000)⟩, ⟨areaIndex (0,5,6),true,(2611/25000)⟩,
   ⟨areaIndex (0,3,8),true,(141407/1000000)⟩, ⟨areaIndex (3,5,9),true,(94369/250000)⟩, ⟨areaIndex (3,5,7),true,(326411/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(76937/250000)⟩, ⟨areaIndex (1,3,4),true,(153007/500000)⟩, ⟨areaIndex (1,2,4),true,(311933/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 61,[41, 309, 39, 314, 339, 8, 288],⟨areaIndex (4,7,8),true,(115473/1000000)⟩⟩, .regular ⟨.polynomial 18,[340, 8, 36, 315, 14, 310, 289],⟨areaIndex (4,8,9),true,(188963/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[355, 34, 39, 327, 354, 23, 284],⟨areaIndex (0,4,7),true,(127881/500000)⟩⟩, .regular ⟨.polynomial 53,[13, 305, 328, 312, 330, 309, 31],⟨areaIndex (1,5,8),true,(48191/250000)⟩⟩,
   .regular ⟨.polynomial 54,[352, 306, 41, 319, 19, 29, 244],⟨areaIndex (0,7,8),true,(14967/100000)⟩⟩, .regular ⟨.polynomial 55,[350, 10, 322],⟨areaIndex (0,2,5),true,(7261/25000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 343, 315],⟨areaIndex (0,3,5),true,(327407/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 340, 9],⟨areaIndex (0,4,9),true,(484331/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[290, 4, 317],⟨areaIndex (1,3,8),false,(8683/12500)⟩⟩, .regular ⟨.polynomial 62,[328, 324, 8],⟨areaIndex (2,4,8),true,(301473/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[316, 9, 312],⟨areaIndex (4,5,7),true,(301473/1000000)⟩⟩, .regular ⟨.polynomial 31,[317, 9, 311],⟨areaIndex (4,5,9),true,(374963/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(374963/1000000)⟩, ⟨areaIndex (4,5,7),true,(301473/1000000)⟩, ⟨areaIndex (2,4,8),true,(301473/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(8683/12500)⟩, ⟨areaIndex (0,4,9),true,(484331/1000000)⟩, ⟨areaIndex (0,3,5),true,(327407/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(7261/25000)⟩, ⟨areaIndex (0,7,8),true,(14967/100000)⟩, ⟨areaIndex (1,5,8),true,(48191/250000)⟩,
   ⟨areaIndex (0,4,7),true,(127881/500000)⟩, ⟨areaIndex (4,8,9),true,(188963/1000000)⟩, ⟨areaIndex (4,7,8),true,(115473/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [23, 295] ⟨areaIndex (1,2,3),true,(167509/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[240, 337, 348, 364, 27, 343, 35],⟨areaIndex (2,6,9),true,(29019/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[306, 333, 11, 358, 303, 253],⟨areaIndex (3,4,7),false,(118679/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[305, 1, 349, 360, 9, 27],⟨areaIndex (0,5,6),true,(104441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[303, 322, 353, 355, 366, 341, 16],⟨areaIndex (1,7,8),true,(163241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[304, 323, 354, 356, 359, 38, 25],⟨areaIndex (3,7,8),true,(35107/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[302, 319, 351, 41, 10, 6],⟨areaIndex (4,7,9),true,(135627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[302, 40, 344, 346, 371, 12, 359],⟨areaIndex (0,5,7),true,(87773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[11, 2, 3, 347, 350, 341, 29],⟨areaIndex (2,7,9),true,(487/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[300, 319, 24, 4, 31, 333, 332],⟨areaIndex (3,4,7),true,(24003/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[300, 328, 40, 12, 343, 333, 29],⟨areaIndex (3,8,9),true,(191637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[256, 325, 5, 332, 371, 17, 367],⟨areaIndex (0,2,8),true,(351577/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(351577/1000000)⟩, ⟨areaIndex (3,8,9),true,(191637/1000000)⟩, ⟨areaIndex (3,4,7),true,(24003/200000)⟩,
   ⟨areaIndex (2,7,9),true,(487/4000)⟩, ⟨areaIndex (0,5,7),true,(87773/500000)⟩, ⟨areaIndex (4,7,9),true,(135627/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(35107/250000)⟩, ⟨areaIndex (1,7,8),true,(163241/1000000)⟩, ⟨areaIndex (0,5,6),true,(104441/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(118679/500000)⟩, ⟨areaIndex (2,6,9),true,(29019/200000)⟩, ⟨areaIndex (1,2,3),true,(167509/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[257, 326, 6, 333, 346, 25],⟨areaIndex (2,5,8),true,(148659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[256, 324, 6, 330, 36, 356, 355],⟨areaIndex (1,2,7),true,(25187/200000)⟩⟩,
   .regular ⟨.polynomial 0,[9, 328],⟨areaIndex (1,3,5),true,(763091/1000000)⟩⟩, .regular ⟨.polynomial 37,[372, 11, 344],⟨areaIndex (0,2,5),true,(290441/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[373, 362, 14],⟨areaIndex (0,2,9),true,(66219/200000)⟩⟩, .regular ⟨.polynomial 2,[9, 362, 330],⟨areaIndex (0,5,9),true,(180773/500000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 355, 349],⟨areaIndex (1,2,4),true,(62387/200000)⟩⟩, .regular ⟨.polynomial 42,[358, 356, 9],⟨areaIndex (1,3,4),true,(61203/200000)⟩⟩,
   .regular ⟨.polynomial 44,[347, 11, 330],⟨areaIndex (2,8,9),true,(1231/4000)⟩⟩, .regular ⟨.polynomial 45,[342, 15, 335],⟨areaIndex (3,5,7),true,(81607/250000)⟩⟩,
   .regular ⟨.polynomial 46,[343, 11, 334],⟨areaIndex (3,5,9),true,(377637/1000000)⟩⟩, .regular ⟨.polynomial 57,[383, 374, 11, 39, 327],⟨areaIndex (0,3,8),true,(17679/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(17679/125000)⟩, ⟨areaIndex (3,5,9),true,(377637/1000000)⟩, ⟨areaIndex (3,5,7),true,(81607/250000)⟩,
   ⟨areaIndex (2,8,9),true,(1231/4000)⟩, ⟨areaIndex (1,3,4),true,(61203/200000)⟩, ⟨areaIndex (1,2,4),true,(62387/200000)⟩,
   ⟨areaIndex (0,5,9),true,(180773/500000)⟩, ⟨areaIndex (0,2,9),true,(66219/200000)⟩, ⟨areaIndex (0,2,5),true,(290441/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(763091/1000000)⟩, ⟨areaIndex (1,2,7),true,(25187/200000)⟩, ⟨areaIndex (2,5,8),true,(148659/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 48,[8, 370, 381, 6, 326],⟨areaIndex (0,5,6),true,(1632/15625)⟩⟩, .regular ⟨.polynomial 6,[390, 351, 30, 5, 319],⟨areaIndex (0,3,4),true,(84013/500000)⟩⟩,
   .regular ⟨.polynomial 51,[340, 25, 353, 11, 13, 365, 29],⟨areaIndex (2,5,7),true,(144493/1000000)⟩⟩, .regular ⟨.polynomial 61,[36, 348, 34, 353, 378, 5, 327],⟨areaIndex (4,7,8),true,(115513/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[393, 29, 33, 365, 392, 18, 322],⟨areaIndex (0,4,7),true,(127923/500000)⟩⟩, .regular ⟨.polynomial 53,[9, 343, 366, 350, 368, 347, 26],⟨areaIndex (1,5,8),true,(192777/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[390, 344, 35, 357, 14, 24, 282],⟨areaIndex (0,7,8),true,(74849/500000)⟩⟩, .regular ⟨.polynomial 55,[388, 6, 360],⟨areaIndex (0,2,5),true,(18153/62500)⟩⟩,
   .regular ⟨.polynomial 23,[8, 381, 353],⟨areaIndex (0,3,5),true,(40929/125000)⟩⟩, .regular ⟨.polynomial 56,[327, 3, 354],⟨areaIndex (1,3,8),false,(694627/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[365, 361, 6],⟨areaIndex (2,4,8),true,(301513/1000000)⟩⟩, .regular ⟨.polynomial 63,[353, 7, 349],⟨areaIndex (4,5,7),true,(301513/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(301513/1000000)⟩, ⟨areaIndex (2,4,8),true,(301513/1000000)⟩, ⟨areaIndex (1,3,8),false,(694627/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(40929/125000)⟩, ⟨areaIndex (0,2,5),true,(18153/62500)⟩, ⟨areaIndex (0,7,8),true,(74849/500000)⟩,
   ⟨areaIndex (1,5,8),true,(192777/1000000)⟩, ⟨areaIndex (0,4,7),true,(127923/500000)⟩, ⟨areaIndex (4,7,8),true,(115513/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(144493/1000000)⟩, ⟨areaIndex (0,3,4),true,(84013/500000)⟩, ⟨areaIndex (0,5,6),true,(1632/15625)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[275, 372, 383, 399, 19, 378, 27],⟨areaIndex (2,6,9),true,(1451/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[339, 0, 383, 394, 5, 19],⟨areaIndex (0,5,6),true,(104449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[337, 356, 387, 389, 403, 18, 23],⟨areaIndex (1,3,8),true,(91983/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[338, 357, 388, 390, 393, 29, 17],⟨areaIndex (3,7,8),true,(140431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[335, 30, 377, 379, 404, 7, 392],⟨areaIndex (0,5,7),true,(175551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 1, 36, 380, 383, 374, 20],⟨areaIndex (2,7,9),true,(121751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[332, 360, 29, 7, 375, 365, 19],⟨areaIndex (3,8,9),true,(95853/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[288, 357, 3, 364, 403, 11, 399],⟨areaIndex (0,2,8),true,(351579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[289, 358, 4, 365, 378, 17],⟨areaIndex (2,5,8),true,(7433/50000)⟩⟩, .regular ⟨.polynomial 37,[402, 7, 374],⟨areaIndex (0,2,5),true,(290449/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[403, 392, 9],⟨areaIndex (0,2,9),true,(3311/10000)⟩⟩, .regular ⟨.polynomial 2,[6, 392, 360],⟨areaIndex (0,5,9),true,(361551/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(361551/1000000)⟩, ⟨areaIndex (0,2,9),true,(3311/10000)⟩, ⟨areaIndex (0,2,5),true,(290449/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(7433/50000)⟩, ⟨areaIndex (0,2,8),true,(351579/1000000)⟩, ⟨areaIndex (3,8,9),true,(95853/500000)⟩,
   ⟨areaIndex (2,7,9),true,(121751/1000000)⟩, ⟨areaIndex (0,5,7),true,(175551/1000000)⟩, ⟨areaIndex (3,7,8),true,(140431/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(91983/200000)⟩, ⟨areaIndex (0,5,6),true,(104449/1000000)⟩, ⟨areaIndex (2,6,9),true,(1451/10000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 45,[369, 8, 362],⟨areaIndex (3,5,7),true,(326431/1000000)⟩⟩, .regular ⟨.polynomial 46,[370, 6, 361],⟨areaIndex (3,5,9),true,(188853/500000)⟩⟩,
   .regular ⟨.polynomial 57,[410, 401, 6, 24, 354],⟨areaIndex (0,3,8),true,(141459/1000000)⟩⟩, .regular ⟨.polynomial 48,[5, 397, 408, 3, 353],⟨areaIndex (0,5,6),true,(2089/20000)⟩⟩,
   .regular ⟨.polynomial 61,[23, 373, 21, 378, 403, 3, 352],⟨areaIndex (4,7,8),true,(115531/1000000)⟩⟩, .regular ⟨.polynomial 19,[418, 17, 20, 390, 417, 43, 347],⟨areaIndex (0,4,7),true,(63969/250000)⟩⟩,
   .regular ⟨.polynomial 54,[414, 368, 21, 381, 8, 14, 306],⟨areaIndex (0,7,8),true,(149703/1000000)⟩⟩, .regular ⟨.polynomial 55,[412, 3, 384],⟨areaIndex (0,2,5),true,(5809/20000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 405, 377],⟨areaIndex (0,3,5),true,(327459/1000000)⟩⟩, .regular ⟨.polynomial 62,[388, 384, 4],⟨areaIndex (2,4,8),true,(301531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[297, 394, 405, 421, 11, 400, 16],⟨areaIndex (2,6,9),true,(72551/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[363, 390, 5, 415, 360, 310],⟨areaIndex (3,4,7),false,(59337/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(59337/250000)⟩, ⟨areaIndex (2,6,9),true,(72551/500000)⟩, ⟨areaIndex (2,4,8),true,(301531/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(327459/1000000)⟩, ⟨areaIndex (0,2,5),true,(5809/20000)⟩, ⟨areaIndex (0,7,8),true,(149703/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(63969/250000)⟩, ⟨areaIndex (4,7,8),true,(115531/1000000)⟩, ⟨areaIndex (0,5,6),true,(2089/20000)⟩,
   ⟨areaIndex (0,3,8),true,(141459/1000000)⟩, ⟨areaIndex (3,5,9),true,(188853/500000)⟩, ⟨areaIndex (3,5,7),true,(326431/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[355, 50, 397, 399, 424, 3, 412],⟨areaIndex (0,5,7),true,(175557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[351, 379, 16, 3, 394, 384, 11],⟨areaIndex (3,8,9),true,(23967/125000)⟩⟩,
   .regular ⟨.polynomial 38,[419, 408, 3],⟨areaIndex (0,2,9),true,(165551/500000)⟩⟩, .regular ⟨.polynomial 2,[2, 408, 376],⟨areaIndex (0,5,9),true,(361557/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[385, 2, 376],⟨areaIndex (3,5,9),true,(47217/125000)⟩⟩, .regular ⟨.polynomial 48,[9, 411, 422, 1, 367],⟨areaIndex (0,5,6),true,(104451/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[12, 387, 11, 392, 417, 17, 366],⟨areaIndex (4,7,8),true,(115537/1000000)⟩⟩, .regular ⟨.polynomial 53,[47, 381, 404, 388, 406, 385, 7],⟨areaIndex (1,5,8),true,(96393/500000)⟩⟩,
   .regular ⟨.polynomial 62,[399, 395, 1],⟨areaIndex (2,4,8),true,(301537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[359, 387, 24, 0, 402, 392, 4],⟨areaIndex (3,8,9),true,(47937/250000)⟩⟩,
   .regular ⟨.polynomial 46,[391, 0, 382],⟨areaIndex (3,5,9),true,(94437/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(94437/250000)⟩, ⟨areaIndex (3,8,9),true,(47937/250000)⟩, ⟨areaIndex (2,4,8),true,(301537/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(96393/500000)⟩, ⟨areaIndex (4,7,8),true,(115537/1000000)⟩, ⟨areaIndex (0,5,6),true,(104451/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(47217/125000)⟩, ⟨areaIndex (0,5,9),true,(361557/1000000)⟩, ⟨areaIndex (0,2,9),true,(165551/500000)⟩,
   ⟨areaIndex (3,8,9),true,(23967/125000)⟩, ⟨areaIndex (0,5,7),true,(175557/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(165551/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(104451/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(361557/1000000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(62387/200000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(61203/200000)⟩, ⟨areaIndex (1,3,8),true,(91983/200000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(96393/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(326431/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(94437/250000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhppStage0
