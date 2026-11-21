module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppppmpmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppppmpmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((30119/62500),(824391/1000000)), ((179503/1000000),(105051/200000)), ((136707/200000),(866301/1000000)), ((652157/1000000),(907/1000)), ((136707/200000),(866301/1000000)), ((657513/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((18289/100000),(108309/200000)), ((135723/500000),(131571/200000)), ((122073/250000),(193519/250000)), ((393499/1000000),(699767/1000000)), ((858211/1000000),(1)), ((13213/62500),(481177/1000000))]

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
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (5,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(145789641521/200000000000)⟩, ⟨areaIndex (3,5,9),false,(708778377/1000000000)⟩, ⟨areaIndex (2,5,9),false,(129073264139/200000000000)⟩,
   ⟨areaIndex (2,4,9),false,(63293/200000)⟩, ⟨areaIndex (2,4,5),false,(866301/1000000)⟩, ⟨areaIndex (2,3,9),false,(5503263057/25000000000)⟩,
   ⟨areaIndex (2,3,7),false,(141561666529/200000000000)⟩, ⟨areaIndex (2,3,5),false,(187286249/200000000)⟩, ⟨areaIndex (2,3,4),false,(63293/200000)⟩,
   ⟨areaIndex (1,4,5),false,(866301/1000000)⟩, ⟨areaIndex (1,3,5),false,(983306221/1000000000)⟩, ⟨areaIndex (1,3,4),false,(15368406343/31250000000)⟩,
   ⟨areaIndex (0,3,9),false,(86949/125000)⟩, ⟨areaIndex (0,2,9),false,(58979221851/100000000000)⟩, ⟨areaIndex (0,2,4),false,(866301/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(895955259309/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(403205126493/500000000000)⟩, ⟨areaIndex (0,1,3),false,(173556358059/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(70926735861/200000000000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(133699/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(82491501867/250000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(385308356989/1000000000000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(104044740691/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (145789641521/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (708778377/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (129073264139/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (63293/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (866301/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (5503263057/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true false
      [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3])] (141561666529/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (187286249/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (63293/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (866301/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (983306221/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (15368406343/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (86949/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (58979221851/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (866301/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (895955259309/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (403205126493/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (173556358059/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (70926735861/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (133699/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (82491501867/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (385308356989/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (104044740691/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 2 1 3 7 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 7 2 3 5 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 9 2 3 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 0 5 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 4 0 5 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 3 5 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 5 0 1 3 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 5 0 3 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 5 0 4 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 9 0 1 3 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 7 0 2 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 5 7 0 1 2 3

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 9 1 2 4 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 9 1 3 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 0 2 3 4

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 8 0 2 4 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 9 0 1 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,2,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,2,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,2,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,3,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (4,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,1,3) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,3,9) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (0,4,9) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (1,2,4) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,3,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,5,8) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (2,5,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (3,5,9) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (3,7,9) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨0,4,5,7,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 0 3 1 2 5 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 0 3 1 2 5 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 1 3 0 2 5 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 2 4 0 3 7 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 5 1 3 7 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 3 7 2 4 5 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 4 8 2 3 5 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 5 9 2 3 7 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 7 8 2 3 4 5

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (0,1,7,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (4,5,8,9)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .fan (1,5,9) 7

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 2 4 0 5 7 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .fan (0,1,8) 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (0,2,8) 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨8,0,1,2,4⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (0,4,8,9)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (2,3,5,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def terms79 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation80 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (0,2,4,8)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (2,4,5,8)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 0 8 1 2 5 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 2 5 0 4 7 8

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (2,3,5,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (2,4,5,9)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .fan (2,3,5) 8

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .fan (0,2,4) 8

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 2 5 0 3 7 8

def clause91 : Clause := [(relation91.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   clause79_holds S hs,
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 64, 57],⟨areaIndex (2,4,7),false,(680301/1000000)⟩⟩, .regular ⟨.polynomial 1,[71, 39, 68, 49, 14],⟨areaIndex (1,2,3),true,(1939/15625)⟩⟩,
   .regular ⟨.polynomial 2,[72, 39, 67, 52, 16],⟨areaIndex (1,2,5),true,(52227/500000)⟩⟩, .regular ⟨.polynomial 3,[70, 38, 66, 44, 17],⟨areaIndex (2,3,8),true,(117561/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[70, 42, 66, 45, 19],⟨areaIndex (2,4,9),true,(11367/100000)⟩⟩, .regular ⟨.polynomial 5,[71, 39, 70, 41, 9],⟨areaIndex (0,2,7),true,(52227/500000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 34, 53, 44, 14],⟨areaIndex (1,3,9),true,(59229/500000)⟩⟩, .regular ⟨.polynomial 7,[52, 69, 32, 77, 0, 1, 22],⟨areaIndex (1,7,9),true,(2593/20000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 59, 35, 2, 46, 63, 10],⟨areaIndex (0,3,7),true,(79283/500000)⟩⟩, .regular ⟨.polynomial 9,[49, 60, 43, 68, 48, 62, 22],⟨areaIndex (3,5,7),true,(98709/500000)⟩⟩,
   .regular ⟨.polynomial 10,[65, 3, 61, 56, 63, 55, 27],⟨areaIndex (5,7,9),true,(116971/1000000)⟩⟩, .regular ⟨.polynomial 11,[65, 6, 30, 77, 64, 46, 15],⟨areaIndex (0,8,9),true,(96689/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(96689/1000000)⟩, ⟨areaIndex (5,7,9),true,(116971/1000000)⟩, ⟨areaIndex (3,5,7),true,(98709/500000)⟩,
   ⟨areaIndex (0,3,7),true,(79283/500000)⟩, ⟨areaIndex (1,7,9),true,(2593/20000)⟩, ⟨areaIndex (1,3,9),true,(59229/500000)⟩,
   ⟨areaIndex (0,2,7),true,(52227/500000)⟩, ⟨areaIndex (2,4,9),true,(11367/100000)⟩, ⟨areaIndex (2,3,8),true,(117561/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(52227/500000)⟩, ⟨areaIndex (1,2,3),true,(1939/15625)⟩, ⟨areaIndex (2,4,7),false,(680301/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[2, 47, 32, 53, 38, 49, 11],⟨areaIndex (3,5,8),true,(140137/1000000)⟩⟩, .regular ⟨.polynomial 13,[82, 47, 58, 78, 4, 10, 20],⟨areaIndex (0,1,7),true,(57159/500000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 79, 65, 54, 73, 48, 16],⟨areaIndex (0,3,7),true,(90209/500000)⟩⟩, .regular ⟨.polynomial 15,[37, 80, 66, 52, 71, 49, 17],⟨areaIndex (0,4,7),true,(195737/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[61, 78, 1, 64, 2, 54, 33],⟨areaIndex (2,7,9),true,(121287/1000000)⟩⟩, .regular ⟨.polynomial 17,[83, 43, 52, 2, 80, 47, 23],⟨areaIndex (0,4,8),true,(151549/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[88, 8, 16, 73, 87, 52, 33],⟨areaIndex (1,5,7),true,(10541/100000)⟩⟩, .regular ⟨.polynomial 19,[69, 38, 54, 61, 62, 52, 19],⟨areaIndex (1,2,8),true,(113287/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[65, 39, 46, 62, 64, 9, 21],⟨areaIndex (1,7,8),true,(95251/1000000)⟩⟩, .regular ⟨.polynomial 21,[62, 73, 82, 53, 87, 47, 36],⟨areaIndex (4,7,8),true,(48357/500000)⟩⟩,
   .regular ⟨.polynomial 22,[59, 74, 80, 54, 87, 0, 36],⟨areaIndex (5,7,8),true,(94869/1000000)⟩⟩, .regular ⟨.polynomial 23,[69, 74, 83, 15, 91, 48, 40],⟨areaIndex (5,7,9),true,(11817/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(11817/100000)⟩, ⟨areaIndex (5,7,8),true,(94869/1000000)⟩, ⟨areaIndex (4,7,8),true,(48357/500000)⟩,
   ⟨areaIndex (1,7,8),true,(95251/1000000)⟩, ⟨areaIndex (1,2,8),true,(113287/1000000)⟩, ⟨areaIndex (1,5,7),true,(10541/100000)⟩,
   ⟨areaIndex (0,4,8),true,(151549/1000000)⟩, ⟨areaIndex (2,7,9),true,(121287/1000000)⟩, ⟨areaIndex (0,4,7),true,(195737/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(90209/500000)⟩, ⟨areaIndex (0,1,7),true,(57159/500000)⟩, ⟨areaIndex (3,5,8),true,(140137/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[41, 10, 9],⟨areaIndex (1,3,7),false,(286523/500000)⟩⟩, .regular ⟨.polynomial 25,[19, 77, 57],⟨areaIndex (0,2,8),true,(145227/500000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 77, 9],⟨areaIndex (0,2,9),true,(318741/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 70, 62],⟨areaIndex (1,2,4),true,(299287/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[72, 7, 54],⟨areaIndex (1,3,7),true,(281251/1000000)⟩⟩, .regular ⟨.polynomial 29,[25, 61, 55],⟨areaIndex (2,3,7),true,(303561/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[65, 62, 8],⟨areaIndex (2,4,7),true,(141357/500000)⟩⟩, .regular ⟨.polynomial 31,[65, 63, 8],⟨areaIndex (2,5,8),true,(280869/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 56, 51],⟨areaIndex (3,5,9),true,(326137/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 54, 51],⟨areaIndex (4,7,9),true,(141357/500000)⟩⟩,
   .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [6, 45] ⟨areaIndex (1,2,3),true,(15541/100000)⟩, .support 35 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [60, 10] ⟨areaIndex (1,3,9),true,(61357/500000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(61357/500000)⟩, ⟨areaIndex (1,2,3),true,(15541/100000)⟩, ⟨areaIndex (4,7,9),true,(141357/500000)⟩,
   ⟨areaIndex (3,5,9),true,(326137/1000000)⟩, ⟨areaIndex (2,5,8),true,(280869/1000000)⟩, ⟨areaIndex (2,4,7),true,(141357/500000)⟩,
   ⟨areaIndex (2,3,7),true,(303561/1000000)⟩, ⟨areaIndex (1,3,7),true,(281251/1000000)⟩, ⟨areaIndex (1,2,4),true,(299287/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(318741/1000000)⟩, ⟨areaIndex (0,2,8),true,(145227/500000)⟩, ⟨areaIndex (1,3,7),false,(286523/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[1],⟨areaIndex (1,2,5),true,(15541/100000)⟩⟩, .regular ⟨.polynomial 37,[68],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[55, 9, 23, 24, 106, 48],⟨areaIndex (1,5,7),false,(107509/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[56, 10, 24, 25, 12, 87, 77],⟨areaIndex (2,7,9),true,(166163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[54, 75, 22, 14, 107, 81],⟨areaIndex (2,3,8),true,(119329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,3, true⟩,[54, 1, 92, 35, 58, 6, 5],⟨areaIndex (1,3,7),false,(531023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,2,3, true⟩,[55, 2, 93, 36, 57, 80],⟨areaIndex (2,3,7),false,(144883/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[56, 3, 94, 37, 103, 83, 10],⟨areaIndex (3,5,7),true,(3579/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[57, 4, 95, 38, 102, 81, 67],⟨areaIndex (4,5,7),true,(234103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[58, 5, 96, 39, 99, 13, 64],⟨areaIndex (5,7,8),true,(122623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[4, 72, 25, 90, 115, 31],⟨areaIndex (0,3,8),true,(7657/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,1,5, false⟩,[5, 73, 26, 91, 57, 8],⟨areaIndex (1,5,8),false,(3571/5000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(3571/5000)⟩, ⟨areaIndex (0,3,8),true,(7657/50000)⟩, ⟨areaIndex (5,7,8),true,(122623/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(234103/1000000)⟩, ⟨areaIndex (3,5,7),true,(3579/15625)⟩, ⟨areaIndex (2,3,7),false,(144883/250000)⟩,
   ⟨areaIndex (1,3,7),false,(531023/1000000)⟩, ⟨areaIndex (2,3,8),true,(119329/1000000)⟩, ⟨areaIndex (2,7,9),true,(166163/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(107509/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(15541/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[6, 74, 27, 92, 94, 4],⟨areaIndex (3,5,8),true,(80829/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[1, 3, 28, 30, 96, 80, 78],⟨areaIndex (3,4,7),true,(62467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 6, 84, 20, 120, 119, 118],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[8, 77, 83, 10, 117, 112, 35],⟨areaIndex (0,4,8),true,(217597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[9, 78, 84, 11, 89, 83, 7],⟨areaIndex (4,5,8),true,(109249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[57, 8, 87, 22, 67, 111],⟨areaIndex (0,4,7),false,(460237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[58, 9, 88, 23, 58],⟨areaIndex (2,4,7),false,(269599/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[59, 10, 89, 24, 58, 55],⟨areaIndex (4,7,9),false,(539227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[1, 34, 88, 91, 94, 84, 81],⟨areaIndex (3,8,9),true,(3127/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[57, 76, 78, 4, 41, 112, 108],⟨areaIndex (0,7,8),true,(106107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,2, false⟩,[2, 76, 79, 36, 30, 107, 106],⟨areaIndex (1,2,8),true,(64289/500000)⟩⟩, .regular ⟨.polynomial 38,[1, 85],⟨areaIndex (0,1,3),true,(705957/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(705957/1000000)⟩, ⟨areaIndex (1,2,8),true,(64289/500000)⟩, ⟨areaIndex (0,7,8),true,(106107/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(3127/25000)⟩, ⟨areaIndex (4,7,9),false,(539227/1000000)⟩, ⟨areaIndex (2,4,7),false,(269599/500000)⟩,
   ⟨areaIndex (0,4,7),false,(460237/1000000)⟩, ⟨areaIndex (4,5,8),true,(109249/500000)⟩, ⟨areaIndex (0,4,8),true,(217597/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (3,4,7),true,(62467/500000)⟩, ⟨areaIndex (3,5,8),true,(80829/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[2, 86],⟨areaIndex (0,2,3),true,(705957/1000000)⟩⟩, .regular ⟨.polynomial 40,[3, 39],⟨areaIndex (0,2,4),true,(709671/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[88, 16],⟨areaIndex (1,3,5),true,(722473/1000000)⟩⟩, .regular ⟨.polynomial 42,[89, 17],⟨areaIndex (2,3,5),true,(722473/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[42, 18],⟨areaIndex (2,4,5),true,(726187/1000000)⟩⟩, .regular ⟨.polynomial 44,[82, 14, 36],⟨areaIndex (0,3,7),false,(431907/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 54, 9],⟨areaIndex (0,3,9),true,(374909/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 55, 88],⟨areaIndex (0,4,9),true,(203643/500000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 111, 103],⟨areaIndex (1,2,4),true,(157289/500000)⟩⟩, .regular ⟨.polynomial 48,[28, 101, 95],⟨areaIndex (2,3,7),true,(305329/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[104, 102, 24],⟨areaIndex (2,5,8),true,(308623/1000000)⟩⟩, .regular ⟨.polynomial 50,[105, 31, 47],⟨areaIndex (2,5,9),true,(377333/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(377333/1000000)⟩, ⟨areaIndex (2,5,8),true,(308623/1000000)⟩, ⟨areaIndex (2,3,7),true,(305329/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(157289/500000)⟩, ⟨areaIndex (0,4,9),true,(203643/500000)⟩, ⟨areaIndex (0,3,9),true,(374909/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(431907/1000000)⟩, ⟨areaIndex (2,4,5),true,(726187/1000000)⟩, ⟨areaIndex (2,3,5),true,(722473/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(722473/1000000)⟩, ⟨areaIndex (0,2,4),true,(709671/1000000)⟩, ⟨areaIndex (0,2,3),true,(705957/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 51,[23, 15, 91],⟨areaIndex (3,5,9),true,(189869/500000)⟩⟩, .regular ⟨.polynomial 52,[99, 16, 91],⟨areaIndex (3,7,9),true,(7777/25000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 132, 142, 135, 90],⟨areaIndex (0,3,5),true,(46707/500000)⟩⟩, .regular ⟨.polynomial 54,[133, 126, 7, 130, 21],⟨areaIndex (0,5,9),true,(25273/250000)⟩⟩,
   .regular ⟨.polynomial 55,[117, 5, 12, 111, 80],⟨areaIndex (2,3,8),true,(12519/100000)⟩⟩, .regular ⟨.polynomial 56,[118, 5, 115, 12, 39],⟨areaIndex (2,4,9),true,(65041/500000)⟩⟩,
   .regular ⟨.polynomial 57,[43, 5, 15, 116, 40],⟨areaIndex (1,3,9),true,(27829/200000)⟩⟩, .regular ⟨.polynomial 58,[147, 14, 137, 42, 88],⟨areaIndex (0,2,5),true,(47321/500000)⟩⟩,
   .regular ⟨.polynomial 59,[29, 106, 22, 51, 14],⟨areaIndex (1,7,8),true,(102389/1000000)⟩⟩, .regular ⟨.polynomial 60,[44, 66, 115, 21, 130, 6, 96],⟨areaIndex (1,5,7),true,(114269/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[45, 15, 10, 22, 130, 7, 97],⟨areaIndex (1,5,9),true,(372041/1000000)⟩⟩, .regular ⟨.polynomial 62,[3, 54, 117, 23, 138, 48, 93],⟨areaIndex (0,2,7),true,(108537/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(108537/1000000)⟩, ⟨areaIndex (1,5,9),true,(372041/1000000)⟩, ⟨areaIndex (1,5,7),true,(114269/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(102389/1000000)⟩, ⟨areaIndex (0,2,5),true,(47321/500000)⟩, ⟨areaIndex (1,3,9),true,(27829/200000)⟩,
   ⟨areaIndex (2,4,9),true,(65041/500000)⟩, ⟨areaIndex (2,3,8),true,(12519/100000)⟩, ⟨areaIndex (0,5,9),true,(25273/250000)⟩,
   ⟨areaIndex (0,3,5),true,(46707/500000)⟩, ⟨areaIndex (3,7,9),true,(7777/25000)⟩, ⟨areaIndex (3,5,9),true,(189869/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[139, 5, 135, 21, 8, 55, 101],⟨areaIndex (5,7,9),true,(125103/1000000)⟩⟩, .regular ⟨.polynomial 63,[70, 120, 111, 23, 27, 126, 30],⟨areaIndex (0,3,8),true,(179831/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[140, 8, 105, 24, 10, 121, 90],⟨areaIndex (0,8,9),true,(50501/500000)⟩⟩, .regular ⟨.polynomial 12,[43, 122, 41, 128, 113, 22, 32],⟨areaIndex (3,5,8),true,(48791/250000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 8, 139, 24, 21, 122, 90],⟨areaIndex (0,3,7),true,(50939/250000)⟩⟩, .regular ⟨.polynomial 15,[55, 9, 140, 24, 21, 123, 91],⟨areaIndex (0,4,7),true,(204797/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[61, 18, 16, 53, 11, 124, 52],⟨areaIndex (1,7,9),true,(2884/15625)⟩⟩, .regular ⟨.polynomial 65,[26, 117, 20, 41, 126, 47, 48],⟨areaIndex (4,5,8),true,(13739/62500)⟩⟩,
   .regular ⟨.polynomial 66,[19, 127, 20, 121, 130, 0, 54],⟨areaIndex (4,8,9),true,(50083/500000)⟩⟩, .regular ⟨.polynomial 19,[24, 112, 128, 10, 136, 21, 93],⟨areaIndex (1,2,8),true,(6787/50000)⟩⟩,
   .regular ⟨.polynomial 67,[24, 113, 120, 22, 17, 9, 95],⟨areaIndex (2,7,8),true,(111669/1000000)⟩⟩, .regular ⟨.polynomial 68,[136, 49, 126, 0, 30, 121, 57],⟨areaIndex (4,7,8),true,(20797/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(20797/200000)⟩, ⟨areaIndex (2,7,8),true,(111669/1000000)⟩, ⟨areaIndex (1,2,8),true,(6787/50000)⟩,
   ⟨areaIndex (4,8,9),true,(50083/500000)⟩, ⟨areaIndex (4,5,8),true,(13739/62500)⟩, ⟨areaIndex (1,7,9),true,(2884/15625)⟩,
   ⟨areaIndex (0,4,7),true,(204797/1000000)⟩, ⟨areaIndex (0,3,7),true,(50939/250000)⟩, ⟨areaIndex (3,5,8),true,(48791/250000)⟩,
   ⟨areaIndex (0,8,9),true,(50501/500000)⟩, ⟨areaIndex (0,3,8),true,(179831/1000000)⟩, ⟨areaIndex (5,7,9),true,(125103/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[33, 147, 21, 5, 164, 22, 113],⟨areaIndex (5,7,9),true,(65317/500000)⟩⟩, .regular ⟨.polynomial 24,[114, 46, 8],⟨areaIndex (1,3,7),false,(254701/500000)⟩⟩,
   .regular ⟨.polynomial 69,[47, 40, 17],⟨areaIndex (0,1,8),true,(4539/12500)⟩⟩, .regular ⟨.polynomial 25,[15, 41, 4],⟨areaIndex (0,2,8),true,(326313/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 151, 60],⟨areaIndex (0,2,9),true,(3677/10000)⟩⟩, .regular ⟨.polynomial 27,[7, 144, 136],⟨areaIndex (1,2,4),true,(16087/50000)⟩⟩,
   .regular ⟨.polynomial 28,[146, 21, 128],⟨areaIndex (1,3,7),true,(288389/1000000)⟩⟩, .regular ⟨.polynomial 29,[26, 8, 129],⟨areaIndex (2,3,7),true,(329859/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[139, 9, 8],⟨areaIndex (2,4,7),true,(154327/500000)⟩⟩, .regular ⟨.polynomial 31,[139, 10, 59],⟨areaIndex (2,5,8),true,(81823/250000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 49, 125],⟨areaIndex (3,5,9),true,(103311/250000)⟩⟩, .regular ⟨.polynomial 70,[15, 14, 126],⟨areaIndex (4,5,9),true,(41299/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(41299/100000)⟩, ⟨areaIndex (3,5,9),true,(103311/250000)⟩, ⟨areaIndex (2,5,8),true,(81823/250000)⟩,
   ⟨areaIndex (2,4,7),true,(154327/500000)⟩, ⟨areaIndex (2,3,7),true,(329859/1000000)⟩, ⟨areaIndex (1,3,7),true,(288389/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(16087/50000)⟩, ⟨areaIndex (0,2,9),true,(3677/10000)⟩, ⟨areaIndex (0,2,8),true,(326313/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(4539/12500)⟩, ⟨areaIndex (1,3,7),false,(254701/500000)⟩, ⟨areaIndex (5,7,9),true,(65317/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[12, 15, 126],⟨areaIndex (4,7,9),true,(297151/1000000)⟩⟩, .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [7, 120] ⟨areaIndex (1,2,3),true,(167069/1000000)⟩,
   .support 35 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [36, 12] ⟨areaIndex (1,3,9),true,(156177/1000000)⟩, .regular ⟨.polynomial 36,[1],⟨areaIndex (1,2,5),true,(167069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[129, 9, 23, 61, 11, 160, 150],⟨areaIndex (2,7,9),true,(18429/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[130, 157, 27, 14, 181, 123],⟨areaIndex (1,5,8),false,(166047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[128, 149, 62, 14, 53, 155],⟨areaIndex (2,3,8),true,(126147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[128, 2, 166, 31, 40, 51, 8],⟨areaIndex (3,5,7),true,(125731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[129, 3, 167, 32, 128, 121],⟨areaIndex (3,7,9),false,(246307/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[130, 4, 168, 33, 175, 52, 9],⟨areaIndex (4,5,7),true,(251729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[131, 5, 169, 34, 172, 12, 137],⟨areaIndex (5,7,8),true,(129943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[5, 0, 38, 37, 166, 150, 148],⟨areaIndex (3,4,7),true,(129389/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(129389/1000000)⟩, ⟨areaIndex (5,7,8),true,(129943/1000000)⟩, ⟨areaIndex (4,5,7),true,(251729/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(246307/500000)⟩, ⟨areaIndex (3,5,7),true,(125731/500000)⟩, ⟨areaIndex (2,3,8),true,(126147/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(166047/250000)⟩, ⟨areaIndex (2,7,9),true,(18429/100000)⟩, ⟨areaIndex (1,2,5),true,(167069/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(156177/1000000)⟩, ⟨areaIndex (1,2,3),true,(167069/1000000)⟩, ⟨areaIndex (4,7,9),true,(297151/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[82, 4, 154, 16, 190, 60, 188],⟨areaIndex (0,1,7),true,(3117/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[83, 5, 155, 17, 9, 58],⟨areaIndex (1,5,7),true,(60199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[84, 6, 156, 18, 84],⟨areaIndex (2,3,7),false,(281269/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[0, 149, 28, 8, 61, 184, 33],⟨areaIndex (0,4,8),true,(226761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 150, 29, 9, 59, 155, 6],⟨areaIndex (4,5,8),true,(116637/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[129, 7, 159, 20, 139, 183],⟨areaIndex (0,4,7),false,(431513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[130, 8, 160, 21, 130],⟨areaIndex (2,4,7),false,(130393/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[131, 2, 21, 162, 25, 15],⟨areaIndex (1,2,8),true,(13949/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[132, 3, 22, 163, 169, 64],⟨areaIndex (2,3,8),true,(128071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[2, 33, 34, 164, 167, 157, 55],⟨areaIndex (3,8,9),true,(26377/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[131, 149, 0, 42, 41, 185, 181],⟨areaIndex (0,7,8),true,(26883/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,5, true⟩,[14, 149, 1, 157, 56, 186, 55],⟨areaIndex (0,5,8),true,(18921/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(18921/200000)⟩, ⟨areaIndex (0,7,8),true,(26883/250000)⟩, ⟨areaIndex (3,8,9),true,(26377/200000)⟩,
   ⟨areaIndex (2,3,8),true,(128071/1000000)⟩, ⟨areaIndex (1,2,8),true,(13949/100000)⟩, ⟨areaIndex (2,4,7),false,(130393/250000)⟩,
   ⟨areaIndex (0,4,7),false,(431513/1000000)⟩, ⟨areaIndex (4,5,8),true,(116637/500000)⟩, ⟨areaIndex (0,4,8),true,(226761/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(281269/500000)⟩, ⟨areaIndex (1,5,7),true,(60199/500000)⟩, ⟨areaIndex (0,1,7),true,(3117/20000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 38,[1, 158],⟨areaIndex (0,1,3),true,(353691/500000)⟩⟩, .regular ⟨.polynomial 40,[2, 37],⟨areaIndex (0,2,4),true,(718367/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[160, 15],⟨areaIndex (1,3,5),true,(729793/1000000)⟩⟩, .regular ⟨.polynomial 42,[161, 16],⟨areaIndex (2,3,5),true,(729793/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[40, 17],⟨areaIndex (2,4,5),true,(370389/500000)⟩⟩, .regular ⟨.polynomial 45,[51, 50, 7],⟨areaIndex (0,3,9),true,(206359/500000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 51, 45],⟨areaIndex (0,4,9),true,(427929/1000000)⟩⟩, .regular ⟨.polynomial 47,[11, 182, 174],⟨areaIndex (1,2,4),true,(32549/100000)⟩⟩,
   .regular ⟨.polynomial 71,[18, 49, 43],⟨areaIndex (1,5,9),true,(54451/125000)⟩⟩, .regular ⟨.polynomial 48,[12, 46, 167],⟨areaIndex (2,3,7),true,(16637/50000)⟩⟩,
   .regular ⟨.polynomial 49,[176, 47, 23],⟨areaIndex (2,5,8),true,(83653/250000)⟩⟩, .regular ⟨.polynomial 50,[177, 30, 46],⟨areaIndex (2,5,9),true,(101981/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(101981/250000)⟩, ⟨areaIndex (2,5,8),true,(83653/250000)⟩, ⟨areaIndex (2,3,7),true,(16637/50000)⟩,
   ⟨areaIndex (1,5,9),true,(54451/125000)⟩, ⟨areaIndex (1,2,4),true,(32549/100000)⟩, ⟨areaIndex (0,4,9),true,(427929/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(206359/500000)⟩, ⟨areaIndex (2,4,5),true,(370389/500000)⟩, ⟨areaIndex (2,3,5),true,(729793/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(729793/1000000)⟩, ⟨areaIndex (0,2,4),true,(718367/1000000)⟩, ⟨areaIndex (0,1,3),true,(353691/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 51,[56, 14, 163],⟨areaIndex (3,5,9),true,(420049/1000000)⟩⟩, .regular ⟨.polynomial 52,[171, 15, 163],⟨areaIndex (3,7,9),true,(63577/200000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 204, 214, 207, 162],⟨areaIndex (0,3,5),true,(46789/500000)⟩⟩, .regular ⟨.polynomial 54,[205, 198, 8, 202, 21],⟨areaIndex (0,5,9),true,(112271/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[8, 182, 36, 43, 152],⟨areaIndex (1,2,7),true,(94467/1000000)⟩⟩, .regular ⟨.polynomial 55,[190, 6, 13, 184, 153],⟨areaIndex (2,3,8),true,(129987/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[191, 6, 188, 13, 112],⟨areaIndex (2,4,9),true,(136087/1000000)⟩⟩, .regular ⟨.polynomial 58,[219, 14, 209, 39, 160],⟨areaIndex (0,2,5),true,(4873/50000)⟩⟩,
   .regular ⟨.polynomial 60,[40, 63, 186, 19, 3, 5, 167],⟨areaIndex (1,5,7),true,(121287/1000000)⟩⟩, .regular ⟨.polynomial 62,[1, 50, 187, 20, 208, 43, 163],⟨areaIndex (0,2,7),true,(13911/125000)⟩⟩,
   .regular ⟨.polynomial 63,[65, 189, 180, 20, 23, 195, 27],⟨areaIndex (0,3,8),true,(38397/200000)⟩⟩, .regular ⟨.polynomial 73,[210, 4, 206, 18, 7, 50, 169],⟨areaIndex (5,7,9),true,(26827/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(26827/200000)⟩, ⟨areaIndex (0,3,8),true,(38397/200000)⟩, ⟨areaIndex (0,2,7),true,(13911/125000)⟩,
   ⟨areaIndex (1,5,7),true,(121287/1000000)⟩, ⟨areaIndex (0,2,5),true,(4873/50000)⟩, ⟨areaIndex (2,4,9),true,(136087/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(129987/1000000)⟩, ⟨areaIndex (1,2,7),true,(94467/1000000)⟩, ⟨areaIndex (0,5,9),true,(112271/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(46789/500000)⟩, ⟨areaIndex (3,7,9),true,(63577/200000)⟩, ⟨areaIndex (3,5,9),true,(420049/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 11,[24, 5, 175, 22, 8, 191, 160],⟨areaIndex (0,8,9),true,(3251/31250)⟩⟩, .regular ⟨.polynomial 12,[41, 192, 38, 198, 183, 20, 30],⟨areaIndex (3,5,8),true,(26279/125000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 6, 209, 22, 20, 192, 160],⟨areaIndex (0,3,7),true,(106323/500000)⟩⟩, .regular ⟨.polynomial 15,[50, 7, 210, 22, 20, 193, 161],⟨areaIndex (0,4,7),true,(213289/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[57, 16, 14, 48, 49, 194, 122],⟨areaIndex (1,7,9),true,(204271/1000000)⟩⟩, .regular ⟨.polynomial 65,[24, 187, 18, 41, 196, 45, 38],⟨areaIndex (4,5,8),true,(241003/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[17, 197, 18, 191, 200, 0, 124],⟨areaIndex (4,8,9),true,(13701/125000)⟩⟩, .regular ⟨.polynomial 19,[23, 182, 198, 22, 206, 19, 163],⟨areaIndex (1,2,8),true,(29829/200000)⟩⟩,
   .regular ⟨.polynomial 20,[61, 183, 190, 23, 208, 8, 165],⟨areaIndex (1,7,8),true,(28149/250000)⟩⟩, .regular ⟨.polynomial 67,[23, 184, 191, 21, 15, 9, 166],⟨areaIndex (2,7,8),true,(121783/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[207, 47, 197, 0, 29, 192, 128],⟨areaIndex (4,7,8),true,(53799/500000)⟩⟩, .regular ⟨.polynomial 23,[32, 218, 20, 6, 235, 21, 184],⟨areaIndex (5,7,9),true,(134307/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(134307/1000000)⟩, ⟨areaIndex (4,7,8),true,(53799/500000)⟩, ⟨areaIndex (2,7,8),true,(121783/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(28149/250000)⟩, ⟨areaIndex (1,2,8),true,(29829/200000)⟩, ⟨areaIndex (4,8,9),true,(13701/125000)⟩,
   ⟨areaIndex (4,5,8),true,(241003/1000000)⟩, ⟨areaIndex (1,7,9),true,(204271/1000000)⟩, ⟨areaIndex (0,4,7),true,(213289/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(106323/500000)⟩, ⟨areaIndex (3,5,8),true,(26279/125000)⟩, ⟨areaIndex (0,8,9),true,(3251/31250)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 24,[185, 47, 9],⟨areaIndex (1,3,7),false,(249643/500000)⟩⟩, .regular ⟨.polynomial 69,[48, 38, 4],⟨areaIndex (0,1,8),true,(187989/500000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 221, 57],⟨areaIndex (0,2,9),true,(194289/500000)⟩⟩, .regular ⟨.polynomial 27,[7, 214, 206],⟨areaIndex (1,2,4),true,(67029/200000)⟩⟩,
   .regular ⟨.polynomial 28,[216, 7, 198],⟨areaIndex (1,3,7),true,(74649/250000)⟩⟩, .regular ⟨.polynomial 29,[23, 7, 199],⟨areaIndex (2,3,7),true,(34477/100000)⟩⟩,
   .regular ⟨.polynomial 30,[209, 8, 7],⟨areaIndex (2,4,7),true,(322381/1000000)⟩⟩, .regular ⟨.polynomial 31,[209, 9, 56],⟨areaIndex (2,5,8),true,(172363/500000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 46, 195],⟨areaIndex (3,5,9),true,(435117/1000000)⟩⟩, .regular ⟨.polynomial 70,[15, 14, 196],⟨areaIndex (4,5,9),true,(443611/1000000)⟩⟩,
   .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [6, 189] ⟨areaIndex (1,2,3),true,(17403/100000)⟩, .support 35 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [33, 10] ⟨areaIndex (1,3,9),true,(162737/1000000)⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(162737/1000000)⟩, ⟨areaIndex (1,2,3),true,(17403/100000)⟩, ⟨areaIndex (4,5,9),true,(443611/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(435117/1000000)⟩, ⟨areaIndex (2,5,8),true,(172363/500000)⟩, ⟨areaIndex (2,4,7),true,(322381/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(34477/100000)⟩, ⟨areaIndex (1,3,7),true,(74649/250000)⟩, ⟨areaIndex (1,2,4),true,(67029/200000)⟩,
   ⟨areaIndex (0,2,9),true,(194289/500000)⟩, ⟨areaIndex (0,1,8),true,(187989/500000)⟩, ⟨areaIndex (1,3,7),false,(249643/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 36,[1],⟨areaIndex (1,2,5),true,(17403/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[198, 8, 22, 60, 10, 229, 219],⟨areaIndex (2,7,9),true,(38941/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[199, 226, 27, 12, 250, 192],⟨areaIndex (1,5,8),false,(40651/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[196, 1, 234, 29, 36, 47, 6],⟨areaIndex (3,5,7),true,(258343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[197, 2, 235, 30, 242, 47, 6],⟨areaIndex (4,5,7),true,(2613/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[198, 3, 236, 31, 53, 9, 204],⟨areaIndex (5,7,8),true,(66611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[3, 0, 21, 33, 233, 217, 215],⟨areaIndex (3,4,7),true,(131097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[149, 3, 221, 13, 257, 54, 255],⟨areaIndex (0,1,7),true,(38999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[150, 4, 222, 14, 7, 53],⟨areaIndex (1,5,7),true,(124399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[151, 5, 223, 15, 151],⟨areaIndex (2,3,7),false,(555657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[0, 216, 24, 40, 56, 251, 30],⟨areaIndex (0,4,8),true,(232419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[195, 6, 225, 16, 57, 39],⟨areaIndex (0,2,7),true,(113387/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(113387/1000000)⟩, ⟨areaIndex (0,4,8),true,(232419/1000000)⟩, ⟨areaIndex (2,3,7),false,(555657/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(124399/1000000)⟩, ⟨areaIndex (0,1,7),true,(38999/250000)⟩, ⟨areaIndex (3,4,7),true,(131097/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(66611/500000)⟩, ⟨areaIndex (4,5,7),true,(2613/10000)⟩, ⟨areaIndex (3,5,7),true,(258343/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(40651/62500)⟩, ⟨areaIndex (2,7,9),true,(38941/200000)⟩, ⟨areaIndex (1,2,5),true,(17403/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[196, 7, 226, 17, 206, 250],⟨areaIndex (0,4,7),false,(52039/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[197, 8, 227, 18, 197],⟨areaIndex (2,4,7),false,(512001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[198, 9, 228, 19, 197, 194],⟨areaIndex (4,7,9),false,(263139/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[199, 33, 19, 230, 209, 253],⟨areaIndex (0,4,8),false,(13081/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[200, 34, 20, 231, 24, 15],⟨areaIndex (1,2,8),true,(76023/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[201, 35, 21, 232, 238, 61],⟨areaIndex (2,3,8),true,(32887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[4, 31, 32, 233, 236, 226, 52],⟨areaIndex (3,8,9),true,(16731/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[200, 218, 0, 41, 40, 254, 250],⟨areaIndex (0,7,8),true,(54349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[5, 218, 37, 33, 258, 255, 52],⟨areaIndex (0,5,8),true,(96939/1000000)⟩⟩, .regular ⟨.polynomial 38,[1, 227],⟨areaIndex (0,1,3),true,(177137/250000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 35],⟨areaIndex (0,2,4),true,(361573/500000)⟩⟩, .regular ⟨.polynomial 41,[229, 17],⟨areaIndex (1,3,5),true,(45817/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(45817/62500)⟩, ⟨areaIndex (0,2,4),true,(361573/500000)⟩, ⟨areaIndex (0,1,3),true,(177137/250000)⟩,
   ⟨areaIndex (0,5,8),true,(96939/1000000)⟩, ⟨areaIndex (0,7,8),true,(54349/500000)⟩, ⟨areaIndex (3,8,9),true,(16731/125000)⟩,
   ⟨areaIndex (2,3,8),true,(32887/250000)⟩, ⟨areaIndex (1,2,8),true,(76023/500000)⟩, ⟨areaIndex (0,4,8),false,(13081/31250)⟩,
   ⟨areaIndex (4,7,9),false,(263139/500000)⟩, ⟨areaIndex (2,4,7),false,(512001/1000000)⟩, ⟨areaIndex (0,4,7),false,(52039/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 42,[230, 18],⟨areaIndex (2,3,5),true,(45817/62500)⟩⟩, .regular ⟨.polynomial 43,[38, 19],⟨areaIndex (2,4,5),true,(74767/100000)⟩⟩,
   .regular ⟨.polynomial 74,[18, 6, 41],⟨areaIndex (0,1,8),true,(37729/100000)⟩⟩, .regular ⟨.polynomial 75,[15, 7, 41],⟨areaIndex (0,2,8),true,(85967/250000)⟩⟩,
   .regular ⟨.polynomial 45,[53, 51, 9],⟨areaIndex (0,3,9),true,(85973/200000)⟩⟩, .regular ⟨.polynomial 46,[18, 52, 46],⟨areaIndex (0,4,9),true,(446059/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 253, 245],⟨areaIndex (1,2,4),true,(169023/500000)⟩⟩, .regular ⟨.polynomial 71,[22, 50, 43],⟨areaIndex (1,5,9),true,(462977/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 46, 238],⟨areaIndex (2,3,7),true,(346331/1000000)⟩⟩, .regular ⟨.polynomial 49,[247, 47, 27],⟨areaIndex (2,5,8),true,(69601/200000)⟩⟩,
   .regular ⟨.polynomial 50,[248, 32, 46],⟨areaIndex (2,5,9),true,(105503/250000)⟩⟩, .regular ⟨.polynomial 51,[57, 16, 234],⟨areaIndex (3,5,9),true,(10927/25000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(10927/25000)⟩, ⟨areaIndex (2,5,9),true,(105503/250000)⟩, ⟨areaIndex (2,5,8),true,(69601/200000)⟩,
   ⟨areaIndex (2,3,7),true,(346331/1000000)⟩, ⟨areaIndex (1,5,9),true,(462977/1000000)⟩, ⟨areaIndex (1,2,4),true,(169023/500000)⟩,
   ⟨areaIndex (0,4,9),true,(446059/1000000)⟩, ⟨areaIndex (0,3,9),true,(85973/200000)⟩, ⟨areaIndex (0,2,8),true,(85967/250000)⟩,
   ⟨areaIndex (0,1,8),true,(37729/100000)⟩, ⟨areaIndex (2,4,5),true,(74767/100000)⟩, ⟨areaIndex (2,3,5),true,(45817/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 52,[242, 17, 234],⟨areaIndex (3,7,9),true,(39981/125000)⟩⟩, .regular ⟨.polynomial 53,[15, 275, 285, 278, 233],⟨areaIndex (0,3,5),true,(93713/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[276, 269, 8, 273, 25],⟨areaIndex (0,5,9),true,(6021/50000)⟩⟩, .regular ⟨.polynomial 5,[16, 253, 67, 44, 223],⟨areaIndex (0,2,7),true,(1139/10000)⟩⟩,
   .regular ⟨.polynomial 72,[9, 254, 39, 45, 224],⟨areaIndex (1,2,7),true,(25263/250000)⟩⟩, .regular ⟨.polynomial 55,[262, 7, 16, 256, 225],⟨areaIndex (2,3,8),true,(66203/500000)⟩⟩,
   .regular ⟨.polynomial 56,[263, 7, 260, 16, 184],⟨areaIndex (2,4,9),true,(13887/100000)⟩⟩, .regular ⟨.polynomial 58,[291, 17, 281, 42, 232],⟨areaIndex (0,2,5),true,(98947/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[17, 259, 16, 267, 28],⟨areaIndex (1,2,8),true,(80111/500000)⟩⟩, .regular ⟨.polynomial 60,[44, 66, 259, 23, 4, 7, 240],⟨areaIndex (1,5,7),true,(125421/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[67, 261, 252, 23, 26, 267, 32],⟨areaIndex (0,3,8),true,(198361/1000000)⟩⟩, .regular ⟨.polynomial 73,[282, 4, 278, 21, 8, 52, 241],⟨areaIndex (5,7,9),true,(27997/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(27997/200000)⟩, ⟨areaIndex (0,3,8),true,(198361/1000000)⟩, ⟨areaIndex (1,5,7),true,(125421/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(80111/500000)⟩, ⟨areaIndex (0,2,5),true,(98947/1000000)⟩, ⟨areaIndex (2,4,9),true,(13887/100000)⟩,
   ⟨areaIndex (2,3,8),true,(66203/500000)⟩, ⟨areaIndex (1,2,7),true,(25263/250000)⟩, ⟨areaIndex (0,2,7),true,(1139/10000)⟩,
   ⟨areaIndex (0,5,9),true,(6021/50000)⟩, ⟨areaIndex (0,3,5),true,(93713/1000000)⟩, ⟨areaIndex (3,7,9),true,(39981/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 11,[27, 5, 247, 25, 9, 263, 232],⟨areaIndex (0,8,9),true,(53049/500000)⟩⟩, .regular ⟨.polynomial 12,[45, 264, 43, 270, 255, 23, 35],⟨areaIndex (3,5,8),true,(2719/12500)⟩⟩,
   .regular ⟨.polynomial 14,[13, 6, 281, 25, 21, 264, 232],⟨areaIndex (0,3,7),true,(108311/500000)⟩⟩, .regular ⟨.polynomial 64,[58, 16, 14, 50, 51, 265, 193],⟨areaIndex (1,7,9),true,(54247/250000)⟩⟩,
   .regular ⟨.polynomial 17,[29, 258, 267, 1, 24, 45, 42],⟨areaIndex (0,4,8),true,(238417/1000000)⟩⟩, .regular ⟨.polynomial 65,[27, 259, 19, 46, 268, 49, 43],⟨areaIndex (4,5,8),true,(250481/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[18, 269, 19, 263, 272, 0, 196],⟨areaIndex (4,8,9),true,(11377/100000)⟩⟩, .regular ⟨.polynomial 20,[62, 254, 261, 23, 279, 7, 236],⟨areaIndex (1,7,8),true,(59147/500000)⟩⟩,
   .regular ⟨.polynomial 67,[23, 255, 262, 21, 14, 8, 237],⟨areaIndex (2,7,8),true,(25393/200000)⟩⟩, .regular ⟨.polynomial 68,[278, 51, 268, 0, 31, 263, 199],⟨areaIndex (4,7,8),true,(109319/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[50, 38, 2],⟨areaIndex (0,1,8),true,(95747/250000)⟩⟩, .regular ⟨.polynomial 26,[19, 290, 57],⟨areaIndex (0,2,9),true,(80321/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(80321/200000)⟩, ⟨areaIndex (0,1,8),true,(95747/250000)⟩, ⟨areaIndex (4,7,8),true,(109319/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(25393/200000)⟩, ⟨areaIndex (1,7,8),true,(59147/500000)⟩, ⟨areaIndex (4,8,9),true,(11377/100000)⟩,
   ⟨areaIndex (4,5,8),true,(250481/1000000)⟩, ⟨areaIndex (0,4,8),true,(238417/1000000)⟩, ⟨areaIndex (1,7,9),true,(54247/250000)⟩,
   ⟨areaIndex (0,3,7),true,(108311/500000)⟩, ⟨areaIndex (3,5,8),true,(2719/12500)⟩, ⟨areaIndex (0,8,9),true,(53049/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 77,[7, 11, 5],⟨areaIndex (0,4,9),true,(91657/200000)⟩⟩, .regular ⟨.polynomial 27,[16, 284, 276],⟨areaIndex (1,2,4),true,(173111/500000)⟩⟩,
   .regular ⟨.polynomial 28,[286, 6, 268],⟨areaIndex (1,3,7),true,(152147/500000)⟩⟩, .regular ⟨.polynomial 78,[205, 248, 28],⟨areaIndex (3,5,9),false,(705119/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 7, 270],⟨areaIndex (2,3,7),true,(352371/1000000)⟩⟩, .regular ⟨.polynomial 30,[280, 8, 7],⟨areaIndex (2,4,7),true,(82321/250000)⟩⟩,
   .regular ⟨.polynomial 31,[280, 9, 60],⟨areaIndex (2,5,8),true,(353187/1000000)⟩⟩, .regular ⟨.polynomial 32,[17, 48, 266],⟨areaIndex (3,5,9),true,(27773/62500)⟩⟩,
   .regular ⟨.polynomial 70,[14, 13, 267],⟨areaIndex (4,5,9),true,(457251/1000000)⟩⟩, .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [7, 260] ⟨areaIndex (1,2,3),true,(179781/1000000)⟩,
   .regular ⟨.polynomial 36,[0],⟨areaIndex (1,2,5),true,(179781/1000000)⟩⟩, .regular ⟨.polynomial 79,[45],⟨areaIndex (2,3,4),false,(25233/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(25233/100000)⟩, ⟨areaIndex (1,2,5),true,(179781/1000000)⟩, ⟨areaIndex (1,2,3),true,(179781/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(457251/1000000)⟩, ⟨areaIndex (3,5,9),true,(27773/62500)⟩, ⟨areaIndex (2,5,8),true,(353187/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(82321/250000)⟩, ⟨areaIndex (2,3,7),true,(352371/1000000)⟩, ⟨areaIndex (3,5,9),false,(705119/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(152147/500000)⟩, ⟨areaIndex (1,2,4),true,(173111/500000)⟩, ⟨areaIndex (0,4,9),true,(91657/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[269, 9, 21, 64, 12, 300, 290],⟨areaIndex (2,7,9),true,(100607/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[270, 297, 26, 14, 321, 263],⟨areaIndex (1,5,8),false,(643191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[267, 1, 305, 34, 36, 49, 6],⟨areaIndex (3,5,7),true,(131123/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[268, 2, 306, 35, 313, 49, 6],⟨areaIndex (4,5,7),true,(266573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[269, 3, 307, 36, 55, 9, 275],⟨areaIndex (5,7,8),true,(13537/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[3, 0, 21, 31, 304, 288, 286],⟨areaIndex (3,4,7),true,(66073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[220, 3, 292, 13, 328, 56, 326],⟨areaIndex (0,1,7),true,(31223/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[221, 4, 293, 14, 8, 55],⟨areaIndex (1,5,7),true,(127147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[222, 5, 294, 15, 222],⟨areaIndex (2,3,7),false,(275877/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[265, 5, 295, 15, 58, 37],⟨areaIndex (0,2,7),true,(115241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[266, 6, 296, 16, 276, 320],⟨areaIndex (0,4,7),false,(102167/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[267, 7, 297, 17, 267],⟨areaIndex (2,4,7),false,(63341/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(63341/125000)⟩, ⟨areaIndex (0,4,7),false,(102167/250000)⟩, ⟨areaIndex (0,2,7),true,(115241/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(275877/500000)⟩, ⟨areaIndex (1,5,7),true,(127147/1000000)⟩, ⟨areaIndex (0,1,7),true,(31223/200000)⟩,
   ⟨areaIndex (3,4,7),true,(66073/500000)⟩, ⟨areaIndex (5,7,8),true,(13537/100000)⟩, ⟨areaIndex (4,5,7),true,(266573/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(131123/500000)⟩, ⟨areaIndex (1,5,8),false,(643191/1000000)⟩, ⟨areaIndex (2,7,9),true,(100607/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[268, 8, 298, 18, 226, 295],⟨areaIndex (3,5,7),false,(227447/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[269, 9, 299, 19, 268, 265],⟨areaIndex (4,7,9),false,(523767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[270, 32, 19, 301, 280, 324],⟨areaIndex (0,4,8),false,(410131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[271, 33, 20, 302, 25, 16],⟨areaIndex (1,2,8),true,(160453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[272, 34, 21, 303, 309, 63],⟨areaIndex (2,3,8),true,(26641/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[5, 31, 32, 304, 307, 297, 52],⟨areaIndex (3,8,9),true,(134633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[26, 289, 0, 40, 39, 325, 321],⟨areaIndex (0,7,8),true,(13663/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[5, 289, 36, 33, 329, 326, 52],⟨areaIndex (0,5,8),true,(98723/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[1, 298],⟨areaIndex (0,1,3),true,(354577/500000)⟩⟩, .regular ⟨.polynomial 40,[2, 35],⟨areaIndex (0,2,4),true,(725473/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[300, 17],⟨areaIndex (1,3,5),true,(36761/50000)⟩⟩, .regular ⟨.polynomial 42,[301, 18],⟨areaIndex (2,3,5),true,(36761/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(36761/50000)⟩, ⟨areaIndex (1,3,5),true,(36761/50000)⟩, ⟨areaIndex (0,2,4),true,(725473/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(354577/500000)⟩, ⟨areaIndex (0,5,8),true,(98723/1000000)⟩, ⟨areaIndex (0,7,8),true,(13663/125000)⟩,
   ⟨areaIndex (3,8,9),true,(134633/1000000)⟩, ⟨areaIndex (2,3,8),true,(26641/200000)⟩, ⟨areaIndex (1,2,8),true,(160453/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(410131/1000000)⟩, ⟨areaIndex (4,7,9),false,(523767/1000000)⟩, ⟨areaIndex (3,5,7),false,(227447/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 43,[38, 19],⟨areaIndex (2,4,5),true,(751539/1000000)⟩⟩, .regular ⟨.polynomial 74,[18, 6, 41],⟨areaIndex (0,1,8),true,(383713/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[16, 7, 41],⟨areaIndex (0,2,8),true,(35151/100000)⟩⟩, .regular ⟨.polynomial 45,[52, 50, 9],⟨areaIndex (0,3,9),true,(109773/250000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 323, 315],⟨areaIndex (1,2,4),true,(346453/1000000)⟩⟩, .regular ⟨.polynomial 71,[21, 49, 53],⟨areaIndex (1,5,9),true,(12103/25000)⟩⟩,
   .regular ⟨.polynomial 48,[13, 45, 308],⟨areaIndex (2,3,7),true,(35317/100000)⟩⟩, .regular ⟨.polynomial 49,[317, 46, 26],⟨areaIndex (2,5,8),true,(71067/200000)⟩⟩,
   .regular ⟨.polynomial 50,[318, 31, 56],⟨areaIndex (2,5,9),true,(434199/1000000)⟩⟩, .regular ⟨.polynomial 51,[55, 15, 304],⟨areaIndex (3,5,9),true,(445153/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[312, 16, 304],⟨areaIndex (3,7,9),true,(320633/1000000)⟩⟩, .regular ⟨.polynomial 53,[14, 345, 355, 348, 303],⟨areaIndex (0,3,5),true,(46891/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(46891/500000)⟩, ⟨areaIndex (3,7,9),true,(320633/1000000)⟩, ⟨areaIndex (3,5,9),true,(445153/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(434199/1000000)⟩, ⟨areaIndex (2,5,8),true,(71067/200000)⟩, ⟨areaIndex (2,3,7),true,(35317/100000)⟩,
   ⟨areaIndex (1,5,9),true,(12103/25000)⟩, ⟨areaIndex (1,2,4),true,(346453/1000000)⟩, ⟨areaIndex (0,3,9),true,(109773/250000)⟩,
   ⟨areaIndex (0,2,8),true,(35151/100000)⟩, ⟨areaIndex (0,1,8),true,(383713/1000000)⟩, ⟨areaIndex (2,4,5),true,(751539/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 54,[346, 339, 47, 343, 25],⟨areaIndex (0,5,9),true,(25091/200000)⟩⟩, .regular ⟨.polynomial 72,[8, 323, 38, 43, 293],⟨areaIndex (1,2,7),true,(13191/125000)⟩⟩,
   .regular ⟨.polynomial 55,[331, 6, 14, 325, 294],⟨areaIndex (2,3,8),true,(16721/125000)⟩⟩, .regular ⟨.polynomial 56,[332, 6, 329, 14, 253],⟨areaIndex (2,4,9),true,(17633/125000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 320, 339, 330, 40],⟨areaIndex (1,3,9),true,(16909/100000)⟩⟩, .regular ⟨.polynomial 58,[361, 16, 351, 42, 302],⟨areaIndex (0,2,5),true,(99979/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[63, 328, 349, 11, 29],⟨areaIndex (0,2,7),true,(11649/100000)⟩⟩, .regular ⟨.polynomial 76,[17, 330, 16, 338, 28],⟨areaIndex (1,2,8),true,(41679/250000)⟩⟩,
   .regular ⟨.polynomial 60,[45, 65, 330, 23, 6, 8, 311],⟨areaIndex (1,5,7),true,(64061/500000)⟩⟩, .regular ⟨.polynomial 63,[66, 332, 323, 23, 26, 338, 33],⟨areaIndex (0,3,8),true,(100871/500000)⟩⟩,
   .regular ⟨.polynomial 73,[353, 6, 349, 21, 9, 52, 312],⟨areaIndex (5,7,9),true,(143509/1000000)⟩⟩, .regular ⟨.polynomial 11,[27, 7, 318, 25, 10, 334, 303],⟨areaIndex (0,8,9),true,(4297/40000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(4297/40000)⟩, ⟨areaIndex (5,7,9),true,(143509/1000000)⟩, ⟨areaIndex (0,3,8),true,(100871/500000)⟩,
   ⟨areaIndex (1,5,7),true,(64061/500000)⟩, ⟨areaIndex (1,2,8),true,(41679/250000)⟩, ⟨areaIndex (0,2,7),true,(11649/100000)⟩,
   ⟨areaIndex (0,2,5),true,(99979/1000000)⟩, ⟨areaIndex (1,3,9),true,(16909/100000)⟩, ⟨areaIndex (2,4,9),true,(17633/125000)⟩,
   ⟨areaIndex (2,3,8),true,(16721/125000)⟩, ⟨areaIndex (1,2,7),true,(13191/125000)⟩, ⟨areaIndex (0,5,9),true,(25091/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 12,[45, 335, 43, 341, 326, 23, 36],⟨areaIndex (3,5,8),true,(221777/1000000)⟩⟩, .regular ⟨.polynomial 14,[14, 7, 352, 25, 21, 335, 303],⟨areaIndex (0,3,7),true,(43779/200000)⟩⟩,
   .regular ⟨.polynomial 64,[59, 17, 15, 51, 9, 336, 264],⟨areaIndex (1,7,9),true,(226563/1000000)⟩⟩, .regular ⟨.polynomial 17,[29, 329, 338, 1, 24, 45, 42],⟨areaIndex (0,4,8),true,(243363/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[27, 330, 20, 46, 339, 49, 43],⟨areaIndex (4,5,8),true,(12799/50000)⟩⟩, .regular ⟨.polynomial 66,[19, 340, 20, 334, 343, 0, 267],⟨areaIndex (4,8,9),true,(29103/250000)⟩⟩,
   .regular ⟨.polynomial 20,[63, 325, 332, 24, 350, 7, 62],⟨areaIndex (1,7,8),true,(122913/1000000)⟩⟩, .regular ⟨.polynomial 67,[24, 326, 333, 22, 16, 8, 63],⟨areaIndex (2,7,8),true,(131073/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[349, 51, 339, 0, 31, 334, 270],⟨areaIndex (4,7,8),true,(110453/1000000)⟩⟩, .regular ⟨.polynomial 69,[50, 38, 2],⟨areaIndex (0,1,8),true,(97083/250000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 361, 57],⟨areaIndex (0,2,9),true,(25669/62500)⟩⟩, .regular ⟨.polynomial 77,[7, 11, 5],⟨areaIndex (0,4,9),true,(292/625)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(292/625)⟩, ⟨areaIndex (0,2,9),true,(25669/62500)⟩, ⟨areaIndex (0,1,8),true,(97083/250000)⟩,
   ⟨areaIndex (4,7,8),true,(110453/1000000)⟩, ⟨areaIndex (2,7,8),true,(131073/1000000)⟩, ⟨areaIndex (1,7,8),true,(122913/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(29103/250000)⟩, ⟨areaIndex (4,5,8),true,(12799/50000)⟩, ⟨areaIndex (0,4,8),true,(243363/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(226563/1000000)⟩, ⟨areaIndex (0,3,7),true,(43779/200000)⟩, ⟨areaIndex (3,5,8),true,(221777/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 27,[16, 355, 347],⟨areaIndex (1,2,4),true,(88179/250000)⟩⟩, .regular ⟨.polynomial 28,[357, 6, 339],⟨areaIndex (1,3,7),true,(308913/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[276, 319, 29],⟨areaIndex (3,5,9),false,(173233/250000)⟩⟩, .regular ⟨.polynomial 29,[24, 7, 341],⟨areaIndex (2,3,7),true,(357841/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[351, 8, 7],⟨areaIndex (2,4,7),true,(167263/500000)⟩⟩, .regular ⟨.polynomial 31,[351, 9, 60],⟨areaIndex (2,5,8),true,(359443/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 48, 337],⟨areaIndex (3,5,9),true,(44941/100000)⟩⟩, .regular ⟨.polynomial 70,[14, 13, 338],⟨areaIndex (4,5,9),true,(29087/62500)⟩⟩,
   .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [7, 331] ⟨areaIndex (1,2,3),true,(91577/500000)⟩, .regular ⟨.polynomial 36,[0],⟨areaIndex (1,2,5),true,(91577/500000)⟩⟩,
   .regular ⟨.polynomial 79,[45],⟨areaIndex (2,3,4),false,(248461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[340, 9, 21, 64, 12, 371, 361],⟨areaIndex (2,7,9),true,(12881/62500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(12881/62500)⟩, ⟨areaIndex (2,3,4),false,(248461/1000000)⟩, ⟨areaIndex (1,2,5),true,(91577/500000)⟩,
   ⟨areaIndex (1,2,3),true,(91577/500000)⟩, ⟨areaIndex (4,5,9),true,(29087/62500)⟩, ⟨areaIndex (3,5,9),true,(44941/100000)⟩,
   ⟨areaIndex (2,5,8),true,(359443/1000000)⟩, ⟨areaIndex (2,4,7),true,(167263/500000)⟩, ⟨areaIndex (2,3,7),true,(357841/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(173233/250000)⟩, ⟨areaIndex (1,3,7),true,(308913/1000000)⟩, ⟨areaIndex (1,2,4),true,(88179/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[341, 368, 26, 14, 392, 334],⟨areaIndex (1,5,8),false,(1998/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[338, 1, 376, 30, 37, 49, 6],⟨areaIndex (3,5,7),true,(53033/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[339, 2, 377, 31, 384, 49, 6],⟨areaIndex (4,5,7),true,(270391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[340, 3, 378, 32, 55, 9, 346],⟨areaIndex (5,7,8),true,(137013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[3, 0, 21, 31, 375, 359, 357],⟨areaIndex (3,4,7),true,(132859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[291, 3, 363, 13, 399, 56, 397],⟨areaIndex (0,1,7),true,(156177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[292, 4, 364, 14, 8, 55],⟨areaIndex (1,5,7),true,(32233/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[293, 5, 365, 15, 293],⟨areaIndex (2,3,7),false,(109767/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[336, 5, 366, 15, 346, 390],⟨areaIndex (0,4,7),false,(402863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[337, 6, 367, 16, 20, 11],⟨areaIndex (1,2,7),true,(10859/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[338, 7, 368, 17, 338],⟨areaIndex (2,4,7),false,(50291/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[339, 8, 369, 18, 297, 366],⟨areaIndex (3,5,7),false,(89881/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(89881/200000)⟩, ⟨areaIndex (2,4,7),false,(50291/100000)⟩, ⟨areaIndex (1,2,7),true,(10859/100000)⟩,
   ⟨areaIndex (0,4,7),false,(402863/1000000)⟩, ⟨areaIndex (2,3,7),false,(109767/200000)⟩, ⟨areaIndex (1,5,7),true,(32233/250000)⟩,
   ⟨areaIndex (0,1,7),true,(156177/1000000)⟩, ⟨areaIndex (3,4,7),true,(132859/1000000)⟩, ⟨areaIndex (5,7,8),true,(137013/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(270391/1000000)⟩, ⟨areaIndex (3,5,7),true,(53033/200000)⟩, ⟨areaIndex (1,5,8),false,(1998/3125)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[340, 9, 370, 19, 339, 336],⟨areaIndex (4,7,9),false,(521949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[341, 32, 19, 372, 351, 395],⟨areaIndex (0,4,8),false,(3231/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[342, 33, 20, 373, 379, 62],⟨areaIndex (2,3,8),true,(67201/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[4, 30, 31, 374, 377, 367, 52],⟨areaIndex (3,8,9),true,(67547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[25, 359, 0, 39, 38, 395, 391],⟨areaIndex (0,7,8),true,(13737/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[4, 359, 35, 32, 399, 396, 52],⟨areaIndex (0,5,8),true,(24967/250000)⟩⟩,
   .regular ⟨.polynomial 38,[1, 368],⟨areaIndex (0,1,3),true,(354873/500000)⟩⟩, .regular ⟨.polynomial 40,[2, 34],⟨areaIndex (0,2,4),true,(727199/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[370, 16],⟨areaIndex (1,3,5),true,(736863/1000000)⟩⟩, .regular ⟨.polynomial 42,[371, 17],⟨areaIndex (2,3,5),true,(736863/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[37, 18],⟨areaIndex (2,4,5),true,(188579/250000)⟩⟩, .regular ⟨.polynomial 74,[17, 6, 40],⟨areaIndex (0,1,8),true,(194493/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(194493/500000)⟩, ⟨areaIndex (2,4,5),true,(188579/250000)⟩, ⟨areaIndex (2,3,5),true,(736863/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(736863/1000000)⟩, ⟨areaIndex (0,2,4),true,(727199/1000000)⟩, ⟨areaIndex (0,1,3),true,(354873/500000)⟩,
   ⟨areaIndex (0,5,8),true,(24967/250000)⟩, ⟨areaIndex (0,7,8),true,(13737/125000)⟩, ⟨areaIndex (3,8,9),true,(67547/500000)⟩,
   ⟨areaIndex (2,3,8),true,(67201/500000)⟩, ⟨areaIndex (0,4,8),false,(3231/8000)⟩, ⟨areaIndex (4,7,9),false,(521949/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 75,[53, 7, 40],⟨areaIndex (0,2,8),true,(357459/1000000)⟩⟩, .regular ⟨.polynomial 45,[51, 49, 9],⟨areaIndex (0,3,9),true,(444261/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[19, 47, 51],⟨areaIndex (1,5,9),true,(124751/250000)⟩⟩, .regular ⟨.polynomial 48,[12, 43, 377],⟨areaIndex (2,3,7),true,(14339/40000)⟩⟩,
   .regular ⟨.polynomial 49,[386, 44, 24],⟨areaIndex (2,5,8),true,(180543/500000)⟩⟩, .regular ⟨.polynomial 50,[387, 29, 54],⟨areaIndex (2,5,9),true,(88521/200000)⟩⟩,
   .regular ⟨.polynomial 51,[53, 14, 373],⟨areaIndex (3,5,9),true,(449871/1000000)⟩⟩, .regular ⟨.polynomial 52,[381, 15, 373],⟨areaIndex (3,7,9),true,(160547/500000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 414, 424, 417, 372],⟨areaIndex (0,3,5),true,(93851/1000000)⟩⟩, .regular ⟨.polynomial 54,[415, 408, 45, 412, 24],⟨areaIndex (0,5,9),true,(3233/25000)⟩⟩,
   .regular ⟨.polynomial 55,[399, 5, 12, 393, 362],⟨areaIndex (2,3,8),true,(134831/1000000)⟩⟩, .regular ⟨.polynomial 56,[400, 5, 397, 12, 321],⟨areaIndex (2,4,9),true,(142587/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(142587/1000000)⟩, ⟨areaIndex (2,3,8),true,(134831/1000000)⟩, ⟨areaIndex (0,5,9),true,(3233/25000)⟩,
   ⟨areaIndex (0,3,5),true,(93851/1000000)⟩, ⟨areaIndex (3,7,9),true,(160547/500000)⟩, ⟨areaIndex (3,5,9),true,(449871/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(88521/200000)⟩, ⟨areaIndex (2,5,8),true,(180543/500000)⟩, ⟨areaIndex (2,3,7),true,(14339/40000)⟩,
   ⟨areaIndex (1,5,9),true,(124751/250000)⟩, ⟨areaIndex (0,3,9),true,(444261/1000000)⟩, ⟨areaIndex (0,2,8),true,(357459/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 6,[39, 388, 407, 398, 37],⟨areaIndex (1,3,9),true,(86493/500000)⟩⟩, .regular ⟨.polynomial 58,[429, 14, 419, 39, 370],⟨areaIndex (0,2,5),true,(629/6250)⟩⟩,
   .regular ⟨.polynomial 80,[60, 396, 417, 10, 26],⟨areaIndex (0,2,7),true,(119481/1000000)⟩⟩, .regular ⟨.polynomial 76,[15, 398, 14, 406, 25],⟨areaIndex (1,2,8),true,(171883/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[42, 62, 398, 21, 30, 7, 379],⟨areaIndex (1,5,7),true,(129793/1000000)⟩⟩, .regular ⟨.polynomial 63,[63, 400, 391, 21, 24, 406, 30],⟨areaIndex (0,3,8),true,(204171/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[421, 6, 417, 19, 8, 49, 380],⟨areaIndex (5,7,9),true,(73111/500000)⟩⟩, .regular ⟨.polynomial 11,[25, 7, 386, 23, 9, 402, 371],⟨areaIndex (0,8,9),true,(108387/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[42, 403, 40, 409, 394, 21, 33],⟨areaIndex (3,5,8),true,(224951/1000000)⟩⟩, .regular ⟨.polynomial 14,[13, 7, 420, 23, 19, 403, 371],⟨areaIndex (0,3,7),true,(220277/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[56, 16, 14, 48, 9, 404, 332],⟨areaIndex (1,7,9),true,(116661/500000)⟩⟩, .regular ⟨.polynomial 17,[27, 397, 406, 1, 22, 42, 39],⟨areaIndex (0,4,8),true,(247081/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(247081/1000000)⟩, ⟨areaIndex (1,7,9),true,(116661/500000)⟩, ⟨areaIndex (0,3,7),true,(220277/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(224951/1000000)⟩, ⟨areaIndex (0,8,9),true,(108387/1000000)⟩, ⟨areaIndex (5,7,9),true,(73111/500000)⟩,
   ⟨areaIndex (0,3,8),true,(204171/1000000)⟩, ⟨areaIndex (1,5,7),true,(129793/1000000)⟩, ⟨areaIndex (1,2,8),true,(171883/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(119481/1000000)⟩, ⟨areaIndex (0,2,5),true,(629/6250)⟩, ⟨areaIndex (1,3,9),true,(86493/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 65,[25, 398, 19, 43, 407, 46, 40],⟨areaIndex (4,5,8),true,(813/3125)⟩⟩, .regular ⟨.polynomial 66,[18, 408, 19, 402, 411, 0, 335],⟨areaIndex (4,8,9),true,(59093/500000)⟩⟩,
   .regular ⟨.polynomial 20,[60, 393, 400, 23, 418, 7, 59],⟨areaIndex (1,7,8),true,(128057/1000000)⟩⟩, .regular ⟨.polynomial 67,[23, 394, 401, 21, 16, 8, 60],⟨areaIndex (2,7,8),true,(67983/500000)⟩⟩,
   .regular ⟨.polynomial 68,[417, 48, 407, 0, 29, 402, 338],⟨areaIndex (4,7,8),true,(55741/500000)⟩⟩, .regular ⟨.polynomial 69,[47, 36, 2],⟨areaIndex (0,1,8),true,(39413/100000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 429, 54],⟨areaIndex (0,2,9),true,(418577/1000000)⟩⟩, .regular ⟨.polynomial 77,[7, 11, 5],⟨areaIndex (0,4,9),true,(236827/500000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 423, 415],⟨areaIndex (1,2,4),true,(357883/1000000)⟩⟩, .regular ⟨.polynomial 28,[425, 6, 407],⟨areaIndex (1,3,7),true,(314057/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[344, 387, 28],⟨areaIndex (3,5,9),false,(342263/500000)⟩⟩, .regular ⟨.polynomial 29,[24, 7, 409],⟨areaIndex (2,3,7),true,(363797/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(363797/1000000)⟩, ⟨areaIndex (3,5,9),false,(342263/500000)⟩, ⟨areaIndex (1,3,7),true,(314057/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(357883/1000000)⟩, ⟨areaIndex (0,4,9),true,(236827/500000)⟩, ⟨areaIndex (0,2,9),true,(418577/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(39413/100000)⟩, ⟨areaIndex (4,7,8),true,(55741/500000)⟩, ⟨areaIndex (2,7,8),true,(67983/500000)⟩,
   ⟨areaIndex (1,7,8),true,(128057/1000000)⟩, ⟨areaIndex (4,8,9),true,(59093/500000)⟩, ⟨areaIndex (4,5,8),true,(813/3125)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 30,[419, 8, 7],⟨areaIndex (2,4,7),true,(10639/31250)⟩⟩, .regular ⟨.polynomial 31,[419, 9, 57],⟨areaIndex (2,5,8),true,(365979/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 46, 405],⟨areaIndex (3,5,9),true,(90609/200000)⟩⟩, .regular ⟨.polynomial 70,[14, 13, 406],⟨areaIndex (4,5,9),true,(235673/500000)⟩⟩,
   .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [7, 399] ⟨areaIndex (1,2,3),true,(185837/1000000)⟩, .regular ⟨.polynomial 36,[0],⟨areaIndex (1,2,5),true,(185837/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[43],⟨areaIndex (2,3,4),false,(61421/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[408, 9, 21, 61, 12, 439, 429],⟨areaIndex (2,7,9),true,(52707/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[409, 436, 26, 14, 460, 402],⟨areaIndex (1,5,8),false,(9947/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[406, 1, 444, 30, 36, 47, 6],⟨areaIndex (3,5,7),true,(33501/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[407, 2, 445, 31, 452, 47, 6],⟨areaIndex (4,5,7),true,(273923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[408, 3, 446, 32, 53, 9, 414],⟨areaIndex (5,7,8),true,(138499/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(138499/1000000)⟩, ⟨areaIndex (4,5,7),true,(273923/1000000)⟩, ⟨areaIndex (3,5,7),true,(33501/125000)⟩,
   ⟨areaIndex (1,5,8),false,(9947/15625)⟩, ⟨areaIndex (2,7,9),true,(52707/250000)⟩, ⟨areaIndex (2,3,4),false,(61421/250000)⟩,
   ⟨areaIndex (1,2,5),true,(185837/1000000)⟩, ⟨areaIndex (1,2,3),true,(185837/1000000)⟩, ⟨areaIndex (4,5,9),true,(235673/500000)⟩,
   ⟨areaIndex (3,5,9),true,(90609/200000)⟩, ⟨areaIndex (2,5,8),true,(365979/1000000)⟩, ⟨areaIndex (2,4,7),true,(10639/31250)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[3, 0, 21, 31, 443, 427, 425],⟨areaIndex (3,4,7),true,(26693/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[359, 3, 431, 13, 467, 54, 465],⟨areaIndex (0,1,7),true,(78119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[360, 4, 432, 14, 8, 53],⟨areaIndex (1,5,7),true,(130467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[361, 5, 433, 15, 361],⟨areaIndex (2,3,7),false,(68249/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[404, 5, 434, 15, 414, 458],⟨areaIndex (0,4,7),false,(79261/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[405, 6, 435, 16, 20, 11],⟨areaIndex (1,2,7),true,(111451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[406, 7, 436, 17, 406],⟨areaIndex (2,4,7),false,(249689/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[407, 8, 437, 18, 365, 434],⟨areaIndex (3,5,7),false,(88641/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[408, 9, 438, 19, 407, 404],⟨areaIndex (4,7,9),false,(520267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[409, 32, 19, 440, 419, 463],⟨areaIndex (0,4,8),false,(397339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[410, 33, 20, 441, 447, 60],⟨areaIndex (2,3,8),true,(135587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[4, 30, 31, 442, 445, 435, 51],⟨areaIndex (3,8,9),true,(67739/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(67739/500000)⟩, ⟨areaIndex (2,3,8),true,(135587/1000000)⟩, ⟨areaIndex (0,4,8),false,(397339/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(520267/1000000)⟩, ⟨areaIndex (3,5,7),false,(88641/200000)⟩, ⟨areaIndex (2,4,7),false,(249689/500000)⟩,
   ⟨areaIndex (1,2,7),true,(111451/1000000)⟩, ⟨areaIndex (0,4,7),false,(79261/200000)⟩, ⟨areaIndex (2,3,7),false,(68249/125000)⟩,
   ⟨areaIndex (1,5,7),true,(130467/1000000)⟩, ⟨areaIndex (0,1,7),true,(78119/500000)⟩, ⟨areaIndex (3,4,7),true,(26693/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[25, 427, 0, 39, 38, 463, 459],⟨areaIndex (0,7,8),true,(110291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[4, 427, 35, 32, 467, 464, 51],⟨areaIndex (0,5,8),true,(50391/500000)⟩⟩,
   .regular ⟨.polynomial 38,[1, 436],⟨areaIndex (0,1,3),true,(710141/1000000)⟩⟩, .regular ⟨.polynomial 40,[2, 34],⟨areaIndex (0,2,4),true,(728623/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[438, 16],⟨areaIndex (1,3,5),true,(738349/1000000)⟩⟩, .regular ⟨.polynomial 42,[439, 17],⟨areaIndex (2,3,5),true,(738349/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[37, 18],⟨areaIndex (2,4,5),true,(756831/1000000)⟩⟩, .regular ⟨.polynomial 74,[17, 6, 40],⟨areaIndex (0,1,8),true,(197293/500000)⟩⟩,
   .regular ⟨.polynomial 75,[53, 7, 40],⟨areaIndex (0,2,8),true,(182869/500000)⟩⟩, .regular ⟨.polynomial 45,[51, 49, 9],⟨areaIndex (0,3,9),true,(112009/250000)⟩⟩,
   .regular ⟨.polynomial 71,[19, 47, 51],⟨areaIndex (1,5,9),true,(510011/1000000)⟩⟩, .regular ⟨.polynomial 48,[12, 43, 445],⟨areaIndex (2,3,7),true,(364553/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(364553/1000000)⟩, ⟨areaIndex (1,5,9),true,(510011/1000000)⟩, ⟨areaIndex (0,3,9),true,(112009/250000)⟩,
   ⟨areaIndex (0,2,8),true,(182869/500000)⟩, ⟨areaIndex (0,1,8),true,(197293/500000)⟩, ⟨areaIndex (2,4,5),true,(756831/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(738349/1000000)⟩, ⟨areaIndex (1,3,5),true,(738349/1000000)⟩, ⟨areaIndex (0,2,4),true,(728623/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(710141/1000000)⟩, ⟨areaIndex (0,5,8),true,(50391/500000)⟩, ⟨areaIndex (0,7,8),true,(110291/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 49,[454, 44, 24],⟨areaIndex (2,5,8),true,(73493/200000)⟩⟩, .regular ⟨.polynomial 50,[455, 29, 54],⟨areaIndex (2,5,9),true,(9001/20000)⟩⟩,
   .regular ⟨.polynomial 51,[53, 14, 441],⟨areaIndex (3,5,9),true,(453429/1000000)⟩⟩, .regular ⟨.polynomial 52,[449, 15, 441],⟨areaIndex (3,7,9),true,(160739/500000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 482, 492, 485, 440],⟨areaIndex (0,3,5),true,(11737/125000)⟩⟩, .regular ⟨.polynomial 54,[483, 476, 45, 480, 24],⟨areaIndex (0,5,9),true,(5319/40000)⟩⟩,
   .regular ⟨.polynomial 55,[467, 5, 12, 461, 430],⟨areaIndex (2,3,8),true,(16997/125000)⟩⟩, .regular ⟨.polynomial 56,[468, 5, 465, 12, 389],⟨areaIndex (2,4,9),true,(143943/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 456, 475, 466, 37],⟨areaIndex (1,3,9),true,(175957/1000000)⟩⟩, .regular ⟨.polynomial 58,[497, 14, 487, 39, 438],⟨areaIndex (0,2,5),true,(50599/500000)⟩⟩,
   .regular ⟨.polynomial 80,[60, 464, 485, 10, 26],⟨areaIndex (0,2,7),true,(122717/1000000)⟩⟩, .regular ⟨.polynomial 76,[15, 466, 14, 474, 25],⟨areaIndex (1,2,8),true,(177959/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(177959/1000000)⟩, ⟨areaIndex (0,2,7),true,(122717/1000000)⟩, ⟨areaIndex (0,2,5),true,(50599/500000)⟩,
   ⟨areaIndex (1,3,9),true,(175957/1000000)⟩, ⟨areaIndex (2,4,9),true,(143943/1000000)⟩, ⟨areaIndex (2,3,8),true,(16997/125000)⟩,
   ⟨areaIndex (0,5,9),true,(5319/40000)⟩, ⟨areaIndex (0,3,5),true,(11737/125000)⟩, ⟨areaIndex (3,7,9),true,(160739/500000)⟩,
   ⟨areaIndex (3,5,9),true,(453429/1000000)⟩, ⟨areaIndex (2,5,9),true,(9001/20000)⟩, ⟨areaIndex (2,5,8),true,(73493/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 60,[42, 62, 466, 21, 30, 7, 447],⟨areaIndex (1,5,7),true,(131081/1000000)⟩⟩, .regular ⟨.polynomial 9,[19, 484, 467, 15, 13, 7, 446],⟨areaIndex (3,5,7),true,(16829/62500)⟩⟩,
   .regular ⟨.polynomial 63,[64, 469, 460, 22, 25, 475, 31],⟨areaIndex (0,3,8),true,(206243/1000000)⟩⟩, .regular ⟨.polynomial 73,[490, 7, 486, 20, 9, 50, 449],⟨areaIndex (5,7,9),true,(74479/500000)⟩⟩,
   .regular ⟨.polynomial 11,[26, 8, 455, 24, 10, 471, 440],⟨areaIndex (0,8,9),true,(2731/25000)⟩⟩, .regular ⟨.polynomial 12,[3, 472, 41, 478, 463, 22, 34],⟨areaIndex (3,5,8),true,(228171/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 8, 489, 24, 20, 472, 440],⟨areaIndex (0,3,7),true,(221373/1000000)⟩⟩, .regular ⟨.polynomial 64,[57, 17, 15, 49, 10, 473, 401],⟨areaIndex (1,7,9),true,(3746/15625)⟩⟩,
   .regular ⟨.polynomial 17,[28, 466, 475, 1, 23, 43, 40],⟨areaIndex (0,4,8),true,(251217/1000000)⟩⟩, .regular ⟨.polynomial 65,[26, 467, 20, 44, 476, 7, 41],⟨areaIndex (4,5,8),true,(264601/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[19, 477, 20, 471, 480, 0, 404],⟨areaIndex (4,8,9),true,(11977/100000)⟩⟩, .regular ⟨.polynomial 20,[61, 462, 469, 24, 487, 7, 60],⟨areaIndex (1,7,8),true,(26439/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(26439/200000)⟩, ⟨areaIndex (4,8,9),true,(11977/100000)⟩, ⟨areaIndex (4,5,8),true,(264601/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(251217/1000000)⟩, ⟨areaIndex (1,7,9),true,(3746/15625)⟩, ⟨areaIndex (0,3,7),true,(221373/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(228171/1000000)⟩, ⟨areaIndex (0,8,9),true,(2731/25000)⟩, ⟨areaIndex (5,7,9),true,(74479/500000)⟩,
   ⟨areaIndex (0,3,8),true,(206243/1000000)⟩, ⟨areaIndex (3,5,7),true,(16829/62500)⟩, ⟨areaIndex (1,5,7),true,(131081/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 67,[24, 463, 470, 22, 17, 8, 61],⟨areaIndex (2,7,8),true,(140261/1000000)⟩⟩, .regular ⟨.polynomial 68,[486, 49, 476, 0, 30, 471, 407],⟨areaIndex (4,7,8),true,(112399/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[48, 37, 2],⟨areaIndex (0,1,8),true,(99681/250000)⟩⟩, .regular ⟨.polynomial 81,[461, 6, 482],⟨areaIndex (0,2,8),false,(130521/250000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 499, 56],⟨areaIndex (0,2,9),true,(85309/200000)⟩⟩, .regular ⟨.polynomial 77,[8, 12, 6],⟨areaIndex (0,4,9),true,(480227/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 493, 485],⟨areaIndex (1,2,4),true,(363959/1000000)⟩⟩, .regular ⟨.polynomial 28,[495, 7, 477],⟨areaIndex (1,3,7),true,(63639/200000)⟩⟩,
   .regular ⟨.polynomial 78,[414, 457, 30],⟨areaIndex (3,5,9),false,(677081/1000000)⟩⟩, .regular ⟨.polynomial 29,[26, 8, 479],⟨areaIndex (2,3,7),true,(369237/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[458, 489, 12],⟨areaIndex (2,5,8),false,(5087/10000)⟩⟩, .regular ⟨.polynomial 30,[490, 10, 9],⟨areaIndex (2,4,7),true,(17283/50000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(17283/50000)⟩, ⟨areaIndex (2,5,8),false,(5087/10000)⟩, ⟨areaIndex (2,3,7),true,(369237/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(677081/1000000)⟩, ⟨areaIndex (1,3,7),true,(63639/200000)⟩, ⟨areaIndex (1,2,4),true,(363959/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(480227/1000000)⟩, ⟨areaIndex (0,2,9),true,(85309/200000)⟩, ⟨areaIndex (0,2,8),false,(130521/250000)⟩,
   ⟨areaIndex (0,1,8),true,(99681/250000)⟩, ⟨areaIndex (4,7,8),true,(112399/1000000)⟩, ⟨areaIndex (2,7,8),true,(140261/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 31,[490, 11, 60],⟨areaIndex (2,5,8),true,(4647/12500)⟩⟩, .regular ⟨.polynomial 32,[19, 49, 476],⟨areaIndex (3,5,9),true,(456649/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[16, 15, 477],⟨areaIndex (4,5,9),true,(477371/1000000)⟩⟩, .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [8, 470] ⟨areaIndex (1,2,3),true,(2953/15625)⟩,
   .regular ⟨.polynomial 36,[0],⟨areaIndex (1,2,5),true,(2953/15625)⟩⟩, .regular ⟨.polynomial 79,[46],⟨areaIndex (2,3,4),false,(243169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[479, 10, 23, 64, 13, 510, 500],⟨areaIndex (2,7,9),true,(215303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[480, 507, 28, 16, 531, 473],⟨areaIndex (1,5,8),false,(31713/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[477, 1, 515, 33, 39, 50, 6],⟨areaIndex (3,5,7),true,(16937/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[478, 2, 516, 34, 523, 50, 6],⟨areaIndex (4,5,7),true,(5553/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[479, 3, 517, 35, 56, 9, 485],⟨areaIndex (5,7,8),true,(34949/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[3, 0, 23, 34, 514, 498, 496],⟨areaIndex (3,4,7),true,(26799/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(26799/200000)⟩, ⟨areaIndex (5,7,8),true,(34949/250000)⟩, ⟨areaIndex (4,5,7),true,(5553/20000)⟩,
   ⟨areaIndex (3,5,7),true,(16937/62500)⟩, ⟨areaIndex (1,5,8),false,(31713/50000)⟩, ⟨areaIndex (2,7,9),true,(215303/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(243169/1000000)⟩, ⟨areaIndex (1,2,5),true,(2953/15625)⟩, ⟨areaIndex (1,2,3),true,(2953/15625)⟩,
   ⟨areaIndex (4,5,9),true,(477371/1000000)⟩, ⟨areaIndex (3,5,9),true,(456649/1000000)⟩, ⟨areaIndex (2,5,8),true,(4647/12500)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[430, 3, 502, 14, 538, 57, 536],⟨areaIndex (0,1,7),true,(156279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[431, 4, 503, 15, 8, 56],⟨areaIndex (1,5,7),true,(132173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[432, 5, 504, 16, 432],⟨areaIndex (2,3,7),false,(16969/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[475, 5, 505, 15, 485, 529],⟨areaIndex (0,4,7),false,(195267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[476, 6, 506, 16, 21, 11],⟨areaIndex (1,2,7),true,(114481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[477, 7, 507, 17, 477],⟨areaIndex (2,4,7),false,(495651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[478, 8, 508, 18, 436, 505],⟨areaIndex (3,5,7),false,(109437/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[479, 9, 509, 19, 478, 475],⟨areaIndex (4,7,9),false,(518493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[480, 34, 19, 511, 490, 534],⟨areaIndex (0,4,8),false,(195779/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[481, 35, 20, 512, 518, 63],⟨areaIndex (2,3,8),true,(68319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[482, 36, 21, 513, 482],⟨areaIndex (4,5,8),false,(401541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[5, 33, 34, 514, 517, 507, 55],⟨areaIndex (3,8,9),true,(135869/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(135869/1000000)⟩, ⟨areaIndex (4,5,8),false,(401541/1000000)⟩, ⟨areaIndex (2,3,8),true,(68319/500000)⟩,
   ⟨areaIndex (0,4,8),false,(195779/500000)⟩, ⟨areaIndex (4,7,9),false,(518493/1000000)⟩, ⟨areaIndex (3,5,7),false,(109437/250000)⟩,
   ⟨areaIndex (2,4,7),false,(495651/1000000)⟩, ⟨areaIndex (1,2,7),true,(114481/1000000)⟩, ⟨areaIndex (0,4,7),false,(195267/500000)⟩,
   ⟨areaIndex (2,3,7),false,(16969/31250)⟩, ⟨areaIndex (1,5,7),true,(132173/1000000)⟩, ⟨areaIndex (0,1,7),true,(156279/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[27, 499, 0, 42, 41, 535, 531],⟨areaIndex (0,7,8),true,(13829/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[5, 499, 38, 35, 539, 536, 55],⟨areaIndex (0,5,8),true,(20333/200000)⟩⟩,
   .regular ⟨.polynomial 38,[1, 508],⟨areaIndex (0,1,3),true,(355241/500000)⟩⟩, .regular ⟨.polynomial 40,[2, 37],⟨areaIndex (0,2,4),true,(729881/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[510, 17],⟨areaIndex (1,3,5),true,(369823/500000)⟩⟩, .regular ⟨.polynomial 42,[511, 18],⟨areaIndex (2,3,5),true,(369823/500000)⟩⟩,
   .regular ⟨.polynomial 43,[40, 19],⟨areaIndex (2,4,5),true,(151809/200000)⟩⟩, .regular ⟨.polynomial 74,[18, 6, 43],⟨areaIndex (0,1,8),true,(199553/500000)⟩⟩,
   .regular ⟨.polynomial 75,[57, 7, 43],⟨areaIndex (0,2,8),true,(37361/100000)⟩⟩, .regular ⟨.polynomial 45,[54, 52, 9],⟨areaIndex (0,3,9),true,(56419/125000)⟩⟩,
   .regular ⟨.polynomial 71,[20, 50, 54],⟨areaIndex (1,5,9),true,(4167/8000)⟩⟩, .regular ⟨.polynomial 48,[13, 46, 517],⟨areaIndex (2,3,7),true,(369899/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(369899/1000000)⟩, ⟨areaIndex (1,5,9),true,(4167/8000)⟩, ⟨areaIndex (0,3,9),true,(56419/125000)⟩,
   ⟨areaIndex (0,2,8),true,(37361/100000)⟩, ⟨areaIndex (0,1,8),true,(199553/500000)⟩, ⟨areaIndex (2,4,5),true,(151809/200000)⟩,
   ⟨areaIndex (2,3,5),true,(369823/500000)⟩, ⟨areaIndex (1,3,5),true,(369823/500000)⟩, ⟨areaIndex (0,2,4),true,(729881/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(355241/500000)⟩, ⟨areaIndex (0,5,8),true,(20333/200000)⟩, ⟨areaIndex (0,7,8),true,(13829/125000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 49,[526, 47, 25],⟨areaIndex (2,5,8),true,(373057/1000000)⟩⟩, .regular ⟨.polynomial 50,[527, 30, 57],⟨areaIndex (2,5,9),true,(457261/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[56, 14, 513],⟨areaIndex (3,5,9),true,(5713/12500)⟩⟩, .regular ⟨.polynomial 52,[521, 15, 513],⟨areaIndex (3,7,9),true,(321869/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 554, 564, 557, 512],⟨areaIndex (0,3,5),true,(5871/62500)⟩⟩, .regular ⟨.polynomial 54,[555, 548, 47, 552, 25],⟨areaIndex (0,5,9),true,(27301/200000)⟩⟩,
   .regular ⟨.polynomial 56,[539, 4, 536, 11, 460],⟨areaIndex (2,4,9),true,(145233/1000000)⟩⟩, .regular ⟨.polynomial 6,[39, 527, 546, 537, 37],⟨areaIndex (1,3,9),true,(178983/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[568, 13, 558, 39, 509],⟨areaIndex (0,2,5),true,(50887/500000)⟩⟩, .regular ⟨.polynomial 80,[62, 535, 556, 9, 26],⟨areaIndex (0,2,7),true,(7851/62500)⟩⟩,
   .regular ⟨.polynomial 76,[14, 537, 13, 545, 25],⟨areaIndex (1,2,8),true,(183529/1000000)⟩⟩, .regular ⟨.polynomial 83,[538, 65, 10, 532, 24],⟨areaIndex (2,3,8),true,(139249/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(139249/1000000)⟩, ⟨areaIndex (1,2,8),true,(183529/1000000)⟩, ⟨areaIndex (0,2,7),true,(7851/62500)⟩,
   ⟨areaIndex (0,2,5),true,(50887/500000)⟩, ⟨areaIndex (1,3,9),true,(178983/1000000)⟩, ⟨areaIndex (2,4,9),true,(145233/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(27301/200000)⟩, ⟨areaIndex (0,3,5),true,(5871/62500)⟩, ⟨areaIndex (3,7,9),true,(321869/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(5713/12500)⟩, ⟨areaIndex (2,5,9),true,(457261/1000000)⟩, ⟨areaIndex (2,5,8),true,(373057/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 84,[43, 23, 538, 16, 31, 22, 56],⟨areaIndex (1,5,7),true,(66717/500000)⟩⟩, .regular ⟨.polynomial 9,[19, 556, 539, 15, 13, 7, 518],⟨areaIndex (3,5,7),true,(273411/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[67, 541, 532, 22, 25, 547, 32],⟨areaIndex (0,3,8),true,(26041/125000)⟩⟩, .regular ⟨.polynomial 73,[562, 8, 558, 20, 9, 51, 521],⟨areaIndex (5,7,9),true,(151543/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[26, 9, 527, 24, 10, 543, 512],⟨areaIndex (0,8,9),true,(27513/250000)⟩⟩, .regular ⟨.polynomial 12,[3, 544, 42, 550, 535, 22, 35],⟨areaIndex (3,5,8),true,(23143/100000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 9, 561, 24, 20, 544, 512],⟨areaIndex (0,3,7),true,(111193/500000)⟩⟩, .regular ⟨.polynomial 85,[65, 10, 30, 24, 70, 545, 56],⟨areaIndex (0,4,7),true,(233491/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[60, 18, 16, 51, 12, 546, 474],⟨areaIndex (1,7,9),true,(245837/1000000)⟩⟩, .regular ⟨.polynomial 17,[29, 539, 548, 2, 24, 45, 42],⟨areaIndex (0,4,8),true,(127643/500000)⟩⟩,
   .regular ⟨.polynomial 65,[27, 540, 21, 46, 549, 8, 43],⟨areaIndex (4,5,8),true,(67221/250000)⟩⟩, .regular ⟨.polynomial 66,[20, 550, 21, 544, 553, 0, 477],⟨areaIndex (4,8,9),true,(60659/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(60659/500000)⟩, ⟨areaIndex (4,5,8),true,(67221/250000)⟩, ⟨areaIndex (0,4,8),true,(127643/500000)⟩,
   ⟨areaIndex (1,7,9),true,(245837/1000000)⟩, ⟨areaIndex (0,4,7),true,(233491/1000000)⟩, ⟨areaIndex (0,3,7),true,(111193/500000)⟩,
   ⟨areaIndex (3,5,8),true,(23143/100000)⟩, ⟨areaIndex (0,8,9),true,(27513/250000)⟩, ⟨areaIndex (5,7,9),true,(151543/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(26041/125000)⟩, ⟨areaIndex (3,5,7),true,(273411/1000000)⟩, ⟨areaIndex (1,5,7),true,(66717/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 20,[64, 535, 542, 25, 560, 8, 63],⟨areaIndex (1,7,8),true,(2126/15625)⟩⟩, .regular ⟨.polynomial 67,[25, 536, 543, 23, 13, 9, 64],⟨areaIndex (2,7,8),true,(7239/50000)⟩⟩,
   .regular ⟨.polynomial 68,[559, 51, 549, 0, 31, 544, 480],⟨areaIndex (4,7,8),true,(113281/1000000)⟩⟩, .regular ⟨.polynomial 69,[50, 38, 2],⟨areaIndex (0,1,8),true,(16119/40000)⟩⟩,
   .regular ⟨.polynomial 81,[534, 6, 555],⟨areaIndex (0,2,8),false,(103603/200000)⟩⟩, .regular ⟨.polynomial 26,[19, 572, 58],⟨areaIndex (0,2,9),true,(433919/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[8, 13, 6],⟨areaIndex (0,4,9),true,(7604/15625)⟩⟩, .regular ⟨.polynomial 27,[20, 566, 558],⟨areaIndex (1,2,4),true,(369529/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[568, 7, 550],⟨areaIndex (1,3,7),true,(20129/62500)⟩⟩, .regular ⟨.polynomial 86,[21, 32, 15],⟨areaIndex (2,3,5),true,(92967/125000)⟩⟩,
   .regular ⟨.polynomial 78,[488, 531, 32],⟨areaIndex (3,5,9),false,(66987/100000)⟩⟩, .regular ⟨.polynomial 29,[23, 9, 553],⟨areaIndex (2,3,7),true,(377029/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(377029/1000000)⟩, ⟨areaIndex (3,5,9),false,(66987/100000)⟩, ⟨areaIndex (2,3,5),true,(92967/125000)⟩,
   ⟨areaIndex (1,3,7),true,(20129/62500)⟩, ⟨areaIndex (1,2,4),true,(369529/1000000)⟩, ⟨areaIndex (0,4,9),true,(7604/15625)⟩,
   ⟨areaIndex (0,2,9),true,(433919/1000000)⟩, ⟨areaIndex (0,2,8),false,(103603/200000)⟩, ⟨areaIndex (0,1,8),true,(16119/40000)⟩,
   ⟨areaIndex (4,7,8),true,(113281/1000000)⟩, ⟨areaIndex (2,7,8),true,(7239/50000)⟩, ⟨areaIndex (1,7,8),true,(2126/15625)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 82,[532, 563, 13],⟨areaIndex (2,5,8),false,(504417/1000000)⟩⟩, .regular ⟨.polynomial 87,[533, 532, 35],⟨areaIndex (4,5,9),false,(145101/200000)⟩⟩,
   .regular ⟨.polynomial 30,[565, 12, 11],⟨areaIndex (2,4,7),true,(351061/1000000)⟩⟩, .regular ⟨.polynomial 31,[565, 13, 64],⟨areaIndex (2,5,8),true,(47197/125000)⟩⟩,
   .regular ⟨.polynomial 32,[22, 52, 551],⟨areaIndex (3,5,9),true,(460299/1000000)⟩⟩, .regular ⟨.polynomial 70,[18, 17, 552],⟨areaIndex (4,5,9),true,(241601/500000)⟩⟩,
   .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [10, 545] ⟨areaIndex (1,2,3),true,(47971/250000)⟩, .regular ⟨.polynomial 36,[0],⟨areaIndex (1,2,5),true,(47971/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[553, 11, 25, 67, 14, 584, 574],⟨areaIndex (2,7,9),true,(109763/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[554, 581, 30, 17, 605, 547],⟨areaIndex (1,5,8),false,(631897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[551, 1, 589, 36, 41, 12, 5],⟨areaIndex (3,5,7),true,(274427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[552, 2, 590, 37, 597, 52, 5],⟨areaIndex (4,5,7),true,(28113/100000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(28113/100000)⟩, ⟨areaIndex (3,5,7),true,(274427/1000000)⟩, ⟨areaIndex (1,5,8),false,(631897/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(109763/500000)⟩, ⟨areaIndex (1,2,5),true,(47971/250000)⟩, ⟨areaIndex (1,2,3),true,(47971/250000)⟩,
   ⟨areaIndex (4,5,9),true,(241601/500000)⟩, ⟨areaIndex (3,5,9),true,(460299/1000000)⟩, ⟨areaIndex (2,5,8),true,(47197/125000)⟩,
   ⟨areaIndex (2,4,7),true,(351061/1000000)⟩, ⟨areaIndex (4,5,9),false,(145101/200000)⟩, ⟨areaIndex (2,5,8),false,(504417/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[553, 3, 591, 38, 58, 8, 559],⟨areaIndex (5,7,8),true,(141097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[3, 0, 24, 36, 588, 572, 570],⟨areaIndex (3,4,7),true,(33633/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[504, 3, 576, 14, 612, 59, 610],⟨areaIndex (0,1,7),true,(78157/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[505, 4, 577, 15, 7, 58],⟨areaIndex (1,5,7),true,(133897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[506, 5, 578, 16, 506],⟨areaIndex (2,3,7),false,(539573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[549, 5, 579, 14, 559, 603],⟨areaIndex (0,4,7),false,(384553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[550, 6, 580, 15, 22, 10],⟨areaIndex (1,2,7),true,(117429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[551, 7, 581, 16, 551],⟨areaIndex (2,4,7),false,(492171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[552, 8, 582, 17, 510, 579],⟨areaIndex (3,5,7),false,(216047/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[553, 9, 583, 18, 552, 19],⟨areaIndex (4,7,9),false,(1609/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[554, 35, 18, 585, 564, 608],⟨areaIndex (0,4,8),false,(192871/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[555, 36, 19, 586, 555],⟨areaIndex (4,5,8),false,(15829/40000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(15829/40000)⟩, ⟨areaIndex (0,4,8),false,(192871/500000)⟩, ⟨areaIndex (4,7,9),false,(1609/3125)⟩,
   ⟨areaIndex (3,5,7),false,(216047/500000)⟩, ⟨areaIndex (2,4,7),false,(492171/1000000)⟩, ⟨areaIndex (1,2,7),true,(117429/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(384553/1000000)⟩, ⟨areaIndex (2,3,7),false,(539573/1000000)⟩, ⟨areaIndex (1,5,7),true,(133897/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(78157/500000)⟩, ⟨areaIndex (3,4,7),true,(33633/250000)⟩, ⟨areaIndex (5,7,8),true,(141097/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[4, 33, 34, 587, 590, 580, 56],⟨areaIndex (3,8,9),true,(68123/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 572, 37, 38, 41, 608, 604],⟨areaIndex (0,7,8),true,(111009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[4, 572, 38, 35, 612, 609, 56],⟨areaIndex (0,5,8),true,(102571/1000000)⟩⟩, .regular ⟨.polynomial 40,[1, 36],⟨areaIndex (0,2,4),true,(36557/50000)⟩⟩,
   .regular ⟨.polynomial 43,[37, 15],⟨areaIndex (2,4,5),true,(190307/250000)⟩⟩, .regular ⟨.polynomial 74,[14, 3, 40],⟨areaIndex (0,1,8),true,(403387/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[56, 4, 40],⟨areaIndex (0,2,8),true,(76281/200000)⟩⟩, .regular ⟨.polynomial 45,[52, 50, 6],⟨areaIndex (0,3,9),true,(227313/500000)⟩⟩,
   .regular ⟨.polynomial 71,[16, 47, 52],⟨areaIndex (1,5,9),true,(531277/1000000)⟩⟩, .regular ⟨.polynomial 88,[57, 29, 51],⟨areaIndex (2,3,5),true,(149651/200000)⟩⟩,
   .regular ⟨.polynomial 49,[596, 44, 21],⟨areaIndex (2,5,8),true,(378877/1000000)⟩⟩, .regular ⟨.polynomial 50,[597, 26, 55],⟨areaIndex (2,5,9),true,(464069/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(464069/1000000)⟩, ⟨areaIndex (2,5,8),true,(378877/1000000)⟩, ⟨areaIndex (2,3,5),true,(149651/200000)⟩,
   ⟨areaIndex (1,5,9),true,(531277/1000000)⟩, ⟨areaIndex (0,3,9),true,(227313/500000)⟩, ⟨areaIndex (0,2,8),true,(76281/200000)⟩,
   ⟨areaIndex (0,1,8),true,(403387/1000000)⟩, ⟨areaIndex (2,4,5),true,(190307/250000)⟩, ⟨areaIndex (0,2,4),true,(36557/50000)⟩,
   ⟨areaIndex (0,5,8),true,(102571/1000000)⟩, ⟨areaIndex (0,7,8),true,(111009/1000000)⟩, ⟨areaIndex (3,8,9),true,(68123/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 51,[54, 11, 583],⟨areaIndex (3,5,9),true,(115169/250000)⟩⟩, .regular ⟨.polynomial 52,[591, 12, 583],⟨areaIndex (3,7,9),true,(161123/500000)⟩⟩,
   .regular ⟨.polynomial 54,[624, 617, 43, 621, 20],⟨areaIndex (0,5,9),true,(140183/1000000)⟩⟩, .regular ⟨.polynomial 56,[608, 3, 605, 10, 529],⟨areaIndex (2,4,9),true,(7323/50000)⟩⟩,
   .regular ⟨.polynomial 58,[636, 11, 626, 32, 577],⟨areaIndex (0,2,5),true,(102319/1000000)⟩⟩, .regular ⟨.polynomial 80,[58, 603, 624, 41, 20],⟨areaIndex (0,2,7),true,(32253/250000)⟩⟩,
   .regular ⟨.polynomial 76,[12, 605, 11, 613, 19],⟨areaIndex (1,2,8),true,(23651/125000)⟩⟩, .regular ⟨.polynomial 83,[606, 61, 8, 600, 19],⟨areaIndex (2,3,8),true,(143429/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[36, 18, 606, 14, 25, 17, 51],⟨areaIndex (1,5,7),true,(17099/125000)⟩⟩, .regular ⟨.polynomial 9,[11, 624, 607, 13, 45, 6, 586],⟨areaIndex (3,5,7),true,(139643/500000)⟩⟩,
   .regular ⟨.polynomial 63,[63, 609, 600, 18, 20, 615, 26],⟨areaIndex (0,3,8),true,(52583/250000)⟩⟩, .regular ⟨.polynomial 73,[630, 7, 626, 18, 8, 44, 589],⟨areaIndex (5,7,9),true,(617/4000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(617/4000)⟩, ⟨areaIndex (0,3,8),true,(52583/250000)⟩, ⟨areaIndex (3,5,7),true,(139643/500000)⟩,
   ⟨areaIndex (1,5,7),true,(17099/125000)⟩, ⟨areaIndex (2,3,8),true,(143429/1000000)⟩, ⟨areaIndex (1,2,8),true,(23651/125000)⟩,
   ⟨areaIndex (0,2,7),true,(32253/250000)⟩, ⟨areaIndex (0,2,5),true,(102319/1000000)⟩, ⟨areaIndex (2,4,9),true,(7323/50000)⟩,
   ⟨areaIndex (0,5,9),true,(140183/1000000)⟩, ⟨areaIndex (3,7,9),true,(161123/500000)⟩, ⟨areaIndex (3,5,9),true,(115169/250000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 11,[21, 8, 595, 20, 9, 611, 580],⟨areaIndex (0,8,9),true,(693/6250)⟩⟩, .regular ⟨.polynomial 12,[3, 612, 36, 618, 603, 20, 29],⟨areaIndex (3,5,8),true,(234943/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 9, 629, 16, 18, 612, 580],⟨areaIndex (0,3,7),true,(22443/100000)⟩⟩, .regular ⟨.polynomial 85,[60, 10, 25, 22, 65, 613, 50],⟨areaIndex (0,4,7),true,(59393/250000)⟩⟩,
   .regular ⟨.polynomial 17,[24, 606, 615, 1, 21, 38, 35],⟨areaIndex (0,4,8),true,(64949/250000)⟩⟩, .regular ⟨.polynomial 65,[24, 607, 18, 39, 616, 7, 36],⟨areaIndex (4,5,8),true,(273807/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[17, 617, 18, 611, 620, 0, 544],⟨areaIndex (4,8,9),true,(61447/500000)⟩⟩, .regular ⟨.polynomial 20,[58, 602, 609, 22, 627, 7, 56],⟨areaIndex (1,7,8),true,(69943/500000)⟩⟩,
   .regular ⟨.polynomial 67,[56, 603, 610, 20, 12, 8, 57],⟨areaIndex (2,7,8),true,(149799/1000000)⟩⟩, .regular ⟨.polynomial 68,[626, 44, 616, 0, 28, 611, 547],⟨areaIndex (4,7,8),true,(114211/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[43, 32, 2],⟨areaIndex (0,1,8),true,(407209/1000000)⟩⟩, .regular ⟨.polynomial 25,[17, 33, 2],⟨areaIndex (0,2,8),true,(19491/50000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(19491/50000)⟩, ⟨areaIndex (0,1,8),true,(407209/1000000)⟩, ⟨areaIndex (4,7,8),true,(114211/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(149799/1000000)⟩, ⟨areaIndex (1,7,8),true,(69943/500000)⟩, ⟨areaIndex (4,8,9),true,(61447/500000)⟩,
   ⟨areaIndex (4,5,8),true,(273807/1000000)⟩, ⟨areaIndex (0,4,8),true,(64949/250000)⟩, ⟨areaIndex (0,4,7),true,(59393/250000)⟩,
   ⟨areaIndex (0,3,7),true,(22443/100000)⟩, ⟨areaIndex (3,5,8),true,(234943/1000000)⟩, ⟨areaIndex (0,8,9),true,(693/6250)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 26,[18, 639, 51],⟨areaIndex (0,2,9),true,(220769/500000)⟩⟩, .regular ⟨.polynomial 77,[8, 12, 6],⟨areaIndex (0,4,9),true,(49357/100000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 633, 625],⟨areaIndex (1,2,4),true,(46901/125000)⟩⟩, .regular ⟨.polynomial 28,[635, 7, 617],⟨areaIndex (1,3,7),true,(162943/500000)⟩⟩,
   .regular ⟨.polynomial 86,[20, 29, 14],⟨areaIndex (2,3,5),true,(757249/1000000)⟩⟩, .regular ⟨.polynomial 78,[555, 598, 29],⟨areaIndex (3,5,9),false,(331531/500000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 9, 620],⟨areaIndex (2,3,7),true,(96557/250000)⟩⟩, .regular ⟨.polynomial 82,[599, 630, 13],⟨areaIndex (2,5,8),false,(249747/500000)⟩⟩,
   .regular ⟨.polynomial 87,[600, 599, 32],⟨areaIndex (4,5,9),false,(718697/1000000)⟩⟩, .regular ⟨.polynomial 30,[632, 12, 11],⟨areaIndex (2,4,7),true,(35701/100000)⟩⟩,
   .regular ⟨.polynomial 31,[632, 13, 57],⟨areaIndex (2,5,8),true,(47987/125000)⟩⟩, .regular ⟨.polynomial 70,[17, 16, 618],⟨areaIndex (4,5,9),true,(489701/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(489701/1000000)⟩, ⟨areaIndex (2,5,8),true,(47987/125000)⟩, ⟨areaIndex (2,4,7),true,(35701/100000)⟩,
   ⟨areaIndex (4,5,9),false,(718697/1000000)⟩, ⟨areaIndex (2,5,8),false,(249747/500000)⟩, ⟨areaIndex (2,3,7),true,(96557/250000)⟩,
   ⟨areaIndex (3,5,9),false,(331531/500000)⟩, ⟨areaIndex (2,3,5),true,(757249/1000000)⟩, ⟨areaIndex (1,3,7),true,(162943/500000)⟩,
   ⟨areaIndex (1,2,4),true,(46901/125000)⟩, ⟨areaIndex (0,4,9),true,(49357/100000)⟩, ⟨areaIndex (0,2,9),true,(220769/500000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [9, 611] ⟨areaIndex (1,2,3),true,(194833/1000000)⟩, .regular ⟨.polynomial 36,[0],⟨areaIndex (1,2,5),true,(194833/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9],⟨areaIndex (3,4,5),false,(242751/1000000)⟩⟩, .regular ⟨.polynomial 79,[46],⟨areaIndex (2,3,4),false,(59693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[621, 12, 25, 61, 15, 652, 642],⟨areaIndex (2,7,9),true,(223889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[622, 649, 30, 18, 673, 615],⟨areaIndex (1,5,8),false,(629627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[619, 1, 657, 36, 664, 49, 6],⟨areaIndex (4,5,7),true,(142571/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[620, 2, 658, 37, 52, 8, 626],⟨areaIndex (5,7,8),true,(71251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[2, 0, 24, 35, 655, 639, 637],⟨areaIndex (3,4,7),true,(16887/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[571, 31, 10, 37, 571],⟨areaIndex (2,3,8),false,(288161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[614, 3, 644, 12, 624, 668],⟨areaIndex (0,4,7),false,(75593/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[615, 4, 645, 13, 615],⟨areaIndex (2,4,7),false,(488159/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(488159/1000000)⟩, ⟨areaIndex (0,4,7),false,(75593/200000)⟩, ⟨areaIndex (2,3,8),false,(288161/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(16887/125000)⟩, ⟨areaIndex (5,7,8),true,(71251/500000)⟩, ⟨areaIndex (4,5,7),true,(142571/500000)⟩,
   ⟨areaIndex (1,5,8),false,(629627/1000000)⟩, ⟨areaIndex (2,7,9),true,(223889/1000000)⟩, ⟨areaIndex (2,3,4),false,(59693/250000)⟩,
   ⟨areaIndex (3,4,5),false,(242751/1000000)⟩, ⟨areaIndex (1,2,5),true,(194833/1000000)⟩, ⟨areaIndex (1,2,3),true,(194833/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[616, 5, 646, 14, 574, 643],⟨areaIndex (3,5,7),false,(85173/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[617, 31, 14, 648, 9, 10],⟨areaIndex (3,4,8),false,(837/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[618, 32, 15, 649, 618],⟨areaIndex (4,5,8),false,(77881/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[3, 29, 30, 650, 653, 643, 49],⟨areaIndex (3,8,9),true,(68337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, true⟩,[20, 8, 31, 650, 578, 6],⟨areaIndex (2,3,7),false,(533019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[20, 636, 34, 35, 37, 672, 668],⟨areaIndex (0,7,8),true,(111707/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 644],⟨areaIndex (0,1,3),true,(711557/1000000)⟩⟩, .regular ⟨.polynomial 43,[33, 11],⟨areaIndex (2,4,5),true,(763563/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[32, 39, 655],⟨areaIndex (0,2,4),true,(92827/125000)⟩⟩, .regular ⟨.polynomial 75,[51, 3, 36],⟨areaIndex (0,2,8),true,(195259/500000)⟩⟩,
   .regular ⟨.polynomial 45,[47, 45, 6],⟨areaIndex (0,3,9),true,(228943/500000)⟩⟩, .regular ⟨.polynomial 88,[51, 24, 45],⟨areaIndex (2,3,5),true,(190567/250000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(190567/250000)⟩, ⟨areaIndex (0,3,9),true,(228943/500000)⟩, ⟨areaIndex (0,2,8),true,(195259/500000)⟩,
   ⟨areaIndex (0,2,4),true,(92827/125000)⟩, ⟨areaIndex (2,4,5),true,(763563/1000000)⟩, ⟨areaIndex (0,1,3),true,(711557/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(111707/1000000)⟩, ⟨areaIndex (2,3,7),false,(533019/1000000)⟩, ⟨areaIndex (3,8,9),true,(68337/500000)⟩,
   ⟨areaIndex (4,5,8),false,(77881/200000)⟩, ⟨areaIndex (3,4,8),false,(837/6250)⟩, ⟨areaIndex (3,5,7),false,(85173/200000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 49,[658, 39, 16],⟨areaIndex (2,5,8),true,(385301/1000000)⟩⟩, .regular ⟨.polynomial 50,[659, 20, 49],⟨areaIndex (2,5,9),true,(471139/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[48, 10, 645],⟨areaIndex (3,5,9),true,(464617/1000000)⟩⟩, .regular ⟨.polynomial 52,[653, 11, 645],⟨areaIndex (3,7,9),true,(161337/500000)⟩⟩,
   .regular ⟨.polynomial 54,[686, 679, 38, 683, 17],⟨areaIndex (0,5,9),true,(18041/125000)⟩⟩, .regular ⟨.polynomial 56,[670, 3, 667, 9, 591],⟨areaIndex (2,4,9),true,(73871/500000)⟩⟩,
   .regular ⟨.polynomial 58,[698, 10, 688, 28, 639],⟨areaIndex (0,2,5),true,(51443/500000)⟩⟩, .regular ⟨.polynomial 80,[52, 665, 686, 36, 18],⟨areaIndex (0,2,7),true,(66677/500000)⟩⟩,
   .regular ⟨.polynomial 90,[676, 46, 675, 658, 18],⟨areaIndex (1,7,8),true,(17987/125000)⟩⟩, .regular ⟨.polynomial 83,[668, 55, 8, 662, 18],⟨areaIndex (2,3,8),true,(14813/100000)⟩⟩,
   .regular ⟨.polynomial 9,[10, 685, 668, 11, 39, 5, 647],⟨areaIndex (3,5,7),true,(28691/100000)⟩⟩, .regular ⟨.polynomial 63,[56, 670, 661, 14, 17, 676, 23],⟨areaIndex (0,3,8),true,(53707/250000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(53707/250000)⟩, ⟨areaIndex (3,5,7),true,(28691/100000)⟩, ⟨areaIndex (2,3,8),true,(14813/100000)⟩,
   ⟨areaIndex (1,7,8),true,(17987/125000)⟩, ⟨areaIndex (0,2,7),true,(66677/500000)⟩, ⟨areaIndex (0,2,5),true,(51443/500000)⟩,
   ⟨areaIndex (2,4,9),true,(73871/500000)⟩, ⟨areaIndex (0,5,9),true,(18041/125000)⟩, ⟨areaIndex (3,7,9),true,(161337/500000)⟩,
   ⟨areaIndex (3,5,9),true,(464617/1000000)⟩, ⟨areaIndex (2,5,9),true,(471139/1000000)⟩, ⟨areaIndex (2,5,8),true,(385301/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 73,[691, 6, 687, 16, 7, 38, 650],⟨areaIndex (5,7,9),true,(15731/100000)⟩⟩, .regular ⟨.polynomial 13,[18, 671, 45, 6, 58, 35, 599],⟨areaIndex (0,1,7),true,(158137/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[664, 7, 20, 14, 2, 672, 42],⟨areaIndex (0,3,7),true,(57407/250000)⟩⟩, .regular ⟨.polynomial 17,[18, 665, 674, 0, 17, 30, 22],⟨areaIndex (0,4,8),true,(268613/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[20, 666, 15, 31, 675, 5, 23],⟨areaIndex (4,5,8),true,(14047/50000)⟩⟩, .regular ⟨.polynomial 66,[14, 676, 15, 670, 679, 0, 603],⟨areaIndex (4,8,9),true,(62377/500000)⟩⟩,
   .regular ⟨.polynomial 67,[47, 661, 668, 16, 8, 5, 48],⟨areaIndex (2,7,8),true,(38849/250000)⟩⟩, .regular ⟨.polynomial 68,[684, 35, 674, 0, 23, 669, 605],⟨areaIndex (4,7,8),true,(3601/31250)⟩⟩,
   .regular ⟨.polynomial 81,[658, 4, 679],⟨areaIndex (0,2,8),false,(31543/62500)⟩⟩, .regular ⟨.polynomial 26,[13, 696, 40],⟨areaIndex (0,2,9),true,(450243/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[690, 13, 672],⟨areaIndex (1,3,7),true,(41237/125000)⟩⟩, .regular ⟨.polynomial 30,[682, 4, 3],⟨areaIndex (2,4,7),true,(90907/250000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(90907/250000)⟩, ⟨areaIndex (1,3,7),true,(41237/125000)⟩, ⟨areaIndex (0,2,9),true,(450243/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(31543/62500)⟩, ⟨areaIndex (4,7,8),true,(3601/31250)⟩, ⟨areaIndex (2,7,8),true,(38849/250000)⟩,
   ⟨areaIndex (4,8,9),true,(62377/500000)⟩, ⟨areaIndex (4,5,8),true,(14047/50000)⟩, ⟨areaIndex (0,4,8),true,(268613/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(57407/250000)⟩, ⟨areaIndex (0,1,7),true,(158137/1000000)⟩, ⟨areaIndex (5,7,9),true,(15731/100000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[665, 1, 9, 10, 2, 696, 686],⟨areaIndex (2,7,9),true,(228809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[4, 6, 31, 17, 707, 29, 8],⟨areaIndex (4,5,7),true,(291081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[654, 0, 684, 2, 654],⟨areaIndex (2,4,7),false,(24111/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[0, 7, 8, 686, 689, 679, 23],⟨areaIndex (3,8,9),true,(68647/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(68647/500000)⟩, ⟨areaIndex (2,4,7),false,(24111/50000)⟩, ⟨areaIndex (4,5,7),true,(291081/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(228809/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(66677/500000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(228809/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(68647/500000)⟩, ⟨areaIndex (4,8,9),true,(62377/500000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hsub : exported.all (state54.contains) = true := by decide +kernel
  intro e he
  exact hb55 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppppmpmmStage2
