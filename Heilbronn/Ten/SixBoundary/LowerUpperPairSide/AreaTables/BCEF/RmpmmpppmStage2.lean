module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpppm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpppmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((13757/100000),(399727/1000000)), ((113523/1000000),(5009/20000)), ((16181/25000),(390293/500000)), ((772841/1000000),(907/1000)), ((113523/1000000),(5009/20000)), ((772841/1000000),(476581/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((289821/500000),(21027/31250)), ((93413/500000),(294933/1000000)), ((671217/1000000),(196193/250000)), ((683939/1000000),(829311/1000000)), ((934479/1000000),(1)), ((237451/500000),(119829/200000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,7,9) true, Bracket.fact (4,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(217561290201/500000000000)⟩, ⟨areaIndex (3,4,9),false,(194569195873/500000000000)⟩, ⟨areaIndex (2,5,9),false,(18100700923/25000000000)⟩,
   ⟨areaIndex (2,5,7),false,(26914532251/125000000000)⟩, ⟨areaIndex (2,4,9),false,(134506774393/200000000000)⟩, ⟨areaIndex (2,4,8),false,(580149378987/1000000000000)⟩,
   ⟨areaIndex (2,4,7),false,(183034755961/1000000000000)⟩, ⟨areaIndex (2,3,8),false,(140580063377/500000000000)⟩, ⟨areaIndex (2,3,4),false,(836841319/1000000000)⟩,
   ⟨areaIndex (1,4,8),false,(671249/1000000)⟩, ⟨areaIndex (1,4,7),false,(559341/1000000)⟩, ⟨areaIndex (1,3,4),false,(886477/1000000)⟩,
   ⟨areaIndex (1,2,9),false,(79933492227/200000000000)⟩, ⟨areaIndex (1,2,8),false,(553202683593/1000000000000)⟩, ⟨areaIndex (1,2,7),false,(196738891779/1000000000000)⟩,
   ⟨areaIndex (1,2,3),false,(605026141/1000000000)⟩, ⟨areaIndex (0,4,9),false,(206033764841/250000000000)⟩, ⟨areaIndex (0,3,5),false,(101949/125000)⟩,
   ⟨areaIndex (0,3,4),false,(790312130267/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(162255453367/250000000000)⟩, ⟨areaIndex (0,2,7),false,(107700627599/500000000000)⟩,
   ⟨areaIndex (5,7,8),true,(260664030021/1000000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(69260618423/500000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(2913119941/25000000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(772841/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(647584862289/1000000000000)⟩, ⟨areaIndex (1,4,9),true,(684029/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(41149/125000)⟩, ⟨areaIndex (1,4,5),true,(113523/1000000)⟩, ⟨areaIndex (1,3,5),true,(772841/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(14991/20000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(39679/100000)⟩, ⟨areaIndex (0,4,8),true,(295324129441/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(1783884777/4000000000)⟩, ⟨areaIndex (0,2,5),true,(3018678817/12500000000)⟩,
   ⟨areaIndex (0,2,4),true,(433898904741/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(13718570051/25000000000)⟩, ⟨areaIndex (0,1,9),true,(83425608333/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(113523/1000000)⟩, ⟨areaIndex (0,1,3),true,(209687869733/1000000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (217561290201/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (194569195873/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (18100700923/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (26914532251/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (134506774393/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (580149378987/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,7) false false
      [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2])] (183034755961/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (140580063377/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (836841319/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false false
      [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (671249/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (559341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (886477/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (79933492227/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (553202683593/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (196738891779/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (605026141/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (206033764841/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (101949/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (790312130267/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (162255453367/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (107700627599/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (5,7,8) true true
      [((-1),[8, 11]), ((1),[5, 8]), ((1),[9, 10]), ((-1),[5, 10])] (260664030021/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (69260618423/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (2913119941/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (772841/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (647584862289/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (684029/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false true
      [((1),[4, 9]), ((-1),[1, 9]), ((-1),[8]), ((1),[1])] (41149/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (113523/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (772841/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (14991/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (39679/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (295324129441/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (1783884777/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (3018678817/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (433898904741/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (13718570051/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (83425608333/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (113523/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (209687869733/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,5,8) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,1,3,4,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 3 4 5 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 7 2 3 4 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 7 3 4 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 9 0 2 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 9 2 4 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 9 2 5 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 3 0 1 7 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 3 1 4 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 7 1 3 4 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 7 1 3 4 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,2,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,4,7)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,2,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,4,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,3,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,2,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,3,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,8) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (3,4,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨7,0,1,3,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨9,1,3,4,7⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 7 2 3 5 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 1 8 2 3 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 4 0 3 5 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 4 1 3 7 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 4 1 3 8 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 4 1 7 8 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 7 9 1 2 3 5

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,3,4,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,3,5,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (3,4,7,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def terms59 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation60 : Relation := .fan (2,3,5) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (3,4,9) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨1,0,3,7,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨3,1,4,7,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨7,1,5,8,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 1 4 3 5 7 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 1 7 2 3 4 5

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 1 7 2 3 8 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 1 7 2 4 8 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 1 8 3 5 7 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 2 5 1 3 4 9

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 2 5 1 3 7 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 3 4 1 2 7 9

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 3 5 1 2 4 9

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 3 7 1 2 4 5

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 3 8 0 1 4 9

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 3 8 1 2 4 9

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (2,3,4,8)

def clause84 : Clause := [(relation84.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[51, 49, 27],⟨areaIndex (0,3,4),true,(120331/250000)⟩⟩, .regular ⟨.polynomial 1,[32, 31, 22],⟨areaIndex (2,5,8),true,(55833/125000)⟩⟩,
   .regular ⟨.polynomial 2,[57, 34, 56, 38, 10],⟨areaIndex (0,2,7),true,(109203/1000000)⟩⟩, .regular ⟨.polynomial 3,[58, 33, 0, 38, 22],⟨areaIndex (2,3,7),true,(24559/250000)⟩⟩,
   .regular ⟨.polynomial 4,[58, 34, 56, 36, 9],⟨areaIndex (0,2,7),true,(70523/500000)⟩⟩, .regular ⟨.polynomial 4,[59, 35, 57, 37, 25],⟨areaIndex (2,4,8),true,(75977/200000)⟩⟩,
   .regular ⟨.polynomial 5,[54, 36, 53, 38, 11],⟨areaIndex (1,2,7),true,(108331/1000000)⟩⟩, .regular ⟨.polynomial 6,[44, 39, 3, 40, 15],⟨areaIndex (2,5,7),true,(25537/250000)⟩⟩,
   .regular ⟨.polynomial 7,[46, 38, 43, 40, 13],⟨areaIndex (2,3,7),true,(129929/1000000)⟩⟩, .regular ⟨.polynomial 8,[68, 36, 60, 54, 27],⟨areaIndex (1,3,8),true,(56439/500000)⟩⟩,
   .regular ⟨.polynomial 9,[65, 36, 9, 44, 18],⟨areaIndex (0,3,9),true,(236439/1000000)⟩⟩, .regular ⟨.polynomial 10,[66, 36, 62, 48, 28],⟨areaIndex (2,3,8),true,(150697/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(150697/1000000)⟩, ⟨areaIndex (0,3,9),true,(236439/1000000)⟩, ⟨areaIndex (1,3,8),true,(56439/500000)⟩,
   ⟨areaIndex (2,3,7),true,(129929/1000000)⟩, ⟨areaIndex (2,5,7),true,(25537/250000)⟩, ⟨areaIndex (1,2,7),true,(108331/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(75977/200000)⟩, ⟨areaIndex (0,2,7),true,(70523/500000)⟩, ⟨areaIndex (2,3,7),true,(24559/250000)⟩,
   ⟨areaIndex (0,2,7),true,(109203/1000000)⟩, ⟨areaIndex (2,5,8),true,(55833/125000)⟩, ⟨areaIndex (0,3,4),true,(120331/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[55, 34, 53, 35, 21],⟨areaIndex (4,5,9),true,(55249/500000)⟩⟩, .regular ⟨.polynomial 12,[65, 38, 64, 11, 20],⟨areaIndex (0,5,8),true,(295259/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[60, 40, 55, 48, 18],⟨areaIndex (1,3,9),true,(52583/250000)⟩⟩, .regular ⟨.polynomial 14,[0, 37, 56, 39, 16],⟨areaIndex (1,8,9),true,(106871/500000)⟩⟩,
   .regular ⟨.polynomial 15,[39, 1, 38, 60, 3, 6, 27],⟨areaIndex (5,8,9),true,(58607/500000)⟩⟩, .regular ⟨.polynomial 16,[55, 56, 43, 10, 51, 59, 21],⟨areaIndex (1,3,7),true,(186431/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[45, 57, 40, 0, 42, 60, 19],⟨areaIndex (1,7,8),true,(72727/500000)⟩⟩, .regular ⟨.polynomial 18,[14, 3, 49, 75, 71, 58, 31],⟨areaIndex (0,7,8),true,(218031/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[52, 4, 50, 61, 14, 59, 32],⟨areaIndex (4,7,8),true,(148651/500000)⟩⟩, .regular ⟨.polynomial 20,[13, 5, 51, 61, 19, 60, 33],⟨areaIndex (5,7,8),true,(309253/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[79, 56, 61, 77, 78, 13, 37],⟨areaIndex (0,7,9),true,(5379/40000)⟩⟩, .regular ⟨.polynomial 22,[65, 57, 62, 61, 64, 14, 38],⟨areaIndex (4,7,9),true,(76043/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(76043/250000)⟩, ⟨areaIndex (0,7,9),true,(5379/40000)⟩, ⟨areaIndex (5,7,8),true,(309253/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(148651/500000)⟩, ⟨areaIndex (0,7,8),true,(218031/1000000)⟩, ⟨areaIndex (1,7,8),true,(72727/500000)⟩,
   ⟨areaIndex (1,3,7),true,(186431/1000000)⟩, ⟨areaIndex (5,8,9),true,(58607/500000)⟩, ⟨areaIndex (1,8,9),true,(106871/500000)⟩,
   ⟨areaIndex (1,3,9),true,(52583/250000)⟩, ⟨areaIndex (0,5,8),true,(295259/1000000)⟩, ⟨areaIndex (4,5,9),true,(55249/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[52, 17, 67, 15, 68, 56, 35],⟨areaIndex (2,5,7),true,(54541/500000)⟩⟩, .regular ⟨.polynomial 24,[70, 55, 52, 18, 15, 57, 34],⟨areaIndex (2,3,7),true,(4203/31250)⟩⟩,
   .regular ⟨.polynomial 25,[77, 12, 51],⟨areaIndex (0,3,5),true,(481259/1000000)⟩⟩, .regular ⟨.polynomial 26,[20, 9, 1],⟨areaIndex (1,2,3),true,(214629/500000)⟩⟩,
   .regular ⟨.polynomial 27,[42, 38, 60],⟨areaIndex (1,2,4),false,(16577/25000)⟩⟩, .regular ⟨.polynomial 28,[22, 10, 59],⟨areaIndex (1,2,8),true,(69357/200000)⟩⟩,
   .regular ⟨.polynomial 29,[62, 60, 9],⟨areaIndex (2,4,8),true,(241651/500000)⟩⟩, .regular ⟨.polynomial 30,[6, 61, 9],⟨areaIndex (2,5,8),true,(102267/200000)⟩⟩,
   .regular ⟨.polynomial 31,[57, 56, 15],⟨areaIndex (3,5,9),true,(151607/500000)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(214629/500000)⟩⟩,
   .regular ⟨.polynomial 33,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[54, 65, 15, 30, 24, 69, 59],⟨areaIndex (3,7,9),true,(113553/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(113553/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(214629/500000)⟩,
   ⟨areaIndex (3,5,9),true,(151607/500000)⟩, ⟨areaIndex (2,5,8),true,(102267/200000)⟩, ⟨areaIndex (2,4,8),true,(241651/500000)⟩,
   ⟨areaIndex (1,2,8),true,(69357/200000)⟩, ⟨areaIndex (1,2,4),false,(16577/25000)⟩, ⟨areaIndex (1,2,3),true,(214629/500000)⟩,
   ⟨areaIndex (0,3,5),true,(481259/1000000)⟩, ⟨areaIndex (2,3,7),true,(4203/31250)⟩, ⟨areaIndex (2,5,7),true,(54541/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[54, 63, 85, 87, 93, 18, 78],⟨areaIndex (1,7,8),true,(155707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[55, 64, 86, 88, 14, 1, 13],⟨areaIndex (7,8,9),true,(69223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[55, 63, 24, 89, 56, 88],⟨areaIndex (0,4,8),false,(599473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[56, 64, 25, 90, 97, 50, 82],⟨areaIndex (1,4,8),false,(329211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,4, false⟩,[53, 70, 3, 33, 11, 0],⟨areaIndex (1,4,7),false,(550697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[53, 70, 80, 34, 100, 96, 30],⟨areaIndex (0,3,7),true,(147917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[54, 71, 81, 35, 87, 80, 68],⟨areaIndex (3,4,7),true,(485061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[55, 72, 82, 36, 87, 80, 10],⟨areaIndex (3,5,7),true,(130443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[56, 73, 83, 37, 34, 32, 68],⟨areaIndex (3,7,8),true,(111051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[53, 2, 77, 19, 105, 104, 103],⟨areaIndex (0,1,7),true,(54633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[54, 3, 78, 20, 12, 90, 89],⟨areaIndex (1,5,7),true,(92451/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[55, 74, 16, 35, 100, 20, 97],⟨areaIndex (0,5,8),true,(166867/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(166867/500000)⟩, ⟨areaIndex (1,5,7),true,(92451/250000)⟩, ⟨areaIndex (0,1,7),true,(54633/500000)⟩,
   ⟨areaIndex (3,7,8),true,(111051/1000000)⟩, ⟨areaIndex (3,5,7),true,(130443/250000)⟩, ⟨areaIndex (3,4,7),true,(485061/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(147917/500000)⟩, ⟨areaIndex (1,4,7),false,(550697/1000000)⟩, ⟨areaIndex (1,4,8),false,(329211/500000)⟩,
   ⟨areaIndex (0,4,8),false,(599473/1000000)⟩, ⟨areaIndex (7,8,9),true,(69223/500000)⟩, ⟨areaIndex (1,7,8),true,(155707/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[56, 75, 17, 36, 14, 92, 91],⟨areaIndex (1,5,8),true,(132347/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[57, 76, 18, 37, 14, 77],⟨areaIndex (3,5,8),false,(203101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[55, 29, 80, 82, 98, 20],⟨areaIndex (1,2,7),true,(119197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,3, false⟩,[56, 30, 81, 83, 66, 96, 41],⟨areaIndex (1,3,7),false,(272801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[57, 31, 82, 84, 90, 40],⟨areaIndex (2,3,7),true,(135407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[58, 32, 83, 85, 18, 81, 3],⟨areaIndex (3,5,7),false,(633859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[59, 33, 84, 86, 88, 80, 78],⟨areaIndex (3,7,9),true,(1919/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,9, false⟩,[60, 34, 85, 87, 59, 77],⟨areaIndex (4,7,9),false,(442007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 34, 11, 81, 93, 3],⟨areaIndex (2,3,8),true,(155267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[3, 35, 12, 82, 65, 90, 63],⟨areaIndex (2,4,8),false,(570033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[4, 36, 13, 83, 23, 61],⟨areaIndex (2,5,8),false,(161653/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,7, false⟩,[59, 42, 83, 84, 41, 12, 98],⟨areaIndex (1,7,8),true,(17733/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(17733/100000)⟩, ⟨areaIndex (2,5,8),false,(161653/250000)⟩, ⟨areaIndex (2,4,8),false,(570033/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(155267/1000000)⟩, ⟨areaIndex (4,7,9),false,(442007/1000000)⟩, ⟨areaIndex (3,7,9),true,(1919/15625)⟩,
   ⟨areaIndex (3,5,7),false,(633859/1000000)⟩, ⟨areaIndex (2,3,7),true,(135407/1000000)⟩, ⟨areaIndex (1,3,7),false,(272801/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(119197/1000000)⟩, ⟨areaIndex (3,5,8),false,(203101/1000000)⟩, ⟨areaIndex (1,5,8),true,(132347/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[111, 12, 85],⟨areaIndex (0,3,5),true,(259867/500000)⟩⟩, .regular ⟨.polynomial 35,[10, 43, 8],⟨areaIndex (1,2,3),true,(88207/200000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 2, 92],⟨areaIndex (1,2,8),true,(389527/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 32, 90],⟨areaIndex (2,3,4),true,(731569/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 96, 94],⟨areaIndex (4,7,8),false,(384033/1000000)⟩⟩, .regular ⟨.polynomial 39,[92, 20, 44],⟨areaIndex (3,4,7),true,(501353/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 99, 32, 2, 31],⟨areaIndex (1,2,4),true,(103397/250000)⟩⟩, .regular ⟨.polynomial 5,[0, 97, 4, 99, 9],⟨areaIndex (1,2,7),true,(65513/500000)⟩⟩,
   .regular ⟨.polynomial 41,[122, 91, 118, 37, 29],⟨areaIndex (2,4,5),true,(142291/1000000)⟩⟩, .regular ⟨.polynomial 42,[2, 3, 114, 101, 77],⟨areaIndex (1,4,7),true,(8277/25000)⟩⟩,
   .regular ⟨.polynomial 11,[113, 92, 111, 93, 30],⟨areaIndex (4,5,9),true,(112651/1000000)⟩⟩, .regular ⟨.polynomial 43,[25, 16, 29, 110, 19],⟨areaIndex (0,7,9),true,(37511/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(37511/250000)⟩, ⟨areaIndex (4,5,9),true,(112651/1000000)⟩, ⟨areaIndex (1,4,7),true,(8277/25000)⟩,
   ⟨areaIndex (2,4,5),true,(142291/1000000)⟩, ⟨areaIndex (1,2,7),true,(65513/500000)⟩, ⟨areaIndex (1,2,4),true,(103397/250000)⟩,
   ⟨areaIndex (3,4,7),true,(501353/1000000)⟩, ⟨areaIndex (4,7,8),false,(384033/1000000)⟩, ⟨areaIndex (2,3,4),true,(731569/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(389527/1000000)⟩, ⟨areaIndex (1,2,3),true,(88207/200000)⟩, ⟨areaIndex (0,3,5),true,(259867/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[2, 17, 111, 6, 20],⟨areaIndex (4,7,9),true,(9999/31250)⟩⟩, .regular ⟨.polynomial 45,[105, 28, 103, 7, 8],⟨areaIndex (2,3,7),true,(148303/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[106, 36, 104, 1, 9],⟨areaIndex (2,7,9),true,(27753/250000)⟩⟩, .regular ⟨.polynomial 47,[44, 30, 105, 102, 10],⟨areaIndex (2,3,8),true,(81139/500000)⟩⟩,
   .regular ⟨.polynomial 48,[117, 21, 115, 102, 20],⟨areaIndex (1,3,9),true,(124383/500000)⟩⟩, .regular ⟨.polynomial 15,[100, 0, 99, 121, 6, 67, 88],⟨areaIndex (5,8,9),true,(1519/12500)⟩⟩,
   .regular ⟨.polynomial 49,[115, 117, 45, 10, 112, 31, 26],⟨areaIndex (2,5,9),true,(535169/1000000)⟩⟩, .regular ⟨.polynomial 50,[46, 16, 0, 69, 113, 30, 44],⟨areaIndex (1,8,9),true,(7847/31250)⟩⟩,
   .regular ⟨.polynomial 19,[112, 0, 110, 121, 49, 119, 92],⟨areaIndex (4,7,8),true,(16503/50000)⟩⟩, .regular ⟨.polynomial 20,[56, 1, 111, 121, 49, 120, 93],⟨areaIndex (5,7,8),true,(338207/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 51, 107, 136, 133, 13, 90],⟨areaIndex (0,5,8),true,(72839/200000)⟩⟩, .regular ⟨.polynomial 52,[28, 16, 122, 19, 6, 115, 87],⟨areaIndex (1,3,7),true,(211091/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(211091/1000000)⟩, ⟨areaIndex (0,5,8),true,(72839/200000)⟩, ⟨areaIndex (5,7,8),true,(338207/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(16503/50000)⟩, ⟨areaIndex (1,8,9),true,(7847/31250)⟩, ⟨areaIndex (2,5,9),true,(535169/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(1519/12500)⟩, ⟨areaIndex (1,3,9),true,(124383/500000)⟩, ⟨areaIndex (2,3,8),true,(81139/500000)⟩,
   ⟨areaIndex (2,7,9),true,(27753/250000)⟩, ⟨areaIndex (2,3,7),true,(148303/1000000)⟩, ⟨areaIndex (4,7,9),true,(9999/31250)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[29, 17, 123, 20, 7, 116, 32],⟨areaIndex (2,4,9),true,(260201/500000)⟩⟩, .regular ⟨.polynomial 53,[75, 0, 109, 18, 8, 54, 93],⟨areaIndex (1,8,9),true,(259827/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[48, 19, 0, 118, 125, 55, 90],⟨areaIndex (1,7,8),true,(93951/500000)⟩⟩, .regular ⟨.polynomial 23,[115, 19, 130, 13, 131, 119, 98],⟨areaIndex (2,5,7),true,(14227/125000)⟩⟩,
   .regular ⟨.polynomial 55,[125, 127, 132, 13, 54, 33, 103],⟨areaIndex (5,7,9),true,(173867/500000)⟩⟩, .regular ⟨.polynomial 26,[21, 5, 15],⟨areaIndex (1,2,3),true,(24521/50000)⟩⟩,
   .regular ⟨.polynomial 27,[104, 49, 122],⟨areaIndex (1,2,4),false,(163609/250000)⟩⟩, .regular ⟨.polynomial 28,[23, 4, 121],⟨areaIndex (1,2,8),true,(51491/125000)⟩⟩,
   .regular ⟨.polynomial 56,[18, 124, 26],⟨areaIndex (2,3,4),true,(11604/15625)⟩⟩, .regular ⟨.polynomial 56,[101, 19, 125],⟨areaIndex (3,4,7),false,(595539/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[20, 6, 50],⟨areaIndex (2,3,5),true,(783891/1000000)⟩⟩, .regular ⟨.polynomial 29,[37, 125, 14],⟨areaIndex (2,4,7),false,(146973/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(146973/1000000)⟩, ⟨areaIndex (2,3,5),true,(783891/1000000)⟩, ⟨areaIndex (3,4,7),false,(595539/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(11604/15625)⟩, ⟨areaIndex (1,2,8),true,(51491/125000)⟩, ⟨areaIndex (1,2,4),false,(163609/250000)⟩,
   ⟨areaIndex (1,2,3),true,(24521/50000)⟩, ⟨areaIndex (5,7,9),true,(173867/500000)⟩, ⟨areaIndex (2,5,7),true,(14227/125000)⟩,
   ⟨areaIndex (1,7,8),true,(93951/500000)⟩, ⟨areaIndex (1,8,9),true,(259827/1000000)⟩, ⟨areaIndex (2,4,9),true,(260201/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[128, 126, 15],⟨areaIndex (2,4,8),true,(25803/50000)⟩⟩, .regular ⟨.polynomial 58,[124, 52, 16],⟨areaIndex (3,4,7),true,(534111/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[4, 53, 17],⟨areaIndex (3,4,8),false,(38607/250000)⟩⟩, .regular ⟨.polynomial 31,[124, 123, 21],⟨areaIndex (3,5,9),true,(961/3125)⟩⟩,
   .regular ⟨.polynomial 32,[10],⟨areaIndex (1,2,5),true,(24521/50000)⟩⟩, .regular ⟨.polynomial 59,[8],⟨areaIndex (2,4,5),false,(4021/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[119, 127, 19, 153, 30, 47, 13],⟨areaIndex (7,8,9),true,(151567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[115, 28, 142, 35, 147, 8, 3],⟨areaIndex (3,5,7),true,(17113/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[116, 29, 143, 36, 94, 28, 128],⟨areaIndex (3,7,8),true,(114641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[117, 30, 144, 37, 148, 36, 34],⟨areaIndex (4,5,7),true,(11979/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[114, 8, 138, 32, 166, 165, 164],⟨areaIndex (0,1,7),true,(27401/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[115, 9, 139, 33, 6, 151, 150],⟨areaIndex (1,5,7),true,(427347/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(427347/1000000)⟩, ⟨areaIndex (0,1,7),true,(27401/250000)⟩, ⟨areaIndex (4,5,7),true,(11979/100000)⟩,
   ⟨areaIndex (3,7,8),true,(114641/1000000)⟩, ⟨areaIndex (3,5,7),true,(17113/31250)⟩, ⟨areaIndex (7,8,9),true,(151567/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(4021/15625)⟩, ⟨areaIndex (1,2,5),true,(24521/50000)⟩, ⟨areaIndex (3,5,9),true,(961/3125)⟩,
   ⟨areaIndex (3,4,8),false,(38607/250000)⟩, ⟨areaIndex (3,4,7),true,(534111/1000000)⟩, ⟨areaIndex (2,4,8),true,(25803/50000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[116, 135, 11, 32, 7, 152, 151],⟨areaIndex (1,5,8),true,(280997/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[117, 136, 12, 33, 74, 137],⟨areaIndex (3,5,8),false,(76879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,3, false⟩,[52, 29, 140, 142, 125, 155, 100],⟨areaIndex (1,3,7),false,(53381/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,5, false⟩,[53, 30, 141, 143, 9, 52],⟨areaIndex (2,5,7),false,(208703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[54, 31, 142, 144, 120, 13],⟨areaIndex (3,4,7),false,(294489/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[55, 32, 143, 145, 78, 141, 3],⟨areaIndex (3,5,7),false,(310481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,9, false⟩,[56, 33, 144, 146, 118, 136],⟨areaIndex (4,7,9),false,(109479/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,5,9, false⟩,[57, 34, 145, 147, 117, 44, 37],⟨areaIndex (5,7,9),false,(56197/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[57, 34, 146, 28, 15, 24],⟨areaIndex (1,2,7),true,(71521/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[58, 35, 147, 29, 26, 160, 77],⟨areaIndex (1,4,7),false,(545311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[59, 36, 148, 30, 152, 18, 142],⟨areaIndex (3,7,9),true,(123853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[6, 38, 14, 146, 26, 45],⟨areaIndex (2,3,8),true,(16797/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(16797/100000)⟩, ⟨areaIndex (3,7,9),true,(123853/1000000)⟩, ⟨areaIndex (1,4,7),false,(545311/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(71521/500000)⟩, ⟨areaIndex (5,7,9),false,(56197/125000)⟩, ⟨areaIndex (4,7,9),false,(109479/250000)⟩,
   ⟨areaIndex (3,5,7),false,(310481/500000)⟩, ⟨areaIndex (3,4,7),false,(294489/500000)⟩, ⟨areaIndex (2,5,7),false,(208703/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(53381/200000)⟩, ⟨areaIndex (3,5,8),false,(76879/500000)⟩, ⟨areaIndex (1,5,8),true,(280997/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[6, 38, 15, 145, 131, 163, 2],⟨areaIndex (1,4,8),false,(650763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[7, 39, 16, 146, 129, 52, 25],⟨areaIndex (2,4,8),false,(138189/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[8, 40, 17, 147, 87, 10],⟨areaIndex (2,5,8),false,(634969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, false⟩,[9, 41, 18, 148, 151, 25],⟨areaIndex (3,4,8),true,(48581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,7, false⟩,[124, 46, 148, 149, 40, 16, 163],⟨areaIndex (1,7,8),true,(197441/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 41, 51],⟨areaIndex (1,2,3),true,(125609/250000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 1, 156],⟨areaIndex (1,2,8),true,(433483/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 30, 3],⟨areaIndex (2,3,4),true,(97649/125000)⟩⟩,
   .regular ⟨.polynomial 60,[54, 40, 24],⟨areaIndex (2,3,5),true,(161947/200000)⟩⟩, .regular ⟨.polynomial 38,[7, 161, 159],⟨areaIndex (4,7,8),false,(91689/250000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 25, 49],⟨areaIndex (3,4,7),true,(541863/1000000)⟩⟩, .regular ⟨.polynomial 61,[7, 155, 153],⟨areaIndex (3,4,9),true,(141581/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(141581/500000)⟩, ⟨areaIndex (3,4,7),true,(541863/1000000)⟩, ⟨areaIndex (4,7,8),false,(91689/250000)⟩,
   ⟨areaIndex (2,3,5),true,(161947/200000)⟩, ⟨areaIndex (2,3,4),true,(97649/125000)⟩, ⟨areaIndex (1,2,8),true,(433483/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(125609/250000)⟩, ⟨areaIndex (1,7,8),true,(197441/1000000)⟩, ⟨areaIndex (3,4,8),true,(48581/500000)⟩,
   ⟨areaIndex (2,5,8),false,(634969/1000000)⟩, ⟨areaIndex (2,4,8),false,(138189/250000)⟩, ⟨areaIndex (1,4,8),false,(650763/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 62,[191, 171, 25, 55, 21],⟨areaIndex (0,1,9),true,(87609/500000)⟩⟩, .regular ⟨.polynomial 40,[7, 64, 32, 5, 98],⟨areaIndex (1,2,4),true,(501217/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 164, 7, 166, 12],⟨areaIndex (1,2,7),true,(157261/1000000)⟩⟩, .regular ⟨.polynomial 7,[7, 165, 15, 167, 13],⟨areaIndex (2,3,7),true,(79847/500000)⟩⟩,
   .regular ⟨.polynomial 8,[195, 12, 187, 181, 154],⟨areaIndex (1,3,8),true,(56991/500000)⟩⟩, .regular ⟨.polynomial 63,[182, 18, 53, 5, 24],⟨areaIndex (1,3,9),true,(8097/31250)⟩⟩,
   .regular ⟨.polynomial 64,[10, 163, 18, 166, 103],⟨areaIndex (3,4,8),true,(97323/1000000)⟩⟩, .regular ⟨.polynomial 65,[11, 34, 3, 0, 26],⟨areaIndex (2,3,8),true,(89221/500000)⟩⟩,
   .regular ⟨.polynomial 66,[6, 163, 183, 43, 19],⟨areaIndex (2,4,5),true,(161653/1000000)⟩⟩, .regular ⟨.polynomial 67,[57, 35, 33, 10, 27],⟨areaIndex (1,4,7),true,(6463/15625)⟩⟩,
   .regular ⟨.polynomial 44,[0, 23, 181, 11, 27],⟨areaIndex (1,3,7),true,(11603/50000)⟩⟩, .regular ⟨.polynomial 44,[1, 24, 182, 12, 32],⟨areaIndex (4,7,9),true,(76149/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(76149/200000)⟩, ⟨areaIndex (1,3,7),true,(11603/50000)⟩, ⟨areaIndex (1,4,7),true,(6463/15625)⟩,
   ⟨areaIndex (2,4,5),true,(161653/1000000)⟩, ⟨areaIndex (2,3,8),true,(89221/500000)⟩, ⟨areaIndex (3,4,8),true,(97323/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(8097/31250)⟩, ⟨areaIndex (1,3,8),true,(56991/500000)⟩, ⟨areaIndex (2,3,7),true,(79847/500000)⟩,
   ⟨areaIndex (1,2,7),true,(157261/1000000)⟩, ⟨areaIndex (1,2,4),true,(501217/1000000)⟩, ⟨areaIndex (0,1,9),true,(87609/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 68,[36, 25, 183, 40, 33],⟨areaIndex (5,7,9),true,(194557/500000)⟩⟩, .regular ⟨.polynomial 69,[37, 42, 184, 63, 29],⟨areaIndex (1,7,8),true,(107017/500000)⟩⟩,
   .regular ⟨.polynomial 70,[10, 40, 178, 42, 33],⟨areaIndex (2,5,7),true,(29737/250000)⟩⟩, .regular ⟨.polynomial 45,[179, 42, 177, 16, 17],⟨areaIndex (2,3,7),true,(20809/125000)⟩⟩,
   .regular ⟨.polynomial 46,[180, 45, 178, 4, 18],⟨areaIndex (2,7,9),true,(6749/50000)⟩⟩, .regular ⟨.polynomial 71,[9, 172, 52, 174, 26],⟨areaIndex (3,4,8),true,(101719/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[53, 45, 180, 0, 20],⟨areaIndex (2,3,8),true,(187103/1000000)⟩⟩, .regular ⟨.polynomial 72,[6, 196, 32, 194, 51, 9, 37],⟨areaIndex (1,4,9),true,(697177/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[24, 44, 180, 17, 11, 9, 117],⟨areaIndex (1,4,7),true,(85111/200000)⟩⟩, .regular ⟨.polynomial 49,[24, 192, 53, 18, 187, 45, 42],⟨areaIndex (2,5,9),true,(306119/500000)⟩⟩,
   .regular ⟨.polynomial 74,[3, 193, 178, 19, 188, 8, 43],⟨areaIndex (2,8,9),true,(194567/1000000)⟩⟩, .regular ⟨.polynomial 75,[58, 194, 177, 20, 0, 2, 159],⟨areaIndex (1,7,8),true,(216223/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(216223/1000000)⟩, ⟨areaIndex (2,8,9),true,(194567/1000000)⟩, ⟨areaIndex (2,5,9),true,(306119/500000)⟩,
   ⟨areaIndex (1,4,7),true,(85111/200000)⟩, ⟨areaIndex (1,4,9),true,(697177/1000000)⟩, ⟨areaIndex (2,3,8),true,(187103/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(101719/1000000)⟩, ⟨areaIndex (2,7,9),true,(6749/50000)⟩, ⟨areaIndex (2,3,7),true,(20809/125000)⟩,
   ⟨areaIndex (2,5,7),true,(29737/250000)⟩, ⟨areaIndex (1,7,8),true,(107017/500000)⟩, ⟨areaIndex (5,7,9),true,(194557/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 76,[11, 19, 37, 47, 56, 0, 42],⟨areaIndex (1,8,9),true,(72649/250000)⟩⟩, .regular ⟨.polynomial 19,[189, 0, 187, 5, 60, 196, 169],⟨areaIndex (4,7,8),true,(87483/250000)⟩⟩,
   .regular ⟨.polynomial 19,[190, 1, 188, 6, 61, 197, 28],⟨areaIndex (1,2,9),true,(381333/1000000)⟩⟩, .regular ⟨.polynomial 19,[29, 171, 191, 2, 62, 198, 189],⟨areaIndex (1,4,9),false,(384739/500000)⟩⟩,
   .regular ⟨.polynomial 52,[41, 26, 199, 32, 22, 192, 49],⟨areaIndex (2,4,9),true,(595061/1000000)⟩⟩, .regular ⟨.polynomial 77,[1, 126, 29, 60, 23, 20, 206],⟨areaIndex (2,5,9),false,(344983/500000)⟩⟩,
   .regular ⟨.polynomial 77,[207, 8, 30, 61, 24, 21, 2],⟨areaIndex (2,3,5),true,(166257/200000)⟩⟩, .regular ⟨.polynomial 78,[44, 62, 202, 0, 25, 16, 1],⟨areaIndex (1,3,7),true,(979/4000)⟩⟩,
   .regular ⟨.polynomial 79,[29, 32, 15, 209, 203, 36, 176],⟨areaIndex (3,4,7),true,(273171/500000)⟩⟩, .regular ⟨.polynomial 80,[31, 65, 4, 209, 6, 193, 130],⟨areaIndex (1,4,9),true,(716081/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[25, 2, 209, 18, 65, 1, 52],⟨areaIndex (1,2,4),true,(131409/250000)⟩⟩, .regular ⟨.polynomial 82,[225, 191, 1, 218, 34, 17, 183],⟨areaIndex (1,3,8),true,(115243/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(115243/1000000)⟩, ⟨areaIndex (1,2,4),true,(131409/250000)⟩, ⟨areaIndex (1,4,9),true,(716081/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(273171/500000)⟩, ⟨areaIndex (1,3,7),true,(979/4000)⟩, ⟨areaIndex (2,3,5),true,(166257/200000)⟩,
   ⟨areaIndex (2,5,9),false,(344983/500000)⟩, ⟨areaIndex (2,4,9),true,(595061/1000000)⟩, ⟨areaIndex (1,4,9),false,(384739/500000)⟩,
   ⟨areaIndex (1,2,9),true,(381333/1000000)⟩, ⟨areaIndex (4,7,8),true,(87483/250000)⟩, ⟨areaIndex (1,8,9),true,(72649/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 83,[1, 192, 7, 0, 9, 18, 8],⟨areaIndex (2,3,8),true,(203059/1000000)⟩⟩, .regular ⟨.polynomial 84,[177, 0, 19],⟨areaIndex (2,4,8),false,(16627/31250)⟩⟩,
   .regular ⟨.polynomial 29,[0, 200, 12],⟨areaIndex (2,4,7),false,(22283/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(22283/250000)⟩, ⟨areaIndex (2,4,8),false,(16627/31250)⟩, ⟨areaIndex (2,3,8),true,(203059/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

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
  exact false_of_endpoints (l := 203) (u := 0)
    (index := areaIndex (2,4,7)) (low := (93/1000))
    (high := (22283/250000)) hb15
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpppmStage2
