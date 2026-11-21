module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhlStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((166147/1000000),(697543/2000000)), ((115113/1000000),(252291/1000000)), ((264239/500000),(673943/1000000)), ((382787/500000),(907/1000)), ((115113/1000000),(141723/500000)), ((382787/500000),(966811/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((565653/1000000),(324441/500000)), ((357697/1000000),(44201/100000)), ((83723/125000),(26121/31250)), ((45499/62500),(833751/1000000)), ((403981/500000),(1)), ((680741/2000000),(19577/40000))]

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
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(575281728417/1000000000000)⟩, ⟨areaIndex (3,4,7),false,(526465354761/1000000000000)⟩, ⟨areaIndex (2,3,7),false,(24233948457/100000000000)⟩,
   ⟨areaIndex (1,3,4),false,(884887/1000000)⟩, ⟨areaIndex (1,2,8),false,(46592507133/100000000000)⟩, ⟨areaIndex (1,2,4),false,(55883/100000)⟩,
   ⟨areaIndex (1,2,3),false,(50685881/100000000)⟩, ⟨areaIndex (0,8,9),false,(137727971819/250000000000)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩,
   ⟨areaIndex (0,3,5),false,(100083/125000)⟩, ⟨areaIndex (0,3,4),false,(764851159749/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(1236753740833/2000000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(48081628949/250000000000)⟩, ⟨areaIndex (4,7,8),true,(29042075411/250000000000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(26559342223/80000000000)⟩,
   ⟨areaIndex (2,5,8),true,(486598753963/1000000000000)⟩, ⟨areaIndex (2,5,7),true,(136371426081/1000000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(382787/500000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(66029106723/200000000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(382787/500000)⟩, ⟨areaIndex (1,3,4),true,(143890283/200000000)⟩, ⟨areaIndex (1,2,9),true,(188011814567/2000000000000)⟩,
   ⟨areaIndex (1,2,7),true,(98791261339/1000000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(13958382283/50000000000)⟩,
   ⟨areaIndex (0,4,7),true,(683882549679/2000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(226313749247/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(204100548167/500000000000)⟩, ⟨areaIndex (0,2,7),true,(195211509891/1000000000000)⟩,
   ⟨areaIndex (0,2,5),true,(44054190319/200000000000)⟩, ⟨areaIndex (0,2,4),true,(153723227561/400000000000)⟩, ⟨areaIndex (0,2,3),true,(241465491053/500000000000)⟩,
   ⟨areaIndex (0,1,9),true,(308591704339/2000000000000)⟩, ⟨areaIndex (0,1,8),true,(175957344829/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(116031444141/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(235148840251/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (575281728417/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (526465354761/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true false
      [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3])] (24233948457/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (884887/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (46592507133/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (55883/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (50685881/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (137727971819/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (1133259/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (100083/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (764851159749/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (1236753740833/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (5,7,8) true true
      [((-1),[8, 11]), ((1),[5, 8]), ((1),[9, 10]), ((-1),[5, 10])] (48081628949/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,7,8) true true
      [((-1),[8, 11]), ((1),[8]), ((1),[4, 11]), ((1),[9, 10]), ((-1),[4, 9]), ((-1),[10])] (29042075411/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (26559342223/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (486598753963/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false true
      [((-1),[2, 9]), ((-1),[5, 8]), ((1),[2, 5])] (136371426081/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (382787/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (66029106723/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (382787/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (143890283/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (188011814567/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (98791261339/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (13958382283/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (683882549679/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (226313749247/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (204100548167/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (195211509891/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (44054190319/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (153723227561/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (241465491053/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (308591704339/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (175957344829/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (116031444141/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (235148840251/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,8) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (3,5,7) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 9 1 2 3 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 0 2 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 2 4 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 2 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 0 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 7 1 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 8 0 1 3 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 8 1 3 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,2,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 0 9 1 2 7 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 8 0 1 7 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,2,3,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,3,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 9 2 3 4 5

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,4,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (3,4,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 0 9 1 3 4 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 3 5 0 2 4 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,3,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[44, 41, 17],⟨areaIndex (0,3,5),true,(465167/1000000)⟩⟩, .regular ⟨.polynomial 1,[40, 36, 29],⟨areaIndex (1,2,3),true,(284791/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 36, 20],⟨areaIndex (1,4,8),false,(698887/1000000)⟩⟩, .regular ⟨.polynomial 3,[29, 25, 17],⟨areaIndex (2,4,8),true,(37771/125000)⟩⟩,
   .regular ⟨.polynomial 4,[21, 20, 17],⟨areaIndex (3,5,7),true,(189163/500000)⟩⟩, .regular ⟨.polynomial 4,[5, 22, 21],⟨areaIndex (5,7,8),false,(194641/500000)⟩⟩,
   .regular ⟨.polynomial 5,[61, 23, 50, 42, 15],⟨areaIndex (1,3,8),true,(116237/1000000)⟩⟩, .regular ⟨.polynomial 6,[57, 24, 51, 36, 16],⟨areaIndex (2,3,8),true,(72509/500000)⟩⟩,
   .regular ⟨.polynomial 7,[57, 27, 51, 38, 18],⟨areaIndex (2,4,5),true,(131113/1000000)⟩⟩, .regular ⟨.polynomial 8,[34, 25, 31, 4, 3],⟨areaIndex (2,3,7),true,(122961/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[8, 50, 0, 61, 45, 55, 18],⟨areaIndex (1,2,7),true,(117369/1000000)⟩⟩, .regular ⟨.polynomial 10,[58, 4, 33, 66, 57, 46, 17],⟨areaIndex (0,7,8),true,(162811/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(162811/1000000)⟩, ⟨areaIndex (1,2,7),true,(117369/1000000)⟩, ⟨areaIndex (2,3,7),true,(122961/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(131113/1000000)⟩, ⟨areaIndex (2,3,8),true,(72509/500000)⟩, ⟨areaIndex (1,3,8),true,(116237/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(194641/500000)⟩, ⟨areaIndex (3,5,7),true,(189163/500000)⟩, ⟨areaIndex (2,4,8),true,(37771/125000)⟩,
   ⟨areaIndex (1,4,8),false,(698887/1000000)⟩, ⟨areaIndex (1,2,3),true,(284791/1000000)⟩, ⟨areaIndex (0,3,5),true,(465167/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[38, 5, 34, 49, 8, 47, 18],⟨areaIndex (4,7,8),true,(208777/1000000)⟩⟩, .regular ⟨.polynomial 12,[38, 6, 35, 49, 37, 48, 19],⟨areaIndex (5,7,8),true,(130513/500000)⟩⟩,
   .regular ⟨.polynomial 12,[39, 7, 36, 50, 38, 49, 8],⟨areaIndex (1,2,3),true,(67973/200000)⟩⟩, .regular ⟨.polynomial 13,[14, 37, 32, 62, 59, 40, 17],⟨areaIndex (0,5,8),true,(1911/6250)⟩⟩,
   .regular ⟨.polynomial 14,[53, 38, 34, 5, 9, 42, 13],⟨areaIndex (2,3,7),true,(63411/500000)⟩⟩, .regular ⟨.polynomial 15,[72, 39, 52, 63, 70, 9, 21],⟨areaIndex (0,3,7),true,(164529/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[53, 38, 49, 10, 51, 40, 22],⟨areaIndex (3,7,9),true,(51599/500000)⟩⟩, .regular ⟨.polynomial 17,[66, 1, 2],⟨areaIndex (0,2,3),true,(243281/500000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 8, 42],⟨areaIndex (0,2,8),true,(225511/500000)⟩⟩, .regular ⟨.polynomial 19,[65, 5, 38],⟨areaIndex (0,3,5),true,(6147/12500)⟩⟩,
   .regular ⟨.polynomial 20,[4, 62, 3],⟨areaIndex (0,3,9),true,(360727/1000000)⟩⟩, .regular ⟨.polynomial 21,[49, 45, 10],⟨areaIndex (2,4,8),true,(394777/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(394777/1000000)⟩, ⟨areaIndex (0,3,9),true,(360727/1000000)⟩, ⟨areaIndex (0,3,5),true,(6147/12500)⟩,
   ⟨areaIndex (0,2,8),true,(225511/500000)⟩, ⟨areaIndex (0,2,3),true,(243281/500000)⟩, ⟨areaIndex (3,7,9),true,(51599/500000)⟩,
   ⟨areaIndex (0,3,7),true,(164529/1000000)⟩, ⟨areaIndex (2,3,7),true,(63411/500000)⟩, ⟨areaIndex (0,5,8),true,(1911/6250)⟩,
   ⟨areaIndex (1,2,3),true,(67973/200000)⟩, ⟨areaIndex (5,7,8),true,(130513/500000)⟩, ⟨areaIndex (4,7,8),true,(208777/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[49, 46, 10],⟨areaIndex (2,5,8),true,(490397/1000000)⟩⟩, .regular ⟨.polynomial 23,[42, 41, 11],⟨areaIndex (3,5,7),true,(223513/500000)⟩⟩,
   .regular ⟨.polynomial 24,[11],⟨areaIndex (1,2,5),true,(67973/200000)⟩⟩, .regular ⟨.polynomial 25,[46],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[39, 50, 16, 75, 5, 55, 43],⟨areaIndex (3,7,9),true,(8329/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[38, 46, 13, 73, 82, 64, 61],⟨areaIndex (1,7,8),true,(6161/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[39, 47, 14, 74, 10, 59],⟨areaIndex (2,3,8),true,(909/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[40, 48, 15, 75, 79, 3],⟨areaIndex (2,5,8),false,(670713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[41, 49, 16, 76, 77, 59, 55],⟨areaIndex (2,8,9),true,(34061/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[41, 4, 73, 15, 89, 18, 71],⟨areaIndex (1,2,7),true,(133809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[40, 17, 69, 0, 86, 13, 78],⟨areaIndex (0,7,8),true,(179447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[39, 57, 5, 1, 8, 3],⟨areaIndex (2,5,7),false,(14581/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(14581/50000)⟩, ⟨areaIndex (0,7,8),true,(179447/1000000)⟩, ⟨areaIndex (1,2,7),true,(133809/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(34061/250000)⟩, ⟨areaIndex (2,5,8),false,(670713/1000000)⟩, ⟨areaIndex (2,3,8),true,(909/6250)⟩,
   ⟨areaIndex (1,7,8),true,(6161/50000)⟩, ⟨areaIndex (3,7,9),true,(8329/62500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(67973/200000)⟩, ⟨areaIndex (3,5,7),true,(223513/500000)⟩, ⟨areaIndex (2,5,8),true,(490397/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[8, 53, 11, 5, 8],⟨areaIndex (2,5,8),false,(8357/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[0, 23, 59, 62, 66, 6],⟨areaIndex (2,3,7),true,(136161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[39, 25, 54, 56, 68, 0],⟨areaIndex (2,3,8),true,(146647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[39, 25, 55, 56, 11, 3],⟨areaIndex (2,5,8),false,(660893/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[87, 5, 62],⟨areaIndex (0,2,8),true,(233829/500000)⟩⟩, .regular ⟨.polynomial 27,[7, 11, 63],⟨areaIndex (1,2,8),true,(350029/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[71, 64, 3, 67, 2],⟨areaIndex (2,3,7),true,(13799/100000)⟩⟩, .regular ⟨.polynomial 29,[73, 59, 0, 61, 44],⟨areaIndex (2,3,8),true,(14697/100000)⟩⟩,
   .regular ⟨.polynomial 8,[69, 60, 66, 18, 38],⟨areaIndex (2,3,7),true,(69687/500000)⟩⟩, .regular ⟨.polynomial 30,[67, 96, 15, 90, 3, 85, 52],⟨areaIndex (1,2,7),true,(67877/500000)⟩⟩,
   .regular ⟨.polynomial 11,[72, 39, 68, 83, 22, 81, 52],⟨areaIndex (4,7,8),true,(225769/1000000)⟩⟩, .regular ⟨.polynomial 12,[72, 40, 69, 83, 22, 82, 53],⟨areaIndex (5,7,8),true,(261723/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(261723/1000000)⟩, ⟨areaIndex (4,7,8),true,(225769/1000000)⟩, ⟨areaIndex (1,2,7),true,(67877/500000)⟩,
   ⟨areaIndex (2,3,7),true,(69687/500000)⟩, ⟨areaIndex (2,3,8),true,(14697/100000)⟩, ⟨areaIndex (2,3,7),true,(13799/100000)⟩,
   ⟨areaIndex (1,2,8),true,(350029/1000000)⟩, ⟨areaIndex (0,2,8),true,(233829/500000)⟩, ⟨areaIndex (2,5,8),false,(660893/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(146647/1000000)⟩, ⟨areaIndex (2,3,7),true,(136161/1000000)⟩, ⟨areaIndex (2,5,8),false,(8357/12500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 13,[26, 70, 65, 95, 92, 73, 50],⟨areaIndex (0,5,8),true,(63193/200000)⟩⟩, .regular ⟨.polynomial 15,[104, 71, 84, 8, 102, 5, 53],⟨areaIndex (0,3,7),true,(88441/500000)⟩⟩,
   .regular ⟨.polynomial 31,[103, 17, 90, 8, 101, 72, 61],⟨areaIndex (1,7,9),true,(101411/1000000)⟩⟩, .regular ⟨.polynomial 17,[98, 1, 6],⟨areaIndex (0,2,3),true,(511467/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[96, 3, 69],⟨areaIndex (0,3,5),true,(100393/200000)⟩⟩, .regular ⟨.polynomial 20,[3, 93, 24],⟨areaIndex (0,3,9),true,(201573/500000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 89, 9],⟨areaIndex (1,2,3),true,(5752/15625)⟩⟩, .regular ⟨.polynomial 33,[90, 4, 26],⟨areaIndex (1,3,9),true,(13107/40000)⟩⟩,
   .regular ⟨.polynomial 21,[82, 78, 9],⟨areaIndex (2,4,8),true,(411769/1000000)⟩⟩, .regular ⟨.polynomial 22,[82, 79, 9],⟨areaIndex (2,5,8),true,(245547/500000)⟩⟩,
   .regular ⟨.polynomial 23,[75, 74, 10],⟨areaIndex (3,5,7),true,(447723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[70, 81, 24, 106, 5, 86, 74],⟨areaIndex (3,7,9),true,(34911/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(34911/250000)⟩, ⟨areaIndex (3,5,7),true,(447723/1000000)⟩, ⟨areaIndex (2,5,8),true,(245547/500000)⟩,
   ⟨areaIndex (2,4,8),true,(411769/1000000)⟩, ⟨areaIndex (1,3,9),true,(13107/40000)⟩, ⟨areaIndex (1,2,3),true,(5752/15625)⟩,
   ⟨areaIndex (0,3,9),true,(201573/500000)⟩, ⟨areaIndex (0,3,5),true,(100393/200000)⟩, ⟨areaIndex (0,2,3),true,(511467/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(101411/1000000)⟩, ⟨areaIndex (0,3,7),true,(88441/500000)⟩, ⟨areaIndex (0,5,8),true,(63193/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[69, 77, 11, 104, 8, 89],⟨areaIndex (2,3,8),true,(37083/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[69, 1, 101, 11, 117, 6, 99],⟨areaIndex (1,2,7),true,(13847/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[68, 17, 97, 0, 114, 21, 106],⟨areaIndex (0,7,8),true,(92277/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[67, 85, 33, 1, 7, 90, 78],⟨areaIndex (3,7,9),true,(139841/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[111, 1, 86],⟨areaIndex (0,2,8),true,(94553/200000)⟩⟩, .regular ⟨.polynomial 27,[3, 35, 87],⟨areaIndex (1,2,8),true,(35469/100000)⟩⟩,
   .regular ⟨.polynomial 8,[91, 82, 88, 7, 60],⟨areaIndex (2,3,7),true,(6977/50000)⟩⟩, .regular ⟨.polynomial 11,[93, 60, 89, 104, 10, 102, 73],⟨areaIndex (4,7,8),true,(228887/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[93, 61, 90, 104, 10, 103, 74],⟨areaIndex (5,7,8),true,(261851/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 91, 86, 116, 113, 94, 71],⟨areaIndex (0,5,8),true,(319881/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[125, 92, 105, 5, 123, 9, 74],⟨areaIndex (0,3,7),true,(178241/1000000)⟩⟩, .regular ⟨.polynomial 31,[124, 38, 111, 5, 122, 93, 82],⟨areaIndex (1,7,9),true,(3191/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(3191/31250)⟩, ⟨areaIndex (0,3,7),true,(178241/1000000)⟩, ⟨areaIndex (0,5,8),true,(319881/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(261851/1000000)⟩, ⟨areaIndex (4,7,8),true,(228887/1000000)⟩, ⟨areaIndex (2,3,7),true,(6977/50000)⟩,
   ⟨areaIndex (1,2,8),true,(35469/100000)⟩, ⟨areaIndex (0,2,8),true,(94553/200000)⟩, ⟨areaIndex (3,7,9),true,(139841/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(92277/500000)⟩, ⟨areaIndex (1,2,7),true,(13847/100000)⟩, ⟨areaIndex (2,3,8),true,(37083/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 34,[102, 84, 91, 93, 63, 8, 44],⟨areaIndex (4,7,9),true,(10091/100000)⟩⟩, .regular ⟨.polynomial 17,[120, 2, 6],⟨areaIndex (0,2,3),true,(16031/31250)⟩⟩,
   .regular ⟨.polynomial 19,[118, 4, 91],⟨areaIndex (0,3,5),true,(505881/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 115, 11],⟨areaIndex (0,3,9),true,(205541/500000)⟩⟩,
   .regular ⟨.polynomial 35,[118, 116, 3],⟨areaIndex (0,4,9),true,(535851/1000000)⟩⟩, .regular ⟨.polynomial 32,[15, 112, 10],⟨areaIndex (1,2,3),true,(37101/100000)⟩⟩,
   .regular ⟨.polynomial 33,[113, 6, 14],⟨areaIndex (1,3,9),true,(334953/1000000)⟩⟩, .regular ⟨.polynomial 21,[105, 101, 11],⟨areaIndex (2,4,8),true,(414887/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[105, 102, 11],⟨areaIndex (2,5,8),true,(245611/500000)⟩⟩, .regular ⟨.polynomial 36,[99, 97, 13],⟨areaIndex (3,4,7),true,(414887/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[99, 98, 13],⟨areaIndex (3,5,7),true,(447851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[94, 105, 20, 130, 7, 110, 98],⟨areaIndex (3,7,9),true,(140837/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(140837/1000000)⟩, ⟨areaIndex (3,5,7),true,(447851/1000000)⟩, ⟨areaIndex (3,4,7),true,(414887/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(245611/500000)⟩, ⟨areaIndex (2,4,8),true,(414887/1000000)⟩, ⟨areaIndex (1,3,9),true,(334953/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(37101/100000)⟩, ⟨areaIndex (0,4,9),true,(535851/1000000)⟩, ⟨areaIndex (0,3,9),true,(205541/500000)⟩,
   ⟨areaIndex (0,3,5),true,(505881/1000000)⟩, ⟨areaIndex (0,2,3),true,(16031/31250)⟩, ⟨areaIndex (4,7,9),true,(10091/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[93, 101, 14, 128, 10, 113],⟨areaIndex (2,3,8),true,(14851/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[93, 1, 125, 14, 141, 7, 123],⟨areaIndex (1,2,7),true,(27789/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[92, 19, 121, 0, 138, 21, 130],⟨areaIndex (0,7,8),true,(92759/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[91, 109, 57, 1, 8, 114, 102],⟨areaIndex (3,7,9),true,(70647/500000)⟩⟩,
   .regular ⟨.polynomial 26,[135, 1, 110],⟨areaIndex (0,2,8),true,(473729/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 59, 111],⟨areaIndex (1,2,8),true,(71033/200000)⟩⟩,
   .regular ⟨.polynomial 8,[115, 106, 112, 7, 84],⟨areaIndex (2,3,7),true,(139571/1000000)⟩⟩, .regular ⟨.polynomial 37,[128, 131, 9, 142, 126, 14, 99],⟨areaIndex (1,4,7),true,(159503/500000)⟩⟩,
   .regular ⟨.polynomial 11,[118, 85, 114, 129, 12, 127, 98],⟨areaIndex (4,7,8),true,(229459/1000000)⟩⟩, .regular ⟨.polynomial 12,[118, 86, 115, 129, 12, 128, 99],⟨areaIndex (5,7,8),true,(130937/500000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 116, 111, 141, 138, 119, 96],⟨areaIndex (0,5,8),true,(40173/125000)⟩⟩, .regular ⟨.polynomial 15,[150, 117, 130, 6, 148, 10, 99],⟨areaIndex (0,3,7),true,(89239/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(89239/500000)⟩, ⟨areaIndex (0,5,8),true,(40173/125000)⟩, ⟨areaIndex (5,7,8),true,(130937/500000)⟩,
   ⟨areaIndex (4,7,8),true,(229459/1000000)⟩, ⟨areaIndex (1,4,7),true,(159503/500000)⟩, ⟨areaIndex (2,3,7),true,(139571/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(71033/200000)⟩, ⟨areaIndex (0,2,8),true,(473729/1000000)⟩, ⟨areaIndex (3,7,9),true,(70647/500000)⟩,
   ⟨areaIndex (0,7,8),true,(92759/500000)⟩, ⟨areaIndex (1,2,7),true,(27789/200000)⟩, ⟨areaIndex (2,3,8),true,(14851/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[149, 63, 136, 6, 147, 118, 107],⟨areaIndex (1,7,9),true,(12773/125000)⟩⟩, .regular ⟨.polynomial 38,[146, 114, 17, 22, 8, 116, 69],⟨areaIndex (0,4,8),true,(319383/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[128, 110, 117, 119, 89, 10, 70],⟨areaIndex (4,7,9),true,(316/3125)⟩⟩, .regular ⟨.polynomial 17,[146, 3, 8],⟨areaIndex (0,2,3),true,(25663/50000)⟩⟩,
   .regular ⟨.polynomial 19,[144, 5, 117],⟨areaIndex (0,3,5),true,(63423/125000)⟩⟩, .regular ⟨.polynomial 35,[143, 141, 2],⟨areaIndex (0,4,9),true,(536061/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 137, 11],⟨areaIndex (1,2,3),true,(92879/250000)⟩⟩, .regular ⟨.polynomial 33,[138, 6, 15],⟨areaIndex (1,3,9),true,(168239/500000)⟩⟩,
   .regular ⟨.polynomial 21,[130, 126, 11],⟨areaIndex (2,4,8),true,(415459/1000000)⟩⟩, .regular ⟨.polynomial 22,[130, 127, 11],⟨areaIndex (2,5,8),true,(98249/200000)⟩⟩,
   .regular ⟨.polynomial 36,[124, 122, 13],⟨areaIndex (3,4,7),true,(415459/1000000)⟩⟩, .regular ⟨.polynomial 23,[124, 123, 13],⟨areaIndex (3,5,7),true,(223937/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(223937/500000)⟩, ⟨areaIndex (3,4,7),true,(415459/1000000)⟩, ⟨areaIndex (2,5,8),true,(98249/200000)⟩,
   ⟨areaIndex (2,4,8),true,(415459/1000000)⟩, ⟨areaIndex (1,3,9),true,(168239/500000)⟩, ⟨areaIndex (1,2,3),true,(92879/250000)⟩,
   ⟨areaIndex (0,4,9),true,(536061/1000000)⟩, ⟨areaIndex (0,3,5),true,(63423/125000)⟩, ⟨areaIndex (0,2,3),true,(25663/50000)⟩,
   ⟨areaIndex (4,7,9),true,(316/3125)⟩, ⟨areaIndex (0,4,8),true,(319383/1000000)⟩, ⟨areaIndex (1,7,9),true,(12773/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[118, 126, 10, 152, 161, 143, 16],⟨areaIndex (1,7,8),true,(123281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[118, 126, 14, 153, 9, 138],⟨areaIndex (2,3,8),true,(148541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[118, 22, 150, 14, 166, 7, 148],⟨areaIndex (1,2,7),true,(139029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[117, 20, 146, 0, 163, 22, 155],⟨areaIndex (0,7,8),true,(1857/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[116, 134, 3, 1, 8, 139, 127],⟨areaIndex (3,7,9),true,(70799/500000)⟩⟩, .regular ⟨.polynomial 26,[160, 1, 135],⟨areaIndex (0,2,8),true,(473911/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 5, 136],⟨areaIndex (1,2,8),true,(35531/100000)⟩⟩, .regular ⟨.polynomial 8,[140, 131, 137, 7, 109],⟨areaIndex (2,3,7),true,(139577/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[153, 156, 9, 167, 151, 14, 124],⟨areaIndex (1,4,7),true,(79799/250000)⟩⟩, .regular ⟨.polynomial 11,[143, 110, 139, 154, 12, 152, 123],⟨areaIndex (4,7,8),true,(57391/250000)⟩⟩,
   .regular ⟨.polynomial 12,[143, 111, 140, 154, 12, 153, 124],⟨areaIndex (5,7,8),true,(130939/500000)⟩⟩, .regular ⟨.polynomial 13,[18, 141, 136, 166, 163, 144, 121],⟨areaIndex (0,5,8),true,(321961/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(321961/1000000)⟩, ⟨areaIndex (5,7,8),true,(130939/500000)⟩, ⟨areaIndex (4,7,8),true,(57391/250000)⟩,
   ⟨areaIndex (1,4,7),true,(79799/250000)⟩, ⟨areaIndex (2,3,7),true,(139577/1000000)⟩, ⟨areaIndex (1,2,8),true,(35531/100000)⟩,
   ⟨areaIndex (0,2,8),true,(473911/1000000)⟩, ⟨areaIndex (3,7,9),true,(70799/500000)⟩, ⟨areaIndex (0,7,8),true,(1857/10000)⟩,
   ⟨areaIndex (1,2,7),true,(139029/1000000)⟩, ⟨areaIndex (2,3,8),true,(148541/1000000)⟩, ⟨areaIndex (1,7,8),true,(123281/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 15,[175, 142, 155, 6, 173, 10, 124],⟨areaIndex (0,3,7),true,(89261/500000)⟩⟩, .regular ⟨.polynomial 31,[174, 88, 161, 6, 172, 143, 132],⟨areaIndex (1,7,9),true,(51103/500000)⟩⟩,
   .regular ⟨.polynomial 38,[171, 139, 17, 21, 8, 141, 94],⟨areaIndex (0,4,8),true,(320409/1000000)⟩⟩, .regular ⟨.polynomial 34,[153, 135, 142, 144, 114, 10, 95],⟨areaIndex (4,7,9),true,(25291/250000)⟩⟩,
   .regular ⟨.polynomial 17,[171, 3, 8],⟨areaIndex (0,2,3),true,(51331/100000)⟩⟩, .regular ⟨.polynomial 19,[169, 5, 142],⟨areaIndex (0,3,5),true,(507961/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[168, 166, 2],⟨areaIndex (0,4,9),true,(107221/200000)⟩⟩, .regular ⟨.polynomial 32,[16, 162, 11],⟨areaIndex (1,2,3),true,(185803/500000)⟩⟩,
   .regular ⟨.polynomial 33,[163, 6, 15],⟨areaIndex (1,3,9),true,(84201/250000)⟩⟩, .regular ⟨.polynomial 21,[155, 151, 11],⟨areaIndex (2,4,8),true,(103891/250000)⟩⟩,
   .regular ⟨.polynomial 22,[155, 152, 11],⟨areaIndex (2,5,8),true,(491249/1000000)⟩⟩, .regular ⟨.polynomial 36,[149, 147, 13],⟨areaIndex (3,4,7),true,(103891/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(103891/250000)⟩, ⟨areaIndex (2,5,8),true,(491249/1000000)⟩, ⟨areaIndex (2,4,8),true,(103891/250000)⟩,
   ⟨areaIndex (1,3,9),true,(84201/250000)⟩, ⟨areaIndex (1,2,3),true,(185803/500000)⟩, ⟨areaIndex (0,4,9),true,(107221/200000)⟩,
   ⟨areaIndex (0,3,5),true,(507961/1000000)⟩, ⟨areaIndex (0,2,3),true,(51331/100000)⟩, ⟨areaIndex (4,7,9),true,(25291/250000)⟩,
   ⟨areaIndex (0,4,8),true,(320409/1000000)⟩, ⟨areaIndex (1,7,9),true,(51103/500000)⟩, ⟨areaIndex (0,3,7),true,(89261/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[142, 150, 9, 176, 185, 167, 15],⟨areaIndex (1,7,8),true,(15413/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[142, 150, 13, 177, 8, 162],⟨areaIndex (2,3,8),true,(74273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[142, 21, 174, 13, 190, 6, 172],⟨areaIndex (1,2,7),true,(34761/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[141, 19, 170, 0, 187, 21, 179],⟨areaIndex (0,7,8),true,(37147/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[140, 158, 3, 1, 7, 163, 151],⟨areaIndex (3,7,9),true,(141663/1000000)⟩⟩, .regular ⟨.polynomial 26,[184, 1, 159],⟨areaIndex (0,2,8),true,(236973/500000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 173, 22],⟨areaIndex (1,2,3),true,(371621/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 6, 161],⟨areaIndex (1,2,8),true,(88837/250000)⟩⟩,
   .regular ⟨.polynomial 37,[177, 180, 8, 191, 175, 13, 148],⟨areaIndex (1,4,7),true,(4988/15625)⟩⟩, .regular ⟨.polynomial 11,[167, 134, 163, 178, 11, 176, 147],⟨areaIndex (4,7,8),true,(229583/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[167, 135, 164, 178, 11, 177, 148],⟨areaIndex (5,7,8),true,(261879/1000000)⟩⟩, .regular ⟨.polynomial 13,[17, 165, 160, 190, 187, 168, 145],⟨areaIndex (0,5,8),true,(161091/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(161091/500000)⟩, ⟨areaIndex (5,7,8),true,(261879/1000000)⟩, ⟨areaIndex (4,7,8),true,(229583/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(4988/15625)⟩, ⟨areaIndex (1,2,8),true,(88837/250000)⟩, ⟨areaIndex (1,2,3),true,(371621/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(236973/500000)⟩, ⟨areaIndex (3,7,9),true,(141663/1000000)⟩, ⟨areaIndex (0,7,8),true,(37147/200000)⟩,
   ⟨areaIndex (1,2,7),true,(34761/250000)⟩, ⟨areaIndex (2,3,8),true,(74273/500000)⟩, ⟨areaIndex (1,7,8),true,(15413/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 15,[199, 166, 179, 6, 197, 10, 148],⟨areaIndex (0,3,7),true,(17853/100000)⟩⟩, .regular ⟨.polynomial 31,[198, 112, 185, 5, 196, 167, 156],⟨areaIndex (1,7,9),true,(102211/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[195, 163, 16, 20, 8, 165, 118],⟨areaIndex (0,4,8),true,(10023/31250)⟩⟩, .regular ⟨.polynomial 34,[177, 159, 166, 168, 138, 10, 119],⟨areaIndex (4,7,9),true,(50587/500000)⟩⟩,
   .regular ⟨.polynomial 17,[195, 3, 32],⟨areaIndex (0,2,3),true,(256659/500000)⟩⟩, .regular ⟨.polynomial 19,[193, 5, 166],⟨areaIndex (0,3,5),true,(254091/500000)⟩⟩,
   .regular ⟨.polynomial 35,[192, 190, 2],⟨areaIndex (0,4,9),true,(107223/200000)⟩⟩, .regular ⟨.polynomial 33,[186, 5, 14],⟨areaIndex (1,3,9),true,(168437/500000)⟩⟩,
   .regular ⟨.polynomial 21,[178, 174, 10],⟨areaIndex (2,4,8),true,(415583/1000000)⟩⟩, .regular ⟨.polynomial 36,[171, 169, 11],⟨areaIndex (3,4,7),true,(415583/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[171, 170, 11],⟨areaIndex (3,5,7),true,(447879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[165, 173, 8, 199, 208, 190, 14],⟨areaIndex (1,7,8),true,(30827/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(30827/250000)⟩, ⟨areaIndex (3,5,7),true,(447879/1000000)⟩, ⟨areaIndex (3,4,7),true,(415583/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(415583/1000000)⟩, ⟨areaIndex (1,3,9),true,(168437/500000)⟩, ⟨areaIndex (0,4,9),true,(107223/200000)⟩,
   ⟨areaIndex (0,3,5),true,(254091/500000)⟩, ⟨areaIndex (0,2,3),true,(256659/500000)⟩, ⟨areaIndex (4,7,9),true,(50587/500000)⟩,
   ⟨areaIndex (0,4,8),true,(10023/31250)⟩, ⟨areaIndex (1,7,9),true,(102211/1000000)⟩, ⟨areaIndex (0,3,7),true,(17853/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[165, 173, 12, 200, 7, 185],⟨areaIndex (2,3,8),true,(148547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[165, 20, 197, 12, 213, 18, 195],⟨areaIndex (1,2,7),true,(69523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[164, 42, 193, 0, 210, 20, 202],⟨areaIndex (0,7,8),true,(185741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[163, 181, 3, 1, 7, 186, 174],⟨areaIndex (3,7,9),true,(141677/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[207, 1, 182],⟨areaIndex (0,2,8),true,(14811/31250)⟩⟩, .regular ⟨.polynomial 27,[3, 5, 183],⟨areaIndex (1,2,8),true,(177677/500000)⟩⟩,
   .regular ⟨.polynomial 8,[187, 178, 184, 7, 156],⟨areaIndex (2,3,7),true,(69789/500000)⟩⟩, .regular ⟨.polynomial 37,[200, 203, 9, 214, 198, 12, 171],⟨areaIndex (1,4,7),true,(319239/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[219, 186, 199, 3, 217, 7, 168],⟨areaIndex (0,3,7),true,(178531/1000000)⟩⟩, .regular ⟨.polynomial 31,[218, 132, 205, 3, 216, 187, 176],⟨areaIndex (1,7,9),true,(25553/250000)⟩⟩,
   .regular ⟨.polynomial 38,[215, 183, 13, 16, 5, 185, 138],⟨areaIndex (0,4,8),true,(20053/62500)⟩⟩, .regular ⟨.polynomial 32,[9, 202, 4],⟨areaIndex (1,2,3),true,(46453/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(46453/125000)⟩, ⟨areaIndex (0,4,8),true,(20053/62500)⟩, ⟨areaIndex (1,7,9),true,(25553/250000)⟩,
   ⟨areaIndex (0,3,7),true,(178531/1000000)⟩, ⟨areaIndex (1,4,7),true,(319239/1000000)⟩, ⟨areaIndex (2,3,7),true,(69789/500000)⟩,
   ⟨areaIndex (1,2,8),true,(177677/500000)⟩, ⟨areaIndex (0,2,8),true,(14811/31250)⟩, ⟨areaIndex (3,7,9),true,(141677/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(185741/1000000)⟩, ⟨areaIndex (1,2,7),true,(69523/500000)⟩, ⟨areaIndex (2,3,8),true,(148547/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[203, 2, 8],⟨areaIndex (1,3,9),true,(336889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[179, 187, 2, 213, 222, 204, 5],⟨areaIndex (1,7,8),true,(123309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[178, 10, 210, 5, 226, 2, 208],⟨areaIndex (1,2,7),true,(139047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[175, 193, 1, 0, 2, 198, 186],⟨areaIndex (3,7,9),true,(1771/12500)⟩⟩,
   .regular ⟨.polynomial 27,[1, 2, 194],⟨areaIndex (1,2,8),true,(88839/250000)⟩⟩, .regular ⟨.polynomial 31,[226, 140, 213, 0, 224, 195, 184],⟨areaIndex (1,7,9),true,(102213/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[209, 0, 2],⟨areaIndex (1,3,9),true,(336893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[179, 197, 5, 4, 0, 202, 190],⟨areaIndex (3,7,9),true,(141681/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[211, 2, 0],⟨areaIndex (1,3,9),true,(168447/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(168447/500000)⟩, ⟨areaIndex (3,7,9),true,(141681/1000000)⟩, ⟨areaIndex (1,3,9),true,(336893/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(102213/1000000)⟩, ⟨areaIndex (1,2,8),true,(88839/250000)⟩, ⟨areaIndex (3,7,9),true,(1771/12500)⟩,
   ⟨areaIndex (1,2,7),true,(139047/1000000)⟩, ⟨areaIndex (1,7,8),true,(123309/1000000)⟩, ⟨areaIndex (1,3,9),true,(336889/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(55883/100000)⟩, ⟨areaIndex (1,2,8),true,(88839/250000)⟩,
   ⟨areaIndex (1,2,9),true,(188011814567/2000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(168447/500000)⟩,
   ⟨areaIndex (1,7,8),true,(123309/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state14.contains) = true := by decide +kernel
  intro e he
  exact hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhlStage1
