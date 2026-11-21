module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhlStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((63829/500000),(697543/2000000)), ((1678/15625),(284933/1000000)), ((256007/500000),(673943/1000000)), ((86199/125000),(907/1000)), ((1678/15625),(284933/1000000)), ((86199/125000),(993631/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((270039/500000),(726869/1000000)), ((335539/1000000),(525277/1000000)), ((20689/40000),(26121/31250)), ((155307/250000),(273/320)), ((199419/250000),(1)), ((680741/2000000),(557779/1000000))]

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
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(34553962893/62500000000)⟩, ⟨areaIndex (2,3,7),false,(292685797789/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(427489077/500000000)⟩,
   ⟨areaIndex (1,3,4),false,(13947/15625)⟩, ⟨areaIndex (1,2,8),false,(154668423/320000000)⟩, ⟨areaIndex (1,2,4),false,(566551/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(513861757/1000000000)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩, ⟨areaIndex (0,3,5),false,(865973/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(6343709249/7812500000)⟩, ⟨areaIndex (0,2,8),false,(1262867684197/2000000000000)⟩, ⟨areaIndex (0,2,4),false,(31214138071/50000000000)⟩,
   ⟨areaIndex (0,2,3),false,(1449971379951/2000000000000)⟩, ⟨areaIndex (0,1,2),false,(395193684193/2000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(125886241127/400000000000)⟩, ⟨areaIndex (2,5,7),true,(46560873231/500000000000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(271552084727/1000000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(715067/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(14102470649/80000000000)⟩, ⟨areaIndex (0,4,7),true,(602843888383/2000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(984341557619/2000000000000)⟩, ⟨areaIndex (0,2,9),true,(210741500783/1000000000000)⟩,
   ⟨areaIndex (0,2,7),true,(87691629829/500000000000)⟩, ⟨areaIndex (0,2,5),true,(174504867487/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(370893378127/1000000000000)⟩,
   ⟨areaIndex (0,1,9),true,(15584167951/125000000000)⟩, ⟨areaIndex (0,1,8),true,(11903337849/100000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(1678/15625)⟩, ⟨areaIndex (0,1,3),true,(1468790751/7812500000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (34553962893/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true false
      [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3])] (292685797789/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (427489077/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (13947/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (154668423/320000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (566551/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (513861757/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[0])] (865973/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (6343709249/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (1262867684197/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (31214138071/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (1449971379951/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (395193684193/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (125886241127/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false true
      [((-1),[2, 9]), ((-1),[5, 8]), ((1),[2, 5])] (46560873231/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (271552084727/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (715067/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (14102470649/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (602843888383/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (984341557619/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (210741500783/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (87691629829/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (174504867487/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (370893378127/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (15584167951/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (11903337849/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (1678/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (1468790751/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,8) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,3,4) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 9 1 2 3 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 0 2 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 2 4 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 7 0 3 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 0 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 7 1 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 8 0 1 3 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 8 1 3 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,2,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,3,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,3,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,4,7,8)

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

def relation26 : Relation := .fan (1,3,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 0 9 1 3 4 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 4 0 3 5 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 3 7 0 1 2 4

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 9 2 3 4 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,1,2,5)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,4,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 3 5 0 2 4 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 1 3 2 7 8 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (0,3,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (0,8,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,2,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[48, 41, 24],⟨areaIndex (0,2,8),true,(361383/1000000)⟩⟩, .regular ⟨.polynomial 1,[46, 43, 20],⟨areaIndex (0,3,5),true,(9057/25000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 42, 17],⟨areaIndex (0,4,9),true,(487421/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 38, 23],⟨areaIndex (1,4,8),false,(44163/62500)⟩⟩,
   .regular ⟨.polynomial 4,[6, 34, 24],⟨areaIndex (2,4,8),false,(668979/1000000)⟩⟩, .regular ⟨.polynomial 5,[36, 29, 35, 33, 0],⟨areaIndex (2,3,7),true,(109407/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 26, 51, 43, 15],⟨areaIndex (1,3,8),true,(103431/1000000)⟩⟩, .regular ⟨.polynomial 7,[38, 25, 1, 27, 7],⟨areaIndex (2,3,8),true,(27029/200000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 29, 52, 39, 17],⟨areaIndex (2,4,5),true,(24393/200000)⟩⟩, .regular ⟨.polynomial 9,[48, 49, 3, 60, 45, 56, 16],⟨areaIndex (1,2,7),true,(26113/250000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 3, 34, 66, 9, 46, 16],⟨areaIndex (0,7,8),true,(134731/1000000)⟩⟩, .regular ⟨.polynomial 11,[39, 4, 35, 48, 38, 47, 17],⟨areaIndex (4,7,8),true,(198627/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(198627/1000000)⟩, ⟨areaIndex (0,7,8),true,(134731/1000000)⟩, ⟨areaIndex (1,2,7),true,(26113/250000)⟩,
   ⟨areaIndex (2,4,5),true,(24393/200000)⟩, ⟨areaIndex (2,3,8),true,(27029/200000)⟩, ⟨areaIndex (1,3,8),true,(103431/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(109407/1000000)⟩, ⟨areaIndex (2,4,8),false,(668979/1000000)⟩, ⟨areaIndex (1,4,8),false,(44163/62500)⟩,
   ⟨areaIndex (0,4,9),true,(487421/1000000)⟩, ⟨areaIndex (0,3,5),true,(9057/25000)⟩, ⟨areaIndex (0,2,8),true,(361383/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[58, 36, 32, 60, 57, 40, 13],⟨areaIndex (0,4,8),true,(241663/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 37, 32, 61, 58, 39, 14],⟨areaIndex (0,5,8),true,(200429/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 38, 34, 4, 7, 42, 15],⟨areaIndex (1,4,8),true,(18329/62500)⟩⟩, .regular ⟨.polynomial 14,[52, 39, 35, 5, 8, 43, 11],⟨areaIndex (2,3,7),true,(121473/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[72, 40, 52, 15, 69, 8, 20],⟨areaIndex (0,3,7),true,(2058/15625)⟩⟩, .regular ⟨.polynomial 16,[53, 39, 49, 9, 51, 41, 21],⟨areaIndex (3,7,9),true,(4879/50000)⟩⟩,
   .regular ⟨.polynomial 17,[66, 7, 42],⟨areaIndex (0,2,8),true,(201557/500000)⟩⟩, .regular ⟨.polynomial 18,[64, 5, 38],⟨areaIndex (0,3,5),true,(386429/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 60, 2],⟨areaIndex (0,3,9),true,(80573/250000)⟩⟩, .regular ⟨.polynomial 20,[11, 57, 5],⟨areaIndex (1,2,3),true,(12757/40000)⟩⟩,
   .regular ⟨.polynomial 21,[58, 54, 4],⟨areaIndex (1,3,9),true,(14179/50000)⟩⟩, .regular ⟨.polynomial 22,[51, 47, 11],⟨areaIndex (2,4,8),true,(384627/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(384627/1000000)⟩, ⟨areaIndex (1,3,9),true,(14179/50000)⟩, ⟨areaIndex (1,2,3),true,(12757/40000)⟩,
   ⟨areaIndex (0,3,9),true,(80573/250000)⟩, ⟨areaIndex (0,3,5),true,(386429/1000000)⟩, ⟨areaIndex (0,2,8),true,(201557/500000)⟩,
   ⟨areaIndex (3,7,9),true,(4879/50000)⟩, ⟨areaIndex (0,3,7),true,(2058/15625)⟩, ⟨areaIndex (2,3,7),true,(121473/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(18329/62500)⟩, ⟨areaIndex (0,5,8),true,(200429/1000000)⟩, ⟨areaIndex (0,4,8),true,(241663/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[44, 42, 12],⟨areaIndex (3,4,7),true,(384627/1000000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(12757/40000)⟩⟩,
   .regular ⟨.polynomial 25,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[37, 51, 16, 75, 6, 56, 44],⟨areaIndex (3,7,9),true,(126771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[37, 48, 15, 73, 83, 31],⟨areaIndex (1,4,8),false,(675843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[38, 49, 16, 74, 79, 31],⟨areaIndex (2,4,8),false,(616653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[38, 49, 16, 75, 83, 66, 63],⟨areaIndex (1,7,8),true,(4487/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[39, 50, 17, 76, 78, 60, 56],⟨areaIndex (2,8,9),true,(25891/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[39, 4, 72, 15, 89, 10, 70],⟨areaIndex (1,2,7),true,(813/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[39, 17, 69, 0, 85, 14, 78],⟨areaIndex (0,7,8),true,(155279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[38, 58, 3, 1, 11, 63, 51],⟨areaIndex (3,7,9),true,(129669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[38, 55, 20, 28, 92, 47, 46],⟨areaIndex (0,2,8),false,(157023/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(157023/250000)⟩, ⟨areaIndex (3,7,9),true,(129669/1000000)⟩, ⟨areaIndex (0,7,8),true,(155279/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(813/6250)⟩, ⟨areaIndex (2,8,9),true,(25891/200000)⟩, ⟨areaIndex (1,7,8),true,(4487/40000)⟩,
   ⟨areaIndex (2,4,8),false,(616653/1000000)⟩, ⟨areaIndex (1,4,8),false,(675843/1000000)⟩, ⟨areaIndex (3,7,9),true,(126771/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(12757/40000)⟩, ⟨areaIndex (3,4,7),true,(384627/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[38, 11, 64, 20, 93, 92, 91],⟨areaIndex (0,1,7),true,(52689/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[39, 57, 13, 29, 94, 93, 92],⟨areaIndex (0,1,8),true,(69007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[40, 58, 14, 30, 88, 84],⟨areaIndex (0,4,8),true,(52351/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[41, 59, 15, 31, 88, 19, 83],⟨areaIndex (0,5,8),true,(233869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[42, 60, 16, 32, 46, 45],⟨areaIndex (1,2,8),false,(240611/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[11, 29, 65, 69, 72, 33],⟨areaIndex (2,3,7),true,(62523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[42, 30, 60, 62, 73, 0],⟨areaIndex (2,3,8),true,(5511/40000)⟩⟩, .regular ⟨.polynomial 0,[91, 9, 67],⟨areaIndex (0,2,8),true,(211831/500000)⟩⟩,
   .regular ⟨.polynomial 1,[89, 4, 63],⟨areaIndex (0,3,5),true,(419869/1000000)⟩⟩, .regular ⟨.polynomial 26,[81, 77, 10],⟨areaIndex (1,3,9),true,(315669/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[77, 70, 3, 74, 16],⟨areaIndex (2,3,7),true,(125443/1000000)⟩⟩, .regular ⟨.polynomial 7,[78, 65, 0, 67, 47],⟨areaIndex (2,3,8),true,(68921/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(68921/500000)⟩, ⟨areaIndex (2,3,7),true,(125443/1000000)⟩, ⟨areaIndex (1,3,9),true,(315669/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(419869/1000000)⟩, ⟨areaIndex (0,2,8),true,(211831/500000)⟩, ⟨areaIndex (2,3,8),true,(5511/40000)⟩,
   ⟨areaIndex (2,3,7),true,(62523/500000)⟩, ⟨areaIndex (1,2,8),false,(240611/500000)⟩, ⟨areaIndex (0,5,8),true,(233869/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(52351/200000)⟩, ⟨areaIndex (0,1,8),true,(69007/500000)⟩, ⟨areaIndex (0,1,7),true,(52689/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[85, 88, 23, 99, 84, 45, 55],⟨areaIndex (1,4,7),true,(28199/100000)⟩⟩, .regular ⟨.polynomial 11,[77, 42, 73, 86, 25, 85, 55],⟨areaIndex (4,7,8),true,(13609/62500)⟩⟩,
   .regular ⟨.polynomial 28,[5, 26, 69, 100, 95, 41, 52],⟨areaIndex (0,5,8),true,(3789/15625)⟩⟩, .regular ⟨.polynomial 14,[88, 75, 71, 18, 44, 79, 22],⟨areaIndex (2,3,7),true,(130529/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[109, 27, 102, 88, 107, 0, 57],⟨areaIndex (0,3,7),true,(148761/1000000)⟩⟩, .regular ⟨.polynomial 30,[84, 67, 74, 76, 44, 18, 26],⟨areaIndex (4,7,9),true,(24533/250000)⟩⟩,
   .regular ⟨.polynomial 31,[67, 108, 28],⟨areaIndex (0,2,5),true,(26791/125000)⟩⟩, .regular ⟨.polynomial 18,[100, 4, 74],⟨areaIndex (0,3,5),true,(26781/62500)⟩⟩,
   .regular ⟨.polynomial 19,[3, 96, 21],⟨areaIndex (0,3,9),true,(37143/100000)⟩⟩, .regular ⟨.polynomial 32,[100, 97, 3],⟨areaIndex (0,4,9),true,(492553/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[25, 94, 6],⟨areaIndex (1,2,3),true,(353609/1000000)⟩⟩, .regular ⟨.polynomial 22,[87, 83, 9],⟨areaIndex (2,4,8),true,(12617/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(12617/31250)⟩, ⟨areaIndex (1,2,3),true,(353609/1000000)⟩, ⟨areaIndex (0,4,9),true,(492553/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(37143/100000)⟩, ⟨areaIndex (0,3,5),true,(26781/62500)⟩, ⟨areaIndex (0,2,5),true,(26791/125000)⟩,
   ⟨areaIndex (4,7,9),true,(24533/250000)⟩, ⟨areaIndex (0,3,7),true,(148761/1000000)⟩, ⟨areaIndex (2,3,7),true,(130529/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(3789/15625)⟩, ⟨areaIndex (4,7,8),true,(13609/62500)⟩, ⟨areaIndex (1,4,7),true,(28199/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 23,[80, 78, 10],⟨areaIndex (3,4,7),true,(12617/31250)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(353609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[26, 86, 28, 110, 5, 91, 79],⟨areaIndex (3,7,9),true,(67113/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[72, 83, 24, 108, 26, 99, 14],⟨areaIndex (1,7,8),true,(116063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[71, 1, 104, 11, 121, 5, 102],⟨areaIndex (1,2,7),true,(135773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[71, 13, 101, 0, 27, 21, 110],⟨areaIndex (0,7,8),true,(82139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[25, 90, 2, 1, 20, 95, 83],⟨areaIndex (3,7,9),true,(4251/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[69, 6, 95, 15, 124, 123, 122],⟨areaIndex (0,1,7),true,(105531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[70, 88, 8, 20, 125, 124, 123],⟨areaIndex (0,1,8),true,(17523/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[71, 89, 9, 21, 14, 13, 113],⟨areaIndex (0,5,8),true,(264627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[72, 90, 10, 22, 76, 75],⟨areaIndex (1,2,8),false,(120011/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[71, 21, 89, 91, 102, 19],⟨areaIndex (2,3,8),true,(69349/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(69349/500000)⟩, ⟨areaIndex (1,2,8),false,(120011/250000)⟩, ⟨areaIndex (0,5,8),true,(264627/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(17523/125000)⟩, ⟨areaIndex (0,1,7),true,(105531/1000000)⟩, ⟨areaIndex (3,7,9),true,(4251/31250)⟩,
   ⟨areaIndex (0,7,8),true,(82139/500000)⟩, ⟨areaIndex (1,2,7),true,(135773/1000000)⟩, ⟨areaIndex (1,7,8),true,(116063/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(67113/500000)⟩, ⟨areaIndex (1,2,5),true,(353609/1000000)⟩, ⟨areaIndex (3,4,7),true,(12617/31250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 0,[120, 6, 96],⟨areaIndex (0,2,8),true,(432661/1000000)⟩⟩, .regular ⟨.polynomial 1,[118, 3, 92],⟨areaIndex (0,3,5),true,(450627/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[110, 106, 7],⟨areaIndex (1,3,9),true,(20127/62500)⟩⟩, .regular ⟨.polynomial 27,[112, 115, 14, 126, 111, 17, 82],⟨areaIndex (1,4,7),true,(287039/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[104, 69, 100, 113, 16, 112, 82],⟨areaIndex (4,7,8),true,(55301/250000)⟩⟩, .regular ⟨.polynomial 28,[3, 17, 96, 127, 122, 68, 79],⟨areaIndex (0,5,8),true,(33301/125000)⟩⟩,
   .regular ⟨.polynomial 14,[115, 102, 98, 13, 71, 106, 49],⟨areaIndex (2,3,7),true,(131313/1000000)⟩⟩, .regular ⟨.polynomial 33,[129, 98, 19, 5, 6, 100, 52],⟨areaIndex (0,4,8),true,(141493/500000)⟩⟩,
   .regular ⟨.polynomial 29,[137, 19, 130, 116, 135, 1, 85],⟨areaIndex (0,3,7),true,(9503/62500)⟩⟩, .regular ⟨.polynomial 30,[112, 95, 102, 104, 72, 14, 54],⟨areaIndex (4,7,9),true,(24747/250000)⟩⟩,
   .regular ⟨.polynomial 31,[95, 136, 20],⟨areaIndex (0,2,5),true,(62253/250000)⟩⟩, .regular ⟨.polynomial 18,[128, 5, 102],⟨areaIndex (0,3,5),true,(56551/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(56551/125000)⟩, ⟨areaIndex (0,2,5),true,(62253/250000)⟩, ⟨areaIndex (4,7,9),true,(24747/250000)⟩,
   ⟨areaIndex (0,3,7),true,(9503/62500)⟩, ⟨areaIndex (0,4,8),true,(141493/500000)⟩, ⟨areaIndex (2,3,7),true,(131313/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(33301/125000)⟩, ⟨areaIndex (4,7,8),true,(55301/250000)⟩, ⟨areaIndex (1,4,7),true,(287039/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(20127/62500)⟩, ⟨areaIndex (0,3,5),true,(450627/1000000)⟩, ⟨areaIndex (0,2,8),true,(432661/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 32,[127, 124, 2],⟨areaIndex (0,4,9),true,(493409/1000000)⟩⟩, .regular ⟨.polynomial 20,[20, 121, 6],⟨areaIndex (1,2,3),true,(180043/500000)⟩⟩,
   .regular ⟨.polynomial 22,[114, 110, 9],⟨areaIndex (2,4,8),true,(101801/250000)⟩⟩, .regular ⟨.polynomial 23,[107, 105, 10],⟨areaIndex (3,4,7),true,(101801/250000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(180043/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[98, 109, 9, 134, 21, 125, 13],⟨areaIndex (1,7,8),true,(116659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[97, 23, 130, 9, 147, 4, 128],⟨areaIndex (1,2,7),true,(34209/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[97, 12, 127, 0, 22, 18, 136],⟨areaIndex (0,7,8),true,(16653/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[21, 116, 2, 1, 17, 121, 109],⟨areaIndex (3,7,9),true,(13737/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[95, 5, 121, 14, 150, 149, 148],⟨areaIndex (0,1,7),true,(13193/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[96, 114, 7, 22, 151, 150, 149],⟨areaIndex (0,1,8),true,(140583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[97, 115, 8, 23, 12, 11, 139],⟨areaIndex (0,5,8),true,(140573/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(140573/500000)⟩, ⟨areaIndex (0,1,8),true,(140583/1000000)⟩, ⟨areaIndex (0,1,7),true,(13193/125000)⟩,
   ⟨areaIndex (3,7,9),true,(13737/100000)⟩, ⟨areaIndex (0,7,8),true,(16653/100000)⟩, ⟨areaIndex (1,2,7),true,(34209/250000)⟩,
   ⟨areaIndex (1,7,8),true,(116659/1000000)⟩, ⟨areaIndex (1,2,5),true,(180043/500000)⟩, ⟨areaIndex (3,4,7),true,(101801/250000)⟩,
   ⟨areaIndex (2,4,8),true,(101801/250000)⟩, ⟨areaIndex (1,2,3),true,(180043/500000)⟩, ⟨areaIndex (0,4,9),true,(493409/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[98, 116, 9, 24, 102, 101],⟨areaIndex (1,2,8),false,(479831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[97, 20, 115, 117, 128, 18],⟨areaIndex (2,3,8),true,(13883/100000)⟩⟩,
   .regular ⟨.polynomial 0,[146, 6, 122],⟨areaIndex (0,2,8),true,(434913/1000000)⟩⟩, .regular ⟨.polynomial 1,[144, 3, 118],⟨areaIndex (0,3,5),true,(233573/500000)⟩⟩,
   .regular ⟨.polynomial 26,[136, 132, 7],⟨areaIndex (1,3,9),true,(32337/100000)⟩⟩, .regular ⟨.polynomial 27,[138, 141, 13, 152, 137, 16, 108],⟨areaIndex (1,4,7),true,(14397/50000)⟩⟩,
   .regular ⟨.polynomial 11,[130, 95, 126, 139, 15, 138, 108],⟨areaIndex (4,7,8),true,(22183/100000)⟩⟩, .regular ⟨.polynomial 14,[140, 127, 123, 12, 96, 131, 74],⟨areaIndex (2,3,7),true,(131459/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[154, 123, 17, 4, 5, 125, 77],⟨areaIndex (0,4,8),true,(4568/15625)⟩⟩, .regular ⟨.polynomial 29,[162, 17, 155, 141, 160, 1, 110],⟨areaIndex (0,3,7),true,(38161/250000)⟩⟩,
   .regular ⟨.polynomial 30,[137, 120, 127, 129, 97, 13, 79],⟨areaIndex (4,7,9),true,(99167/1000000)⟩⟩, .regular ⟨.polynomial 31,[120, 161, 18],⟨areaIndex (0,2,5),true,(255489/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(255489/1000000)⟩, ⟨areaIndex (4,7,9),true,(99167/1000000)⟩, ⟨areaIndex (0,3,7),true,(38161/250000)⟩,
   ⟨areaIndex (0,4,8),true,(4568/15625)⟩, ⟨areaIndex (2,3,7),true,(131459/1000000)⟩, ⟨areaIndex (4,7,8),true,(22183/100000)⟩,
   ⟨areaIndex (1,4,7),true,(14397/50000)⟩, ⟨areaIndex (1,3,9),true,(32337/100000)⟩, ⟨areaIndex (0,3,5),true,(233573/500000)⟩,
   ⟨areaIndex (0,2,8),true,(434913/1000000)⟩, ⟨areaIndex (2,3,8),true,(13883/100000)⟩, ⟨areaIndex (1,2,8),false,(479831/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[151, 148, 1],⟨areaIndex (0,4,9),true,(123397/250000)⟩⟩, .regular ⟨.polynomial 20,[18, 145, 5],⟨areaIndex (1,2,3),true,(72259/200000)⟩⟩,
   .regular ⟨.polynomial 22,[138, 134, 7],⟨areaIndex (2,4,8),true,(40783/100000)⟩⟩, .regular ⟨.polynomial 23,[131, 129, 8],⟨areaIndex (3,4,7),true,(40783/100000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(72259/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[122, 133, 8, 158, 19, 149, 11],⟨areaIndex (1,7,8),true,(116763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[121, 21, 154, 8, 171, 4, 152],⟨areaIndex (1,2,7),true,(68517/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[121, 11, 151, 0, 20, 16, 160],⟨areaIndex (0,7,8),true,(167053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[19, 140, 2, 1, 15, 145, 133],⟨areaIndex (3,7,9),true,(137649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[119, 5, 145, 13, 174, 173, 172],⟨areaIndex (0,1,7),true,(105547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[120, 138, 7, 20, 175, 174, 173],⟨areaIndex (0,1,8),true,(28131/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[121, 139, 8, 21, 11, 19, 163],⟨areaIndex (0,5,8),true,(36143/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(36143/125000)⟩, ⟨areaIndex (0,1,8),true,(28131/200000)⟩, ⟨areaIndex (0,1,7),true,(105547/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(137649/1000000)⟩, ⟨areaIndex (0,7,8),true,(167053/1000000)⟩, ⟨areaIndex (1,2,7),true,(68517/500000)⟩,
   ⟨areaIndex (1,7,8),true,(116763/1000000)⟩, ⟨areaIndex (1,2,5),true,(72259/200000)⟩, ⟨areaIndex (3,4,7),true,(40783/100000)⟩,
   ⟨areaIndex (2,4,8),true,(40783/100000)⟩, ⟨areaIndex (1,2,3),true,(72259/200000)⟩, ⟨areaIndex (0,4,9),true,(123397/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[122, 140, 9, 22, 126, 125],⟨areaIndex (1,2,8),false,(29987/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[121, 18, 139, 141, 152, 17],⟨areaIndex (2,3,8),true,(69427/500000)⟩⟩,
   .regular ⟨.polynomial 0,[170, 6, 146],⟨areaIndex (0,2,8),true,(108859/250000)⟩⟩, .regular ⟨.polynomial 1,[168, 3, 142],⟨areaIndex (0,3,5),true,(59393/125000)⟩⟩,
   .regular ⟨.polynomial 26,[160, 156, 7],⟨areaIndex (1,3,9),true,(323649/1000000)⟩⟩, .regular ⟨.polynomial 27,[162, 165, 13, 176, 161, 16, 132],⟨areaIndex (1,4,7),true,(288107/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[154, 119, 150, 163, 15, 162, 132],⟨areaIndex (4,7,8),true,(221943/1000000)⟩⟩, .regular ⟨.polynomial 14,[164, 151, 147, 12, 120, 155, 98],⟨areaIndex (2,3,7),true,(65743/500000)⟩⟩,
   .regular ⟨.polynomial 33,[178, 147, 17, 4, 5, 149, 101],⟨areaIndex (0,4,8),true,(74081/250000)⟩⟩, .regular ⟨.polynomial 29,[186, 17, 179, 165, 184, 1, 134],⟨areaIndex (0,3,7),true,(9547/62500)⟩⟩,
   .regular ⟨.polynomial 30,[161, 144, 151, 153, 121, 13, 103],⟨areaIndex (4,7,9),true,(19841/200000)⟩⟩, .regular ⟨.polynomial 31,[144, 185, 18],⟨areaIndex (0,2,5),true,(128349/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(128349/500000)⟩, ⟨areaIndex (4,7,9),true,(19841/200000)⟩, ⟨areaIndex (0,3,7),true,(9547/62500)⟩,
   ⟨areaIndex (0,4,8),true,(74081/250000)⟩, ⟨areaIndex (2,3,7),true,(65743/500000)⟩, ⟨areaIndex (4,7,8),true,(221943/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(288107/1000000)⟩, ⟨areaIndex (1,3,9),true,(323649/1000000)⟩, ⟨areaIndex (0,3,5),true,(59393/125000)⟩,
   ⟨areaIndex (0,2,8),true,(108859/250000)⟩, ⟨areaIndex (2,3,8),true,(69427/500000)⟩, ⟨areaIndex (1,2,8),false,(29987/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 32,[175, 172, 1],⟨areaIndex (0,4,9),true,(246813/500000)⟩⟩, .regular ⟨.polynomial 20,[18, 169, 5],⟨areaIndex (1,2,3),true,(4519/12500)⟩⟩,
   .regular ⟨.polynomial 22,[162, 158, 7],⟨areaIndex (2,4,8),true,(407943/1000000)⟩⟩, .regular ⟨.polynomial 23,[155, 153, 8],⟨areaIndex (3,4,7),true,(407943/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(4519/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[146, 157, 8, 182, 19, 173, 11],⟨areaIndex (1,7,8),true,(116783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[145, 21, 178, 8, 195, 4, 176],⟨areaIndex (1,2,7),true,(137071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[145, 11, 175, 0, 20, 16, 184],⟨areaIndex (0,7,8),true,(2612/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[19, 164, 2, 1, 15, 169, 157],⟨areaIndex (3,7,9),true,(137707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[143, 161, 6, 19, 198, 197, 196],⟨areaIndex (0,1,8),true,(35167/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[144, 162, 7, 20, 10, 18, 186],⟨areaIndex (0,5,8),true,(293141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[145, 163, 8, 21, 149, 148],⟨areaIndex (1,2,8),false,(95957/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(95957/200000)⟩, ⟨areaIndex (0,5,8),true,(293141/1000000)⟩, ⟨areaIndex (0,1,8),true,(35167/250000)⟩,
   ⟨areaIndex (3,7,9),true,(137707/1000000)⟩, ⟨areaIndex (0,7,8),true,(2612/15625)⟩, ⟨areaIndex (1,2,7),true,(137071/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(116783/1000000)⟩, ⟨areaIndex (1,2,5),true,(4519/12500)⟩, ⟨areaIndex (3,4,7),true,(407943/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(407943/1000000)⟩, ⟨areaIndex (1,2,3),true,(4519/12500)⟩, ⟨areaIndex (0,4,9),true,(246813/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[144, 17, 162, 164, 175, 16],⟨areaIndex (2,3,8),true,(138859/1000000)⟩⟩, .regular ⟨.polynomial 0,[193, 5, 169],⟨areaIndex (0,2,8),true,(435551/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[191, 3, 165],⟨areaIndex (0,3,5),true,(479141/1000000)⟩⟩, .regular ⟨.polynomial 26,[183, 179, 6],⟨areaIndex (1,3,9),true,(323707/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[185, 188, 12, 199, 184, 15, 155],⟨areaIndex (1,4,7),true,(288139/1000000)⟩⟩, .regular ⟨.polynomial 11,[177, 142, 173, 186, 14, 185, 155],⟨areaIndex (4,7,8),true,(55491/250000)⟩⟩,
   .regular ⟨.polynomial 14,[187, 174, 170, 11, 143, 178, 121],⟨areaIndex (2,3,7),true,(131491/1000000)⟩⟩, .regular ⟨.polynomial 33,[201, 170, 16, 4, 5, 172, 124],⟨areaIndex (0,4,8),true,(298193/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[209, 16, 202, 188, 207, 1, 157],⟨areaIndex (0,3,7),true,(152771/1000000)⟩⟩, .regular ⟨.polynomial 30,[184, 167, 174, 176, 144, 12, 126],⟨areaIndex (4,7,9),true,(99213/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[167, 208, 17],⟨areaIndex (0,2,5),true,(256923/1000000)⟩⟩, .regular ⟨.polynomial 32,[198, 195, 1],⟨areaIndex (0,4,9),true,(246817/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(246817/500000)⟩, ⟨areaIndex (0,2,5),true,(256923/1000000)⟩, ⟨areaIndex (4,7,9),true,(99213/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(152771/1000000)⟩, ⟨areaIndex (0,4,8),true,(298193/1000000)⟩, ⟨areaIndex (2,3,7),true,(131491/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(55491/250000)⟩, ⟨areaIndex (1,4,7),true,(288139/1000000)⟩, ⟨areaIndex (1,3,9),true,(323707/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(479141/1000000)⟩, ⟨areaIndex (0,2,8),true,(435551/1000000)⟩, ⟨areaIndex (2,3,8),true,(138859/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 20,[17, 192, 5],⟨areaIndex (1,2,3),true,(180781/500000)⟩⟩, .regular ⟨.polynomial 22,[185, 181, 7],⟨areaIndex (2,4,8),true,(101991/250000)⟩⟩,
   .regular ⟨.polynomial 23,[178, 176, 8],⟨areaIndex (3,4,7),true,(101991/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[168, 179, 7, 204, 41, 195, 10],⟨areaIndex (1,7,8),true,(58393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[167, 19, 200, 7, 217, 3, 198],⟨areaIndex (1,2,7),true,(68539/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[167, 10, 197, 0, 19, 15, 206],⟨areaIndex (0,7,8),true,(167193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[18, 186, 2, 1, 14, 191, 179],⟨areaIndex (3,7,9),true,(137719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[165, 183, 5, 18, 220, 219, 218],⟨areaIndex (0,1,8),true,(14067/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[166, 184, 6, 19, 9, 17, 208],⟨areaIndex (0,5,8),true,(147541/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[167, 185, 7, 20, 171, 170],⟨areaIndex (1,2,8),false,(59973/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[166, 16, 184, 186, 197, 15],⟨areaIndex (2,3,8),true,(6943/50000)⟩⟩, .regular ⟨.polynomial 0,[215, 5, 191],⟨areaIndex (0,2,8),true,(54447/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(54447/125000)⟩, ⟨areaIndex (2,3,8),true,(6943/50000)⟩, ⟨areaIndex (1,2,8),false,(59973/125000)⟩,
   ⟨areaIndex (0,5,8),true,(147541/500000)⟩, ⟨areaIndex (0,1,8),true,(14067/100000)⟩, ⟨areaIndex (3,7,9),true,(137719/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(167193/1000000)⟩, ⟨areaIndex (1,2,7),true,(68539/500000)⟩, ⟨areaIndex (1,7,8),true,(58393/500000)⟩,
   ⟨areaIndex (3,4,7),true,(101991/250000)⟩, ⟨areaIndex (2,4,8),true,(101991/250000)⟩, ⟨areaIndex (1,2,3),true,(180781/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 1,[213, 3, 187],⟨areaIndex (0,3,5),true,(240541/500000)⟩⟩, .regular ⟨.polynomial 26,[205, 201, 6],⟨areaIndex (1,3,9),true,(323719/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[207, 210, 11, 221, 206, 14, 177],⟨areaIndex (1,4,7),true,(18009/62500)⟩⟩, .regular ⟨.polynomial 11,[199, 164, 195, 208, 13, 207, 177],⟨areaIndex (4,7,8),true,(13873/62500)⟩⟩,
   .regular ⟨.polynomial 14,[209, 196, 192, 11, 165, 200, 143],⟨areaIndex (2,3,7),true,(32873/250000)⟩⟩, .regular ⟨.polynomial 33,[223, 192, 15, 4, 5, 194, 146],⟨areaIndex (0,4,8),true,(7477/25000)⟩⟩,
   .regular ⟨.polynomial 29,[231, 15, 224, 210, 229, 1, 179],⟨areaIndex (0,3,7),true,(6111/40000)⟩⟩, .regular ⟨.polynomial 20,[14, 211, 2],⟨areaIndex (1,2,3),true,(36157/100000)⟩⟩,
   .regular ⟨.polynomial 22,[204, 200, 4],⟨areaIndex (2,4,8),true,(12749/31250)⟩⟩, .regular ⟨.polynomial 23,[197, 195, 5],⟨areaIndex (3,4,7),true,(12749/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[187, 198, 4, 223, 60, 214, 7],⟨areaIndex (1,7,8),true,(116787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[186, 16, 219, 4, 236, 3, 217],⟨areaIndex (1,2,7),true,(137079/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(137079/1000000)⟩, ⟨areaIndex (1,7,8),true,(116787/1000000)⟩, ⟨areaIndex (3,4,7),true,(12749/31250)⟩,
   ⟨areaIndex (2,4,8),true,(12749/31250)⟩, ⟨areaIndex (1,2,3),true,(36157/100000)⟩, ⟨areaIndex (0,3,7),true,(6111/40000)⟩,
   ⟨areaIndex (0,4,8),true,(7477/25000)⟩, ⟨areaIndex (2,3,7),true,(32873/250000)⟩, ⟨areaIndex (4,7,8),true,(13873/62500)⟩,
   ⟨areaIndex (1,4,7),true,(18009/62500)⟩, ⟨areaIndex (1,3,9),true,(323719/1000000)⟩, ⟨areaIndex (0,3,5),true,(240541/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[186, 7, 216, 0, 16, 12, 225],⟨areaIndex (0,7,8),true,(83599/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[15, 205, 2, 1, 11, 210, 198],⟨areaIndex (3,7,9),true,(137721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[184, 202, 5, 15, 188, 187],⟨areaIndex (1,2,8),false,(479783/1000000)⟩⟩, .regular ⟨.polynomial 0,[231, 2, 207],⟨areaIndex (0,2,8),true,(435581/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[220, 216, 2],⟨areaIndex (1,3,9),true,(323721/1000000)⟩⟩, .regular ⟨.polynomial 34,[209, 0, 153, 221, 208, 178, 191],⟨areaIndex (7,8,9),true,(1574/15625)⟩⟩,
   .regular ⟨.polynomial 14,[223, 210, 206, 6, 179, 214, 157],⟨areaIndex (2,3,7),true,(131493/1000000)⟩⟩, .regular ⟨.polynomial 29,[244, 9, 237, 223, 242, 0, 192],⟨areaIndex (0,3,7),true,(19097/125000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 224, 1],⟨areaIndex (1,2,3),true,(90393/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[196, 7, 229, 1, 246, 0, 227],⟨areaIndex (1,2,7),true,(3427/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[196, 3, 226, 0, 26, 6, 235],⟨areaIndex (0,7,8),true,(167199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[8, 215, 12, 1, 6, 220, 208],⟨areaIndex (3,7,9),true,(68861/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(68861/500000)⟩, ⟨areaIndex (0,7,8),true,(167199/1000000)⟩, ⟨areaIndex (1,2,7),true,(3427/25000)⟩,
   ⟨areaIndex (1,2,3),true,(90393/250000)⟩, ⟨areaIndex (0,3,7),true,(19097/125000)⟩, ⟨areaIndex (2,3,7),true,(131493/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(1574/15625)⟩, ⟨areaIndex (1,3,9),true,(323721/1000000)⟩, ⟨areaIndex (0,2,8),true,(435581/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(479783/1000000)⟩, ⟨areaIndex (3,7,9),true,(137721/1000000)⟩, ⟨areaIndex (0,7,8),true,(83599/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 35,[4, 232, 0],⟨areaIndex (0,3,9),true,(191749/500000)⟩⟩, .regular ⟨.polynomial 36,[2, 233, 7],⟨areaIndex (0,8,9),true,(72187/200000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 230, 7],⟨areaIndex (1,2,3),true,(361573/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 16, 219],⟨areaIndex (1,2,8),true,(346867/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[232, 228, 4],⟨areaIndex (1,3,9),true,(161861/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(161861/500000)⟩, ⟨areaIndex (1,2,8),true,(346867/1000000)⟩, ⟨areaIndex (1,2,3),true,(361573/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(72187/200000)⟩, ⟨areaIndex (0,3,9),true,(191749/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(191749/500000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(72187/200000)⟩,
   ⟨areaIndex (1,2,3),true,(361573/1000000)⟩, ⟨areaIndex (1,2,4),false,(566551/1000000)⟩, ⟨areaIndex (1,2,8),true,(346867/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(161861/500000)⟩,
   ⟨areaIndex (1,7,8),true,(116787/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(131493/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(12749/31250)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhlStage0
