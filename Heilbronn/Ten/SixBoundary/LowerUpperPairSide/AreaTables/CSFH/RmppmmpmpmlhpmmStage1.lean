module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLHpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((124003/1000000),(98509/250000)), ((26541/250000),(201211/500000)), ((292383/500000),(856071/1000000)), ((186103/250000),(907/1000)), ((1165687/2000000),(2211/3125)), ((186103/250000),(1)), ((140757/1000000),(60527/100000)), ((72471/500000),(550149/1000000)), ((84587/125000),(26307/31250)), ((313571/1000000),(277949/500000)), ((248401/1000000),(750337/2000000)), ((26859/40000),(173711/200000)), ((872239/1000000),(1)), ((7777/62500),(529089/1000000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false, Bracket.fact (0,3,6) false,
   Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) false, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(54237207/78125000)⟩, ⟨areaIndex (3,4,5),false,(63897/250000)⟩, ⟨areaIndex (2,8,9),false,(107724117671/200000000000)⟩,
   ⟨areaIndex (2,5,9),false,(362313629087/500000000000)⟩, ⟨areaIndex (2,4,9),false,(166500469441/400000000000)⟩, ⟨areaIndex (2,4,5),false,(186371963247/250000000000)⟩,
   ⟨areaIndex (2,3,5),false,(472808381/500000000)⟩, ⟨areaIndex (2,3,4),false,(166791083/400000000)⟩, ⟨areaIndex (1,5,8),false,(18060688651/50000000000)⟩,
   ⟨areaIndex (1,2,3),false,(680165649/1000000000)⟩, ⟨areaIndex (0,4,5),false,(1936829367/3125000000)⟩, ⟨areaIndex (0,2,3),false,(208292401111/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(54334413369/400000000000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(746597361/7812500000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(16634216241/80000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(1165687/2000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(1358894201/3125000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(186103/250000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(385428082797/2000000000000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(1781007233/5000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(186103/250000)⟩, ⟨areaIndex (1,3,4),true,(160427057/500000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(3704656839/15625000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(58400846579/100000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (54237207/78125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (63897/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (107724117671/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (362313629087/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (166500469441/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (186371963247/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (472808381/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (166791083/400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (18060688651/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (680165649/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (1936829367/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (208292401111/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (54334413369/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (746597361/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (16634216241/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (1165687/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (1358894201/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (186103/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,7,8) true true
      [((-1),[8, 11]), ((1),[1, 11]), ((1),[9, 10]), ((-1),[1, 9])] (385428082797/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (1781007233/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (186103/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (160427057/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (3704656839/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (58400846579/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,8,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (4,5,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,6,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 0 5 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 3 7 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 5 8 2 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 9 2 3 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 6 8 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,5,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,5,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,3,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,6,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,6,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,5,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (2,3,6) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,8,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,5,9) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (4,5,6) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨5,4,6,7,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 0 8 2 3 4 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 3 5 2 4 8 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 4 8 0 2 3 5

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 5 8 0 1 3 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (4,5,6,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (4,5,8,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (0,3,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (3,5,6) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (3,5,7) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,3,6,7,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,3,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 4 3 5 8 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 4 3 5 7 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (3,5,7,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[48, 47, 14],⟨areaIndex (0,5,9),true,(211549/500000)⟩⟩, .regular ⟨.polynomial 1,[41, 40, 13],⟨areaIndex (1,8,9),true,(189357/500000)⟩⟩,
   .regular ⟨.polynomial 2,[38, 34, 28],⟨areaIndex (2,3,4),true,(70391/250000)⟩⟩, .regular ⟨.polynomial 2,[10, 39, 35],⟨areaIndex (3,4,7),false,(115489/500000)⟩⟩,
   .regular ⟨.polynomial 3,[23, 21, 17],⟨areaIndex (4,5,9),true,(80459/250000)⟩⟩, .regular ⟨.polynomial 4,[59, 37, 58, 41, 12],⟨areaIndex (0,2,7),true,(142519/500000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 36, 43, 39, 12],⟨areaIndex (2,4,6),true,(24957/125000)⟩⟩, .regular ⟨.polynomial 6,[45, 39, 43, 40, 14],⟨areaIndex (2,5,7),true,(148011/500000)⟩⟩,
   .regular ⟨.polynomial 7,[45, 40, 44, 1, 15],⟨areaIndex (2,6,7),true,(26689/250000)⟩⟩, .regular ⟨.polynomial 8,[65, 45, 63, 53, 18],⟨areaIndex (0,3,7),true,(133039/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[60, 23, 9, 29, 10],⟨areaIndex (0,5,8),true,(94053/1000000)⟩⟩, .regular ⟨.polynomial 10,[56, 24, 52, 34, 19],⟨areaIndex (3,5,9),true,(370341/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(370341/1000000)⟩, ⟨areaIndex (0,5,8),true,(94053/1000000)⟩, ⟨areaIndex (0,3,7),true,(133039/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(26689/250000)⟩, ⟨areaIndex (2,5,7),true,(148011/500000)⟩, ⟨areaIndex (2,4,6),true,(24957/125000)⟩,
   ⟨areaIndex (0,2,7),true,(142519/500000)⟩, ⟨areaIndex (4,5,9),true,(80459/250000)⟩, ⟨areaIndex (3,4,7),false,(115489/500000)⟩,
   ⟨areaIndex (2,3,4),true,(70391/250000)⟩, ⟨areaIndex (1,8,9),true,(189357/500000)⟩, ⟨areaIndex (0,5,9),true,(211549/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[55, 25, 10, 35, 20],⟨areaIndex (3,8,9),true,(37843/200000)⟩⟩, .regular ⟨.polynomial 12,[27, 66, 60, 46, 12, 45, 17],⟨areaIndex (0,5,7),true,(355231/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[26, 11, 1, 46, 35, 45, 18],⟨areaIndex (3,7,8),true,(75819/500000)⟩⟩, .regular ⟨.polynomial 14,[12, 30, 47, 38, 51, 34, 11],⟨areaIndex (2,5,8),true,(188257/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 30, 48, 4, 52, 11, 19],⟨areaIndex (3,4,7),true,(124971/1000000)⟩⟩, .regular ⟨.polynomial 16,[14, 33, 44, 46, 55, 35, 22],⟨areaIndex (3,6,8),true,(17449/125000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 32, 45, 46, 51, 39, 24],⟨areaIndex (4,7,9),true,(94159/1000000)⟩⟩, .regular ⟨.polynomial 18,[68, 8, 38],⟨areaIndex (0,4,5),true,(280053/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 67, 34],⟨areaIndex (0,5,9),true,(541231/1000000)⟩⟩, .regular ⟨.polynomial 20,[29, 62, 34],⟨areaIndex (1,8,9),true,(212893/500000)⟩⟩,
   .regular ⟨.polynomial 21,[58, 54, 5],⟨areaIndex (2,3,4),true,(310971/1000000)⟩⟩, .regular ⟨.polynomial 22,[59, 14, 45],⟨areaIndex (2,3,6),true,(73189/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(73189/250000)⟩, ⟨areaIndex (2,3,4),true,(310971/1000000)⟩, ⟨areaIndex (1,8,9),true,(212893/500000)⟩,
   ⟨areaIndex (0,5,9),true,(541231/1000000)⟩, ⟨areaIndex (0,4,5),true,(280053/1000000)⟩, ⟨areaIndex (4,7,9),true,(94159/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(17449/125000)⟩, ⟨areaIndex (3,4,7),true,(124971/1000000)⟩, ⟨areaIndex (2,5,8),true,(188257/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(75819/500000)⟩, ⟨areaIndex (0,5,7),true,(355231/1000000)⟩, ⟨areaIndex (3,8,9),true,(37843/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[56, 52, 5],⟨areaIndex (2,4,9),true,(280159/1000000)⟩⟩, .regular ⟨.polynomial 24,[48, 7, 41],⟨areaIndex (3,5,6),true,(40699/125000)⟩⟩,
   .regular ⟨.polynomial 25,[49, 11, 41],⟨areaIndex (3,5,7),true,(168819/500000)⟩⟩, .regular ⟨.polynomial 26,[50, 14, 40],⟨areaIndex (3,5,9),true,(75043/200000)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (0,2,5),true,(280053/1000000)⟩⟩, .regular ⟨.polynomial 28,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 29,[7],⟨areaIndex (2,4,5),false,(689029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[42, 7, 82, 83, 80, 62, 56],⟨areaIndex (4,6,8),true,(26457/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[42, 51, 21, 81, 26, 64, 24],⟨areaIndex (2,7,8),true,(152279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[43, 52, 22, 82, 23, 16, 6],⟨areaIndex (3,7,8),true,(39523/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[41, 17, 66, 70, 10, 27],⟨areaIndex (2,6,7),true,(1716/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[42, 18, 67, 71, 5, 62],⟨areaIndex (3,5,7),false,(120419/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(120419/250000)⟩, ⟨areaIndex (2,6,7),true,(1716/15625)⟩, ⟨areaIndex (3,7,8),true,(39523/250000)⟩,
   ⟨areaIndex (2,7,8),true,(152279/1000000)⟩, ⟨areaIndex (4,6,8),true,(26457/250000)⟩, ⟨areaIndex (2,4,5),false,(689029/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(280053/1000000)⟩, ⟨areaIndex (3,5,9),true,(75043/200000)⟩,
   ⟨areaIndex (3,5,7),true,(168819/500000)⟩, ⟨areaIndex (3,5,6),true,(40699/125000)⟩, ⟨areaIndex (2,4,9),true,(280159/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[43, 19, 68, 72, 5, 37],⟨areaIndex (4,5,7),false,(438681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[44, 20, 69, 73, 67, 11, 57],⟨areaIndex (5,6,7),true,(4659/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 11, 30, 74, 95, 94, 93],⟨areaIndex (0,1,7),true,(30741/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[9, 62, 23, 74, 73, 11],⟨areaIndex (3,8,9),true,(94713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[42, 52, 68, 7, 17, 65, 64],⟨areaIndex (3,4,7),true,(26127/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[5, 56, 7, 64, 95, 12, 35],⟨areaIndex (0,2,8),true,(180469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[6, 57, 8, 65, 19, 11, 74],⟨areaIndex (2,4,8),false,(344963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[7, 58, 9, 66, 19, 73, 8],⟨areaIndex (2,6,8),true,(4213/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[8, 59, 10, 67, 18, 6],⟨areaIndex (5,6,8),true,(19769/200000)⟩⟩, .regular ⟨.polynomial 30,[12, 60],⟨areaIndex (2,3,5),true,(752129/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[82, 78, 5],⟨areaIndex (2,3,4),true,(63327/200000)⟩⟩, .regular ⟨.polynomial 31,[83, 12, 69],⟨areaIndex (2,3,6),true,(18489/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(18489/62500)⟩, ⟨areaIndex (2,3,4),true,(63327/200000)⟩, ⟨areaIndex (2,3,5),true,(752129/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(19769/200000)⟩, ⟨areaIndex (2,6,8),true,(4213/31250)⟩, ⟨areaIndex (2,4,8),false,(344963/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(180469/500000)⟩, ⟨areaIndex (3,4,7),true,(26127/200000)⟩, ⟨areaIndex (3,8,9),true,(94713/500000)⟩,
   ⟨areaIndex (0,1,7),true,(30741/200000)⟩, ⟨areaIndex (5,6,7),true,(4659/25000)⟩, ⟨areaIndex (4,5,7),false,(438681/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[15, 76, 60],⟨areaIndex (2,8,9),true,(338279/1000000)⟩⟩, .regular ⟨.polynomial 33,[72, 9, 62],⟨areaIndex (3,5,9),true,(187713/500000)⟩⟩,
   .regular ⟨.polynomial 34,[69, 18, 5],⟨areaIndex (4,5,6),true,(297673/1000000)⟩⟩, .regular ⟨.polynomial 5,[4, 81, 3, 84, 21],⟨areaIndex (2,4,6),true,(55641/250000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 84, 88, 85, 59],⟨areaIndex (2,5,7),true,(297743/1000000)⟩⟩, .regular ⟨.polynomial 7,[5, 85, 89, 1, 60],⟨areaIndex (2,6,7),true,(115617/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 69, 1, 77, 18],⟨areaIndex (2,5,8),true,(12669/62500)⟩⟩, .regular ⟨.polynomial 36,[4, 70, 74, 17, 18],⟨areaIndex (5,6,8),true,(51307/500000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 75, 105, 1, 13],⟨areaIndex (0,5,8),true,(75977/500000)⟩⟩, .regular ⟨.polynomial 11,[100, 70, 35, 80, 65],⟨areaIndex (3,8,9),true,(100667/500000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 1, 85, 16, 12, 107, 27],⟨areaIndex (0,3,8),true,(110031/500000)⟩⟩, .regular ⟨.polynomial 12,[73, 112, 106, 92, 38, 91, 63],⟨areaIndex (0,5,7),true,(47703/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(47703/125000)⟩, ⟨areaIndex (0,3,8),true,(110031/500000)⟩, ⟨areaIndex (3,8,9),true,(100667/500000)⟩,
   ⟨areaIndex (0,5,8),true,(75977/500000)⟩, ⟨areaIndex (5,6,8),true,(51307/500000)⟩, ⟨areaIndex (2,5,8),true,(12669/62500)⟩,
   ⟨areaIndex (2,6,7),true,(115617/1000000)⟩, ⟨areaIndex (2,5,7),true,(297743/1000000)⟩, ⟨areaIndex (2,4,6),true,(55641/250000)⟩,
   ⟨areaIndex (4,5,6),true,(297673/1000000)⟩, ⟨areaIndex (3,5,9),true,(187713/500000)⟩, ⟨areaIndex (2,8,9),true,(338279/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 13,[72, 13, 2, 92, 81, 91, 64],⟨areaIndex (3,7,8),true,(162181/1000000)⟩⟩, .regular ⟨.polynomial 39,[92, 11, 12, 88, 36, 84, 31],⟨areaIndex (4,8,9),true,(149477/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[116, 81, 16, 111, 33, 87, 19],⟨areaIndex (0,3,5),true,(58171/125000)⟩⟩, .regular ⟨.polynomial 41,[119, 78, 107, 6, 24, 86, 71],⟨areaIndex (0,3,7),true,(150529/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 8, 91, 20, 18, 32, 33],⟨areaIndex (3,6,8),true,(180871/1000000)⟩⟩, .regular ⟨.polynomial 17,[18, 79, 92, 93, 98, 86, 35],⟨areaIndex (4,7,9),true,(25441/250000)⟩⟩,
   .regular ⟨.polynomial 18,[115, 9, 85],⟨areaIndex (0,4,5),true,(168977/500000)⟩⟩, .regular ⟨.polynomial 19,[7, 114, 81],⟨areaIndex (0,5,9),true,(70953/125000)⟩⟩,
   .regular ⟨.polynomial 22,[104, 14, 90],⟨areaIndex (2,3,6),true,(301617/1000000)⟩⟩, .regular ⟨.polynomial 24,[92, 4, 13],⟨areaIndex (3,5,6),true,(75297/200000)⟩⟩,
   .regular ⟨.polynomial 25,[93, 9, 85],⟨areaIndex (3,5,7),true,(348181/1000000)⟩⟩, .regular ⟨.polynomial 26,[94, 13, 84],⟨areaIndex (3,5,9),true,(193667/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(193667/500000)⟩, ⟨areaIndex (3,5,7),true,(348181/1000000)⟩, ⟨areaIndex (3,5,6),true,(75297/200000)⟩,
   ⟨areaIndex (2,3,6),true,(301617/1000000)⟩, ⟨areaIndex (0,5,9),true,(70953/125000)⟩, ⟨areaIndex (0,4,5),true,(168977/500000)⟩,
   ⟨areaIndex (4,7,9),true,(25441/250000)⟩, ⟨areaIndex (3,6,8),true,(180871/1000000)⟩, ⟨areaIndex (0,3,7),true,(150529/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(58171/125000)⟩, ⟨areaIndex (4,8,9),true,(149477/1000000)⟩, ⟨areaIndex (3,7,8),true,(162181/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[91, 40, 16],⟨areaIndex (4,5,6),true,(150721/500000)⟩⟩, .regular ⟨.polynomial 43,[92, 11, 86],⟨areaIndex (4,5,9),true,(335477/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7],⟨areaIndex (0,2,5),true,(168977/500000)⟩⟩, .regular ⟨.polynomial 29,[28],⟨areaIndex (2,4,5),false,(136673/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[86, 95, 19, 125, 70, 108, 23],⟨areaIndex (2,7,8),true,(152537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[87, 96, 20, 126, 13, 36, 6],⟨areaIndex (3,7,8),true,(166263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[85, 37, 110, 114, 9, 26],⟨areaIndex (2,6,7),true,(116909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[86, 38, 111, 115, 109, 9, 6],⟨areaIndex (5,6,7),true,(50679/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[50, 9, 27, 116, 137, 136, 135],⟨areaIndex (0,1,7),true,(77029/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[5, 100, 26, 112, 85, 84],⟨areaIndex (2,8,9),false,(26727/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[86, 16, 110, 114, 7, 15, 14],⟨areaIndex (0,5,7),true,(389267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 95, 111, 6, 36, 108, 107],⟨areaIndex (3,4,7),true,(32977/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(32977/250000)⟩, ⟨areaIndex (0,5,7),true,(389267/1000000)⟩, ⟨areaIndex (2,8,9),false,(26727/50000)⟩,
   ⟨areaIndex (0,1,7),true,(77029/500000)⟩, ⟨areaIndex (5,6,7),true,(50679/250000)⟩, ⟨areaIndex (2,6,7),true,(116909/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(166263/1000000)⟩, ⟨areaIndex (2,7,8),true,(152537/1000000)⟩, ⟨areaIndex (2,4,5),false,(136673/200000)⟩,
   ⟨areaIndex (0,2,5),true,(168977/500000)⟩, ⟨areaIndex (4,5,9),true,(335477/1000000)⟩, ⟨areaIndex (4,5,6),true,(150721/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[48, 99, 6, 107, 138, 9, 78],⟨areaIndex (0,2,8),true,(47783/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[49, 100, 7, 108, 22, 2],⟨areaIndex (0,5,8),true,(165009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[50, 101, 8, 109, 17, 116, 7],⟨areaIndex (2,6,8),true,(27579/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[51, 102, 9, 110, 17, 7],⟨areaIndex (5,6,8),true,(111829/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 103],⟨areaIndex (2,3,5),true,(752387/1000000)⟩⟩, .regular ⟨.polynomial 44,[30, 3, 112],⟨areaIndex (0,3,5),true,(478071/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 137, 104],⟨areaIndex (0,5,9),true,(575267/1000000)⟩⟩, .regular ⟨.polynomial 2,[127, 123, 7],⟨areaIndex (2,3,4),true,(79477/250000)⟩⟩,
   .regular ⟨.polynomial 31,[128, 13, 114],⟨areaIndex (2,3,6),true,(302909/1000000)⟩⟩, .regular ⟨.polynomial 45,[116, 28, 5],⟨areaIndex (3,5,6),true,(3857/10000)⟩⟩,
   .regular ⟨.polynomial 46,[117, 16, 109],⟨areaIndex (3,5,7),true,(352263/1000000)⟩⟩, .regular ⟨.polynomial 5,[3, 125, 2, 128, 65],⟨areaIndex (2,4,6),true,(14203/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(14203/62500)⟩, ⟨areaIndex (3,5,7),true,(352263/1000000)⟩, ⟨areaIndex (3,5,6),true,(3857/10000)⟩,
   ⟨areaIndex (2,3,6),true,(302909/1000000)⟩, ⟨areaIndex (2,3,4),true,(79477/250000)⟩, ⟨areaIndex (0,5,9),true,(575267/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(478071/1000000)⟩, ⟨areaIndex (2,3,5),true,(752387/1000000)⟩, ⟨areaIndex (5,6,8),true,(111829/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(27579/200000)⟩, ⟨areaIndex (0,5,8),true,(165009/1000000)⟩, ⟨areaIndex (0,2,8),true,(47783/125000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 6,[7, 128, 132, 129, 103],⟨areaIndex (2,5,7),true,(297801/1000000)⟩⟩, .regular ⟨.polynomial 7,[4, 129, 133, 1, 104],⟨areaIndex (2,6,7),true,(59121/500000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 113, 15, 121, 62],⟨areaIndex (0,5,8),true,(83731/500000)⟩⟩, .regular ⟨.polynomial 48,[5, 114, 122, 19, 63],⟨areaIndex (5,6,8),true,(14201/125000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 1, 127, 15, 11, 149, 24],⟨areaIndex (0,3,8),true,(232321/1000000)⟩⟩, .regular ⟨.polynomial 41,[157, 116, 145, 2, 20, 124, 109],⟨areaIndex (0,3,7),true,(154613/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 116, 134, 30, 138, 28, 105],⟨areaIndex (3,4,7),true,(133567/1000000)⟩⟩, .regular ⟨.polynomial 16,[11, 3, 130, 16, 14, 71, 27],⟨areaIndex (3,6,8),true,(94067/500000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 118, 131, 132, 137, 125, 74],⟨areaIndex (4,7,9),true,(20379/200000)⟩⟩, .regular ⟨.polynomial 49,[4, 6, 128],⟨areaIndex (0,3,5),true,(492783/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[155, 7, 125],⟨areaIndex (0,4,5),true,(176731/500000)⟩⟩, .regular ⟨.polynomial 21,[143, 139, 4],⟨areaIndex (2,3,4),true,(319567/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(319567/1000000)⟩, ⟨areaIndex (0,4,5),true,(176731/500000)⟩, ⟨areaIndex (0,3,5),true,(492783/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(20379/200000)⟩, ⟨areaIndex (3,6,8),true,(94067/500000)⟩, ⟨areaIndex (3,4,7),true,(133567/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(154613/1000000)⟩, ⟨areaIndex (0,3,8),true,(232321/1000000)⟩, ⟨areaIndex (5,6,8),true,(14201/125000)⟩,
   ⟨areaIndex (0,5,8),true,(83731/500000)⟩, ⟨areaIndex (2,6,7),true,(59121/500000)⟩, ⟨areaIndex (2,5,7),true,(297801/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 22,[144, 10, 130],⟨areaIndex (2,3,6),true,(152121/500000)⟩⟩, .regular ⟨.polynomial 24,[132, 5, 9],⟨areaIndex (3,5,6),true,(197371/500000)⟩⟩,
   .regular ⟨.polynomial 42,[129, 78, 10],⟨areaIndex (4,5,6),true,(78109/250000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (0,2,5),true,(176731/500000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (2,4,5),false,(680433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[123, 132, 14, 162, 107, 145, 16],⟨areaIndex (2,7,8),true,(76273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[124, 133, 15, 163, 12, 11, 19],⟨areaIndex (3,7,8),true,(8477/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[122, 12, 147, 151, 6, 19],⟨areaIndex (2,6,7),true,(5927/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[123, 13, 148, 152, 146, 6, 5],⟨areaIndex (5,6,7),true,(5231/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[87, 22, 20, 153, 174, 173, 172],⟨areaIndex (0,1,7),true,(15407/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[88, 23, 21, 154, 10, 145],⟨areaIndex (3,4,7),true,(2673/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[123, 14, 147, 151, 7, 12, 28],⟨areaIndex (0,5,7),true,(201509/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(201509/500000)⟩, ⟨areaIndex (3,4,7),true,(2673/20000)⟩, ⟨areaIndex (0,1,7),true,(15407/100000)⟩,
   ⟨areaIndex (5,6,7),true,(5231/25000)⟩, ⟨areaIndex (2,6,7),true,(5927/50000)⟩, ⟨areaIndex (3,7,8),true,(8477/50000)⟩,
   ⟨areaIndex (2,7,8),true,(76273/500000)⟩, ⟨areaIndex (2,4,5),false,(680433/1000000)⟩, ⟨areaIndex (0,2,5),true,(176731/500000)⟩,
   ⟨areaIndex (4,5,6),true,(78109/250000)⟩, ⟨areaIndex (3,5,6),true,(197371/500000)⟩, ⟨areaIndex (2,3,6),true,(152121/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[84, 135, 5, 143, 174, 8, 114],⟨areaIndex (0,2,8),true,(194041/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[85, 136, 6, 144, 15, 1],⟨areaIndex (0,5,8),true,(172957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[86, 137, 7, 145, 13, 152, 6],⟨areaIndex (2,6,8),true,(34679/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[87, 138, 8, 146, 13, 6],⟨areaIndex (5,6,8),true,(58307/500000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 139],⟨areaIndex (2,3,5),true,(188099/250000)⟩⟩, .regular ⟨.polynomial 44,[24, 3, 148],⟨areaIndex (0,3,5),true,(249139/500000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 173, 140],⟨areaIndex (0,5,9),true,(294509/500000)⟩⟩, .regular ⟨.polynomial 2,[163, 159, 8],⟨areaIndex (2,3,4),true,(6393/20000)⟩⟩,
   .regular ⟨.polynomial 31,[164, 12, 150],⟨areaIndex (2,3,6),true,(15227/50000)⟩⟩, .regular ⟨.polynomial 45,[152, 25, 5],⟨areaIndex (3,5,6),true,(99437/250000)⟩⟩,
   .regular ⟨.polynomial 46,[153, 15, 145],⟨areaIndex (3,5,7),true,(17777/50000)⟩⟩, .regular ⟨.polynomial 5,[3, 161, 2, 164, 101],⟨areaIndex (2,4,6),true,(114237/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(114237/500000)⟩, ⟨areaIndex (3,5,7),true,(17777/50000)⟩, ⟨areaIndex (3,5,6),true,(99437/250000)⟩,
   ⟨areaIndex (2,3,6),true,(15227/50000)⟩, ⟨areaIndex (2,3,4),true,(6393/20000)⟩, ⟨areaIndex (0,5,9),true,(294509/500000)⟩,
   ⟨areaIndex (0,3,5),true,(249139/500000)⟩, ⟨areaIndex (2,3,5),true,(188099/250000)⟩, ⟨areaIndex (5,6,8),true,(58307/500000)⟩,
   ⟨areaIndex (2,6,8),true,(34679/250000)⟩, ⟨areaIndex (0,5,8),true,(172957/1000000)⟩, ⟨areaIndex (0,2,8),true,(194041/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 6,[7, 164, 168, 165, 139],⟨areaIndex (2,5,7),true,(297803/1000000)⟩⟩, .regular ⟨.polynomial 7,[4, 165, 169, 1, 140],⟨areaIndex (2,6,7),true,(118879/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 3, 170, 161, 104],⟨areaIndex (3,4,7),true,(134837/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 150, 15, 158, 99],⟨areaIndex (0,5,8),true,(87009/500000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 151, 159, 19, 100],⟨areaIndex (5,6,8),true,(58597/500000)⟩⟩, .regular ⟨.polynomial 38,[9, 1, 164, 16, 12, 186, 24],⟨areaIndex (0,3,8),true,(237627/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[194, 153, 182, 2, 20, 161, 146],⟨areaIndex (0,3,7),true,(9769/62500)⟩⟩, .regular ⟨.polynomial 16,[11, 2, 166, 16, 14, 107, 26],⟨areaIndex (3,6,8),true,(95517/500000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 154, 167, 168, 173, 161, 110],⟨areaIndex (4,7,9),true,(102073/1000000)⟩⟩, .regular ⟨.polynomial 49,[3, 5, 164],⟨areaIndex (0,3,5),true,(100929/200000)⟩⟩,
   .regular ⟨.polynomial 18,[191, 6, 161],⟨areaIndex (0,4,5),true,(180009/500000)⟩⟩, .regular ⟨.polynomial 21,[179, 175, 8],⟨areaIndex (2,3,4),true,(320837/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(320837/1000000)⟩, ⟨areaIndex (0,4,5),true,(180009/500000)⟩, ⟨areaIndex (0,3,5),true,(100929/200000)⟩,
   ⟨areaIndex (4,7,9),true,(102073/1000000)⟩, ⟨areaIndex (3,6,8),true,(95517/500000)⟩, ⟨areaIndex (0,3,7),true,(9769/62500)⟩,
   ⟨areaIndex (0,3,8),true,(237627/1000000)⟩, ⟨areaIndex (5,6,8),true,(58597/500000)⟩, ⟨areaIndex (0,5,8),true,(87009/500000)⟩,
   ⟨areaIndex (3,4,7),true,(134837/1000000)⟩, ⟨areaIndex (2,6,7),true,(118879/1000000)⟩, ⟨areaIndex (2,5,7),true,(297803/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 22,[180, 10, 166],⟨areaIndex (2,3,6),true,(304879/1000000)⟩⟩, .regular ⟨.polynomial 24,[168, 5, 8],⟨areaIndex (3,5,6),true,(100307/250000)⟩⟩,
   .regular ⟨.polynomial 42,[165, 114, 9],⟨areaIndex (4,5,6),true,(158011/500000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (0,2,5),true,(180009/500000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (2,4,5),false,(679163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[159, 168, 13, 198, 205, 195, 194],⟨areaIndex (1,3,8),true,(360587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[160, 169, 14, 199, 11, 15, 19],⟨areaIndex (3,7,8),true,(6847/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[158, 16, 183, 187, 6, 19],⟨areaIndex (2,6,7),true,(23791/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[159, 17, 184, 188, 182, 6, 5],⟨areaIndex (5,6,7),true,(105743/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[123, 22, 20, 189, 9, 180],⟨areaIndex (3,4,7),true,(67651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[158, 13, 182, 186, 6, 11, 27],⟨areaIndex (0,5,7),true,(411181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[119, 170, 4, 178, 209, 7, 149],⟨areaIndex (0,2,8),true,(97661/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(97661/250000)⟩, ⟨areaIndex (0,5,7),true,(411181/1000000)⟩, ⟨areaIndex (3,4,7),true,(67651/500000)⟩,
   ⟨areaIndex (5,6,7),true,(105743/500000)⟩, ⟨areaIndex (2,6,7),true,(23791/200000)⟩, ⟨areaIndex (3,7,8),true,(6847/40000)⟩,
   ⟨areaIndex (1,3,8),true,(360587/1000000)⟩, ⟨areaIndex (2,4,5),false,(679163/1000000)⟩, ⟨areaIndex (0,2,5),true,(180009/500000)⟩,
   ⟨areaIndex (4,5,6),true,(158011/500000)⟩, ⟨areaIndex (3,5,6),true,(100307/250000)⟩, ⟨areaIndex (2,3,6),true,(304879/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[120, 171, 5, 179, 14, 1],⟨areaIndex (0,5,8),true,(176823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[121, 172, 6, 180, 12, 187, 5],⟨areaIndex (2,6,8),true,(3473/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[122, 173, 7, 181, 12, 5],⟨areaIndex (5,6,8),true,(1183/10000)⟩⟩, .regular ⟨.polynomial 44,[21, 2, 182],⟨areaIndex (0,3,5),true,(10149/20000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 207, 174],⟨areaIndex (0,5,9),true,(597181/1000000)⟩⟩, .regular ⟨.polynomial 2,[197, 193, 7],⟨areaIndex (2,3,4),true,(160651/500000)⟩⟩,
   .regular ⟨.polynomial 31,[198, 10, 184],⟨areaIndex (2,3,6),true,(60991/200000)⟩⟩, .regular ⟨.polynomial 45,[186, 23, 4],⟨areaIndex (3,5,6),true,(201167/500000)⟩⟩,
   .regular ⟨.polynomial 46,[187, 13, 179],⟨areaIndex (3,5,7),true,(14287/40000)⟩⟩, .regular ⟨.polynomial 5,[3, 195, 2, 198, 135],⟨areaIndex (2,4,6),true,(22891/100000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 198, 202, 0, 173],⟨areaIndex (2,6,7),true,(119069/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 2, 203, 194, 137],⟨areaIndex (3,4,7),true,(136063/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(136063/1000000)⟩, ⟨areaIndex (2,6,7),true,(119069/1000000)⟩, ⟨areaIndex (2,4,6),true,(22891/100000)⟩,
   ⟨areaIndex (3,5,7),true,(14287/40000)⟩, ⟨areaIndex (3,5,6),true,(201167/500000)⟩, ⟨areaIndex (2,3,6),true,(60991/200000)⟩,
   ⟨areaIndex (2,3,4),true,(160651/500000)⟩, ⟨areaIndex (0,5,9),true,(597181/1000000)⟩, ⟨areaIndex (0,3,5),true,(10149/20000)⟩,
   ⟨areaIndex (5,6,8),true,(1183/10000)⟩, ⟨areaIndex (2,6,8),true,(3473/25000)⟩, ⟨areaIndex (0,5,8),true,(176823/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 47,[8, 183, 13, 191, 132],⟨areaIndex (0,5,8),true,(35473/200000)⟩⟩, .regular ⟨.polynomial 48,[5, 184, 192, 16, 133],⟨areaIndex (5,6,8),true,(118513/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[20, 183, 148, 193, 178],⟨areaIndex (3,8,9),true,(202463/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 2, 198, 15, 46, 220, 22],⟨areaIndex (0,3,8),true,(60107/250000)⟩⟩,
   .regular ⟨.polynomial 41,[228, 187, 216, 3, 54, 195, 180],⟨areaIndex (0,3,7),true,(31433/200000)⟩⟩, .regular ⟨.polynomial 16,[11, 3, 200, 15, 48, 141, 24],⟨areaIndex (3,6,8),true,(24041/125000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 188, 201, 202, 207, 195, 144],⟨areaIndex (4,7,9),true,(102243/1000000)⟩⟩, .regular ⟨.polynomial 49,[3, 6, 198],⟨areaIndex (0,3,5),true,(510793/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[225, 7, 195],⟨areaIndex (0,4,5),true,(72673/200000)⟩⟩, .regular ⟨.polynomial 21,[213, 209, 9],⟨areaIndex (2,3,4),true,(322063/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[214, 11, 200],⟨areaIndex (2,3,6),true,(305069/1000000)⟩⟩, .regular ⟨.polynomial 23,[211, 207, 4],⟨areaIndex (2,4,9),true,(288243/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(288243/1000000)⟩, ⟨areaIndex (2,3,6),true,(305069/1000000)⟩, ⟨areaIndex (2,3,4),true,(322063/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(72673/200000)⟩, ⟨areaIndex (0,3,5),true,(510793/1000000)⟩, ⟨areaIndex (4,7,9),true,(102243/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(24041/125000)⟩, ⟨areaIndex (0,3,7),true,(31433/200000)⟩, ⟨areaIndex (0,3,8),true,(60107/250000)⟩,
   ⟨areaIndex (3,8,9),true,(202463/1000000)⟩, ⟨areaIndex (5,6,8),true,(118513/1000000)⟩, ⟨areaIndex (0,5,8),true,(35473/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 24,[203, 6, 10],⟨areaIndex (3,5,6),true,(403841/1000000)⟩⟩, .regular ⟨.polynomial 26,[204, 10, 194],⟨areaIndex (3,5,9),true,(388463/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[201, 150, 12],⟨areaIndex (4,5,6),true,(317341/1000000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (0,2,5),true,(72673/200000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (2,4,5),false,(677937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[195, 204, 16, 234, 12, 17, 20],⟨areaIndex (3,7,8),true,(172407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[193, 18, 218, 222, 7, 20],⟨areaIndex (2,6,7),true,(23819/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[194, 19, 219, 223, 217, 6, 4],⟨areaIndex (5,6,7),true,(212363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[158, 23, 55, 224, 10, 215],⟨areaIndex (3,4,7),true,(136363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[193, 14, 217, 221, 5, 12, 28],⟨areaIndex (0,5,7),true,(103901/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[154, 205, 4, 213, 244, 6, 184],⟨areaIndex (0,2,8),true,(196017/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[155, 206, 5, 214, 15, 1],⟨areaIndex (0,5,8),true,(11179/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(11179/62500)⟩, ⟨areaIndex (0,2,8),true,(196017/500000)⟩, ⟨areaIndex (0,5,7),true,(103901/250000)⟩,
   ⟨areaIndex (3,4,7),true,(136363/1000000)⟩, ⟨areaIndex (5,6,7),true,(212363/1000000)⟩, ⟨areaIndex (2,6,7),true,(23819/200000)⟩,
   ⟨areaIndex (3,7,8),true,(172407/1000000)⟩, ⟨areaIndex (2,4,5),false,(677937/1000000)⟩, ⟨areaIndex (0,2,5),true,(72673/200000)⟩,
   ⟨areaIndex (4,5,6),true,(317341/1000000)⟩, ⟨areaIndex (3,5,9),true,(388463/1000000)⟩, ⟨areaIndex (3,5,6),true,(403841/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[156, 207, 6, 215, 13, 222, 5],⟨areaIndex (2,6,8),true,(138983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[157, 208, 7, 216, 12, 5],⟨areaIndex (5,6,8),true,(59487/500000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 2, 217],⟨areaIndex (0,3,5),true,(128073/250000)⟩⟩, .regular ⟨.polynomial 0,[5, 242, 209],⟨areaIndex (0,5,9),true,(150401/250000)⟩⟩,
   .regular ⟨.polynomial 2,[232, 228, 7],⟨areaIndex (2,3,4),true,(322363/1000000)⟩⟩, .regular ⟨.polynomial 31,[233, 10, 219],⟨areaIndex (2,3,6),true,(61019/200000)⟩⟩,
   .regular ⟨.polynomial 45,[221, 24, 4],⟨areaIndex (3,5,6),true,(202151/500000)⟩⟩, .regular ⟨.polynomial 46,[222, 13, 214],⟨areaIndex (3,5,7),true,(358407/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 230, 2, 233, 170],⟨areaIndex (2,4,6),true,(229109/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 233, 237, 0, 208],⟨areaIndex (2,6,7),true,(23829/200000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 2, 238, 229, 172],⟨areaIndex (3,4,7),true,(136919/1000000)⟩⟩, .regular ⟨.polynomial 47,[8, 218, 13, 226, 167],⟨areaIndex (0,5,8),true,(89577/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(89577/500000)⟩, ⟨areaIndex (3,4,7),true,(136919/1000000)⟩, ⟨areaIndex (2,6,7),true,(23829/200000)⟩,
   ⟨areaIndex (2,4,6),true,(229109/1000000)⟩, ⟨areaIndex (3,5,7),true,(358407/1000000)⟩, ⟨areaIndex (3,5,6),true,(202151/500000)⟩,
   ⟨areaIndex (2,3,6),true,(61019/200000)⟩, ⟨areaIndex (2,3,4),true,(322363/1000000)⟩, ⟨areaIndex (0,5,9),true,(150401/250000)⟩,
   ⟨areaIndex (0,3,5),true,(128073/250000)⟩, ⟨areaIndex (5,6,8),true,(59487/500000)⟩, ⟨areaIndex (2,6,8),true,(138983/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 48,[5, 219, 227, 16, 168],⟨areaIndex (5,6,8),true,(119063/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 1, 232, 14, 80, 254, 20],⟨areaIndex (0,3,8),true,(121091/500000)⟩⟩,
   .regular ⟨.polynomial 51,[229, 26, 219, 9, 24, 237, 21],⟨areaIndex (3,8,9),true,(202907/1000000)⟩⟩, .regular ⟨.polynomial 41,[263, 222, 251, 3, 89, 230, 215],⟨areaIndex (0,3,7),true,(78813/500000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 3, 235, 15, 83, 176, 23],⟨areaIndex (3,6,8),true,(48283/250000)⟩⟩, .regular ⟨.polynomial 17,[12, 223, 236, 237, 242, 230, 179],⟨areaIndex (4,7,9),true,(102351/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[4, 6, 233],⟨areaIndex (0,3,5),true,(16073/31250)⟩⟩, .regular ⟨.polynomial 18,[260, 7, 230],⟨areaIndex (0,4,5),true,(182577/500000)⟩⟩,
   .regular ⟨.polynomial 21,[248, 244, 9],⟨areaIndex (2,3,4),true,(322919/1000000)⟩⟩, .regular ⟨.polynomial 22,[249, 11, 235],⟨areaIndex (2,3,6),true,(61029/200000)⟩⟩,
   .regular ⟨.polynomial 23,[246, 242, 4],⟨areaIndex (2,4,9),true,(288351/1000000)⟩⟩, .regular ⟨.polynomial 24,[238, 6, 10],⟨areaIndex (3,5,6),true,(81039/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(81039/200000)⟩, ⟨areaIndex (2,4,9),true,(288351/1000000)⟩, ⟨areaIndex (2,3,6),true,(61029/200000)⟩,
   ⟨areaIndex (2,3,4),true,(322919/1000000)⟩, ⟨areaIndex (0,4,5),true,(182577/500000)⟩, ⟨areaIndex (0,3,5),true,(16073/31250)⟩,
   ⟨areaIndex (4,7,9),true,(102351/1000000)⟩, ⟨areaIndex (3,6,8),true,(48283/250000)⟩, ⟨areaIndex (0,3,7),true,(78813/500000)⟩,
   ⟨areaIndex (3,8,9),true,(202907/1000000)⟩, ⟨areaIndex (0,3,8),true,(121091/500000)⟩, ⟨areaIndex (5,6,8),true,(119063/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 26,[239, 9, 229],⟨areaIndex (3,5,9),true,(388907/1000000)⟩⟩, .regular ⟨.polynomial 42,[236, 185, 12],⟨areaIndex (4,5,6),true,(317891/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6],⟨areaIndex (0,2,5),true,(182577/500000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (2,4,5),false,(677081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[230, 239, 16, 269, 12, 17, 20],⟨areaIndex (3,7,8),true,(8663/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[228, 18, 253, 257, 7, 20],⟨areaIndex (2,6,7),true,(29789/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[229, 19, 254, 258, 252, 6, 4],⟨areaIndex (5,6,7),true,(53197/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[193, 23, 90, 259, 10, 250],⟨areaIndex (3,4,7),true,(137139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[228, 14, 252, 256, 5, 12, 28],⟨areaIndex (0,5,7),true,(208991/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[189, 240, 4, 248, 279, 6, 219],⟨areaIndex (0,2,8),true,(24551/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[190, 241, 5, 249, 15, 1],⟨areaIndex (0,5,8),true,(22501/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[191, 242, 6, 250, 13, 257, 5],⟨areaIndex (2,6,8),true,(13901/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(13901/100000)⟩, ⟨areaIndex (0,5,8),true,(22501/125000)⟩, ⟨areaIndex (0,2,8),true,(24551/62500)⟩,
   ⟨areaIndex (0,5,7),true,(208991/500000)⟩, ⟨areaIndex (3,4,7),true,(137139/1000000)⟩, ⟨areaIndex (5,6,7),true,(53197/250000)⟩,
   ⟨areaIndex (2,6,7),true,(29789/250000)⟩, ⟨areaIndex (3,7,8),true,(8663/50000)⟩, ⟨areaIndex (2,4,5),false,(677081/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(182577/500000)⟩, ⟨areaIndex (4,5,6),true,(317891/1000000)⟩, ⟨areaIndex (3,5,9),true,(388907/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[192, 243, 7, 251, 12, 5],⟨areaIndex (5,6,8),true,(119317/1000000)⟩⟩, .regular ⟨.polynomial 44,[23, 2, 252],⟨areaIndex (0,3,5),true,(51519/100000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 277, 244],⟨areaIndex (0,5,9),true,(301991/500000)⟩⟩, .regular ⟨.polynomial 2,[267, 263, 7],⟨areaIndex (2,3,4),true,(323139/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[268, 10, 254],⟨areaIndex (2,3,6),true,(76289/250000)⟩⟩, .regular ⟨.polynomial 45,[256, 24, 4],⟨areaIndex (3,5,6),true,(405449/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[257, 13, 249],⟨areaIndex (3,5,7),true,(17963/50000)⟩⟩, .regular ⟨.polynomial 5,[3, 265, 2, 268, 205],⟨areaIndex (2,4,6),true,(57307/250000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 268, 272, 0, 243],⟨areaIndex (2,6,7),true,(23837/200000)⟩⟩, .regular ⟨.polynomial 50,[5, 2, 273, 264, 207],⟨areaIndex (3,4,7),true,(13753/100000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 253, 13, 261, 202],⟨areaIndex (0,5,8),true,(45043/250000)⟩⟩, .regular ⟨.polynomial 48,[5, 254, 262, 16, 203],⟨areaIndex (5,6,8),true,(59683/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(59683/500000)⟩, ⟨areaIndex (0,5,8),true,(45043/250000)⟩, ⟨areaIndex (3,4,7),true,(13753/100000)⟩,
   ⟨areaIndex (2,6,7),true,(23837/200000)⟩, ⟨areaIndex (2,4,6),true,(57307/250000)⟩, ⟨areaIndex (3,5,7),true,(17963/50000)⟩,
   ⟨areaIndex (3,5,6),true,(405449/1000000)⟩, ⟨areaIndex (2,3,6),true,(76289/250000)⟩, ⟨areaIndex (2,3,4),true,(323139/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(301991/500000)⟩, ⟨areaIndex (0,3,5),true,(51519/100000)⟩, ⟨areaIndex (5,6,8),true,(119317/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 38,[8, 1, 267, 14, 115, 289, 20],⟨areaIndex (0,3,8),true,(243287/1000000)⟩⟩, .regular ⟨.polynomial 51,[264, 26, 254, 9, 24, 272, 21],⟨areaIndex (3,8,9),true,(203421/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[298, 257, 286, 3, 124, 265, 250],⟨areaIndex (0,3,7),true,(2467/15625)⟩⟩, .regular ⟨.polynomial 16,[11, 3, 270, 15, 118, 211, 23],⟨areaIndex (3,6,8),true,(193661/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 258, 271, 272, 277, 265, 214],⟨areaIndex (4,7,9),true,(102431/1000000)⟩⟩, .regular ⟨.polynomial 49,[4, 6, 268],⟨areaIndex (0,3,5),true,(516459/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[295, 7, 265],⟨areaIndex (0,4,5),true,(91543/250000)⟩⟩, .regular ⟨.polynomial 21,[283, 279, 9],⟨areaIndex (2,3,4),true,(32353/100000)⟩⟩,
   .regular ⟨.polynomial 22,[284, 11, 270],⟨areaIndex (2,3,6),true,(61037/200000)⟩⟩, .regular ⟨.polynomial 23,[281, 277, 4],⟨areaIndex (2,4,9),true,(288431/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[273, 6, 10],⟨areaIndex (3,5,6),true,(406027/1000000)⟩⟩, .regular ⟨.polynomial 26,[274, 9, 264],⟨areaIndex (3,5,9),true,(389421/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(389421/1000000)⟩, ⟨areaIndex (3,5,6),true,(406027/1000000)⟩, ⟨areaIndex (2,4,9),true,(288431/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(61037/200000)⟩, ⟨areaIndex (2,3,4),true,(32353/100000)⟩, ⟨areaIndex (0,4,5),true,(91543/250000)⟩,
   ⟨areaIndex (0,3,5),true,(516459/1000000)⟩, ⟨areaIndex (4,7,9),true,(102431/1000000)⟩, ⟨areaIndex (3,6,8),true,(193661/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(2467/15625)⟩, ⟨areaIndex (3,8,9),true,(203421/1000000)⟩, ⟨areaIndex (0,3,8),true,(243287/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 42,[271, 220, 12],⟨areaIndex (4,5,6),true,(159097/500000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (0,2,5),true,(91543/250000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (2,4,5),false,(67647/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[265, 274, 16, 304, 12, 17, 20],⟨areaIndex (3,7,8),true,(34771/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[263, 18, 288, 292, 7, 20],⟨areaIndex (2,6,7),true,(14899/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[264, 19, 289, 293, 287, 6, 4],⟨areaIndex (5,6,7),true,(213041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[228, 23, 125, 294, 10, 285],⟨areaIndex (3,4,7),true,(27537/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[263, 14, 287, 291, 5, 12, 28],⟨areaIndex (0,5,7),true,(52413/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[224, 275, 4, 283, 314, 6, 254],⟨areaIndex (0,2,8),true,(196641/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[225, 276, 5, 284, 15, 1],⟨areaIndex (0,5,8),true,(180673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[226, 277, 6, 285, 13, 292, 5],⟨areaIndex (2,6,8),true,(8689/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[227, 278, 7, 286, 12, 5],⟨areaIndex (5,6,8),true,(119527/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(119527/1000000)⟩, ⟨areaIndex (2,6,8),true,(8689/62500)⟩, ⟨areaIndex (0,5,8),true,(180673/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(196641/500000)⟩, ⟨areaIndex (0,5,7),true,(52413/125000)⟩, ⟨areaIndex (3,4,7),true,(27537/200000)⟩,
   ⟨areaIndex (5,6,7),true,(213041/1000000)⟩, ⟨areaIndex (2,6,7),true,(14899/125000)⟩, ⟨areaIndex (3,7,8),true,(34771/200000)⟩,
   ⟨areaIndex (2,4,5),false,(67647/100000)⟩, ⟨areaIndex (0,2,5),true,(91543/250000)⟩, ⟨areaIndex (4,5,6),true,(159097/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 44,[23, 2, 287],⟨areaIndex (0,3,5),true,(3231/6250)⟩⟩, .regular ⟨.polynomial 0,[5, 312, 279],⟨areaIndex (0,5,9),true,(75663/125000)⟩⟩,
   .regular ⟨.polynomial 2,[302, 298, 7],⟨areaIndex (2,3,4),true,(64737/200000)⟩⟩, .regular ⟨.polynomial 31,[303, 10, 289],⟨areaIndex (2,3,6),true,(38149/125000)⟩⟩,
   .regular ⟨.polynomial 45,[291, 24, 4],⟨areaIndex (3,5,6),true,(101547/250000)⟩⟩, .regular ⟨.polynomial 46,[292, 13, 284],⟨areaIndex (3,5,7),true,(71971/200000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 300, 2, 303, 240],⟨areaIndex (2,4,6),true,(229307/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 303, 307, 0, 278],⟨areaIndex (2,6,7),true,(119211/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 2, 308, 299, 242],⟨areaIndex (3,4,7),true,(68979/500000)⟩⟩, .regular ⟨.polynomial 47,[8, 288, 13, 296, 237],⟨areaIndex (0,5,8),true,(180769/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[5, 289, 297, 16, 238],⟨areaIndex (5,6,8),true,(59779/500000)⟩⟩, .regular ⟨.polynomial 38,[8, 1, 302, 14, 150, 324, 20],⟨areaIndex (0,3,8),true,(122001/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(122001/500000)⟩, ⟨areaIndex (5,6,8),true,(59779/500000)⟩, ⟨areaIndex (0,5,8),true,(180769/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(68979/500000)⟩, ⟨areaIndex (2,6,7),true,(119211/1000000)⟩, ⟨areaIndex (2,4,6),true,(229307/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(71971/200000)⟩, ⟨areaIndex (3,5,6),true,(101547/250000)⟩, ⟨areaIndex (2,3,6),true,(38149/125000)⟩,
   ⟨areaIndex (2,3,4),true,(64737/200000)⟩, ⟨areaIndex (0,5,9),true,(75663/125000)⟩, ⟨areaIndex (0,3,5),true,(3231/6250)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 51,[299, 26, 289, 9, 24, 307, 21],⟨areaIndex (3,8,9),true,(203849/1000000)⟩⟩, .regular ⟨.polynomial 41,[333, 292, 321, 3, 159, 300, 285],⟨areaIndex (0,3,7),true,(79021/500000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 3, 305, 15, 153, 246, 23],⟨areaIndex (3,6,8),true,(97013/500000)⟩⟩, .regular ⟨.polynomial 17,[12, 293, 306, 307, 312, 300, 249],⟨areaIndex (4,7,9),true,(102487/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[4, 6, 303],⟨areaIndex (0,3,5),true,(517771/1000000)⟩⟩, .regular ⟨.polynomial 18,[330, 7, 300],⟨areaIndex (0,4,5),true,(366769/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[318, 314, 9],⟨areaIndex (2,3,4),true,(161979/500000)⟩⟩, .regular ⟨.polynomial 22,[319, 11, 305],⟨areaIndex (2,3,6),true,(305211/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[316, 312, 4],⟨areaIndex (2,4,9),true,(288487/1000000)⟩⟩, .regular ⟨.polynomial 24,[308, 6, 10],⟨areaIndex (3,5,6),true,(50823/125000)⟩⟩,
   .regular ⟨.polynomial 26,[309, 9, 299],⟨areaIndex (3,5,9),true,(389849/1000000)⟩⟩, .regular ⟨.polynomial 42,[306, 255, 12],⟨areaIndex (4,5,6),true,(159193/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(159193/500000)⟩, ⟨areaIndex (3,5,9),true,(389849/1000000)⟩, ⟨areaIndex (3,5,6),true,(50823/125000)⟩,
   ⟨areaIndex (2,4,9),true,(288487/1000000)⟩, ⟨areaIndex (2,3,6),true,(305211/1000000)⟩, ⟨areaIndex (2,3,4),true,(161979/500000)⟩,
   ⟨areaIndex (0,4,5),true,(366769/1000000)⟩, ⟨areaIndex (0,3,5),true,(517771/1000000)⟩, ⟨areaIndex (4,7,9),true,(102487/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(97013/500000)⟩, ⟨areaIndex (0,3,7),true,(79021/500000)⟩, ⟨areaIndex (3,8,9),true,(203849/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 27,[6],⟨areaIndex (0,2,5),true,(366769/1000000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (2,4,5),false,(338021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[300, 309, 16, 339, 12, 17, 20],⟨areaIndex (3,7,8),true,(174267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[298, 18, 323, 327, 7, 20],⟨areaIndex (2,6,7),true,(23843/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[299, 19, 324, 328, 322, 6, 4],⟨areaIndex (5,6,7),true,(26651/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[263, 23, 160, 329, 10, 320],⟨areaIndex (3,4,7),true,(138067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[298, 14, 322, 326, 5, 12, 28],⟨areaIndex (0,5,7),true,(420063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[259, 310, 4, 318, 349, 6, 289],⟨areaIndex (0,2,8),true,(12299/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[260, 311, 5, 319, 15, 1],⟨areaIndex (0,5,8),true,(181073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[261, 312, 6, 320, 13, 327, 5],⟨areaIndex (2,6,8),true,(69517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[262, 313, 7, 321, 12, 5],⟨areaIndex (5,6,8),true,(59833/500000)⟩⟩, .regular ⟨.polynomial 44,[23, 2, 322],⟨areaIndex (0,3,5),true,(20723/40000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(20723/40000)⟩, ⟨areaIndex (5,6,8),true,(59833/500000)⟩, ⟨areaIndex (2,6,8),true,(69517/500000)⟩,
   ⟨areaIndex (0,5,8),true,(181073/1000000)⟩, ⟨areaIndex (0,2,8),true,(12299/31250)⟩, ⟨areaIndex (0,5,7),true,(420063/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(138067/1000000)⟩, ⟨areaIndex (5,6,7),true,(26651/125000)⟩, ⟨areaIndex (2,6,7),true,(23843/200000)⟩,
   ⟨areaIndex (3,7,8),true,(174267/1000000)⟩, ⟨areaIndex (2,4,5),false,(338021/500000)⟩, ⟨areaIndex (0,2,5),true,(366769/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 0,[5, 347, 314],⟨areaIndex (0,5,9),true,(606063/1000000)⟩⟩, .regular ⟨.polynomial 2,[337, 333, 7],⟨areaIndex (2,3,4),true,(324067/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[338, 10, 324],⟨areaIndex (2,3,6),true,(61043/200000)⟩⟩, .regular ⟨.polynomial 45,[326, 24, 4],⟨areaIndex (3,5,6),true,(101673/250000)⟩⟩,
   .regular ⟨.polynomial 46,[327, 13, 319],⟨areaIndex (3,5,7),true,(360267/1000000)⟩⟩, .regular ⟨.polynomial 5,[3, 335, 2, 338, 275],⟨areaIndex (2,4,6),true,(229361/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 338, 342, 0, 313],⟨areaIndex (2,6,7),true,(29807/250000)⟩⟩, .regular ⟨.polynomial 50,[5, 2, 343, 334, 277],⟨areaIndex (3,4,7),true,(138257/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 323, 13, 331, 272],⟨areaIndex (0,5,8),true,(181131/1000000)⟩⟩, .regular ⟨.polynomial 48,[5, 324, 332, 16, 273],⟨areaIndex (5,6,8),true,(119687/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 1, 337, 14, 185, 359, 20],⟨areaIndex (0,3,8),true,(244471/1000000)⟩⟩, .regular ⟨.polynomial 51,[334, 26, 324, 9, 24, 342, 21],⟨areaIndex (3,8,9),true,(20417/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(20417/100000)⟩, ⟨areaIndex (0,3,8),true,(244471/1000000)⟩, ⟨areaIndex (5,6,8),true,(119687/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(181131/1000000)⟩, ⟨areaIndex (3,4,7),true,(138257/1000000)⟩, ⟨areaIndex (2,6,7),true,(29807/250000)⟩,
   ⟨areaIndex (2,4,6),true,(229361/1000000)⟩, ⟨areaIndex (3,5,7),true,(360267/1000000)⟩, ⟨areaIndex (3,5,6),true,(101673/250000)⟩,
   ⟨areaIndex (2,3,6),true,(61043/200000)⟩, ⟨areaIndex (2,3,4),true,(324067/1000000)⟩, ⟨areaIndex (0,5,9),true,(606063/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 41,[368, 327, 356, 3, 194, 335, 320],⟨areaIndex (0,3,7),true,(31627/200000)⟩⟩, .regular ⟨.polynomial 16,[11, 3, 340, 15, 188, 281, 23],⟨areaIndex (3,6,8),true,(194279/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 328, 341, 342, 347, 335, 284],⟨areaIndex (4,7,9),true,(51263/500000)⟩⟩, .regular ⟨.polynomial 49,[4, 6, 338],⟨areaIndex (0,3,5),true,(259301/500000)⟩⟩,
   .regular ⟨.polynomial 18,[365, 7, 335],⟨areaIndex (0,4,5),true,(367131/1000000)⟩⟩, .regular ⟨.polynomial 21,[353, 349, 9],⟨areaIndex (2,3,4),true,(324257/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[354, 11, 340],⟨areaIndex (2,3,6),true,(76307/250000)⟩⟩, .regular ⟨.polynomial 23,[351, 347, 4],⟨areaIndex (2,4,9),true,(144263/500000)⟩⟩,
   .regular ⟨.polynomial 24,[343, 6, 10],⟨areaIndex (3,5,6),true,(203483/500000)⟩⟩, .regular ⟨.polynomial 26,[344, 9, 334],⟨areaIndex (3,5,9),true,(39017/100000)⟩⟩,
   .regular ⟨.polynomial 42,[341, 290, 12],⟨areaIndex (4,5,6),true,(63703/200000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (0,2,5),true,(367131/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(367131/1000000)⟩, ⟨areaIndex (4,5,6),true,(63703/200000)⟩, ⟨areaIndex (3,5,9),true,(39017/100000)⟩,
   ⟨areaIndex (3,5,6),true,(203483/500000)⟩, ⟨areaIndex (2,4,9),true,(144263/500000)⟩, ⟨areaIndex (2,3,6),true,(76307/250000)⟩,
   ⟨areaIndex (2,3,4),true,(324257/1000000)⟩, ⟨areaIndex (0,4,5),true,(367131/1000000)⟩, ⟨areaIndex (0,3,5),true,(259301/500000)⟩,
   ⟨areaIndex (4,7,9),true,(51263/500000)⟩, ⟨areaIndex (3,6,8),true,(194279/1000000)⟩, ⟨areaIndex (0,3,7),true,(31627/200000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 29,[6],⟨areaIndex (2,4,5),false,(675743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[335, 344, 16, 374, 12, 17, 20],⟨areaIndex (3,7,8),true,(21819/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[333, 18, 358, 362, 7, 20],⟨areaIndex (2,6,7),true,(119231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[334, 19, 359, 363, 357, 6, 4],⟨areaIndex (5,6,7),true,(106661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[298, 23, 195, 364, 10, 355],⟨areaIndex (3,4,7),true,(138333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[333, 14, 357, 361, 5, 12, 28],⟨areaIndex (0,5,7),true,(420513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[294, 345, 4, 353, 14, 0],⟨areaIndex (0,5,8),true,(4533/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[295, 346, 5, 354, 10, 3],⟨areaIndex (5,6,8),true,(59881/500000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 1, 355],⟨areaIndex (0,3,5),true,(518791/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 380, 347],⟨areaIndex (0,5,9),true,(606513/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[370, 366, 5],⟨areaIndex (2,3,4),true,(324333/1000000)⟩⟩, .regular ⟨.polynomial 31,[371, 8, 357],⟨areaIndex (2,3,6),true,(305231/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(305231/1000000)⟩, ⟨areaIndex (2,3,4),true,(324333/1000000)⟩, ⟨areaIndex (0,5,9),true,(606513/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(518791/1000000)⟩, ⟨areaIndex (5,6,8),true,(59881/500000)⟩, ⟨areaIndex (0,5,8),true,(4533/25000)⟩,
   ⟨areaIndex (0,5,7),true,(420513/1000000)⟩, ⟨areaIndex (3,4,7),true,(138333/1000000)⟩, ⟨areaIndex (5,6,7),true,(106661/500000)⟩,
   ⟨areaIndex (2,6,7),true,(119231/1000000)⟩, ⟨areaIndex (3,7,8),true,(21819/125000)⟩, ⟨areaIndex (2,4,5),false,(675743/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 45,[359, 22, 4],⟨areaIndex (3,5,6),true,(407041/1000000)⟩⟩, .regular ⟨.polynomial 46,[360, 11, 352],⟨areaIndex (3,5,7),true,(45069/125000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 368, 2, 371, 308],⟨areaIndex (2,4,6),true,(114699/500000)⟩⟩, .regular ⟨.polynomial 50,[4, 1, 375, 366, 309],⟨areaIndex (3,4,7),true,(27693/200000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 355, 10, 363, 304],⟨areaIndex (0,5,8),true,(45339/250000)⟩⟩, .regular ⟨.polynomial 48,[4, 356, 364, 13, 305],⟨areaIndex (5,6,8),true,(119777/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[306, 346, 356, 7, 20, 374, 375],⟨areaIndex (3,7,9),false,(229993/1000000)⟩⟩, .regular ⟨.polynomial 51,[366, 23, 356, 8, 21, 374, 18],⟨areaIndex (3,8,9),true,(204401/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[400, 359, 388, 3, 226, 367, 352],⟨areaIndex (0,3,7),true,(158193/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 359, 372, 373, 378, 366, 315],⟨areaIndex (4,7,9),true,(102553/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[382, 378, 6],⟨areaIndex (2,3,4),true,(64893/200000)⟩⟩, .regular ⟨.polynomial 23,[379, 375, 1],⟨areaIndex (2,4,9),true,(288553/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(288553/1000000)⟩, ⟨areaIndex (2,3,4),true,(64893/200000)⟩, ⟨areaIndex (4,7,9),true,(102553/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(158193/1000000)⟩, ⟨areaIndex (3,8,9),true,(204401/1000000)⟩, ⟨areaIndex (3,7,9),false,(229993/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(119777/1000000)⟩, ⟨areaIndex (0,5,8),true,(45339/250000)⟩, ⟨areaIndex (3,4,7),true,(27693/200000)⟩,
   ⟨areaIndex (2,4,6),true,(114699/500000)⟩, ⟨areaIndex (3,5,7),true,(45069/125000)⟩, ⟨areaIndex (3,5,6),true,(407041/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 53,[312, 5, 362],⟨areaIndex (3,5,9),false,(618669/1000000)⟩⟩, .regular ⟨.polynomial 26,[372, 5, 362],⟨areaIndex (3,5,9),true,(390401/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[369, 318, 8],⟨areaIndex (4,5,6),true,(63721/200000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (2,4,5),false,(135107/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[362, 371, 11, 401, 7, 12, 14],⟨areaIndex (3,7,8),true,(174749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[317, 368, 0, 376, 6, 1, 385],⟨areaIndex (2,4,8),false,(167037/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(167037/500000)⟩, ⟨areaIndex (3,7,8),true,(174749/1000000)⟩, ⟨areaIndex (2,4,5),false,(135107/200000)⟩,
   ⟨areaIndex (4,5,6),true,(63721/200000)⟩, ⟨areaIndex (3,5,9),true,(390401/1000000)⟩, ⟨areaIndex (3,5,9),false,(618669/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(142519/500000)⟩, ⟨areaIndex (0,5,9),true,(606513/1000000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(64893/200000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,6),true,(114699/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(167037/500000)⟩,
   ⟨areaIndex (2,4,9),true,(288553/1000000)⟩, ⟨areaIndex (3,5,9),true,(390401/1000000)⟩, ⟨areaIndex (3,5,9),false,(618669/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(63721/200000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhpmmStage1
