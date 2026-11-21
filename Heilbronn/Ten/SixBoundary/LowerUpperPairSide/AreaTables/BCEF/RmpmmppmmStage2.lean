module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmppmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmppmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((42599/200000),(22967/40000)), ((118169/1000000),(14113/50000)), ((59053/125000),(176313/200000)), ((307317/500000),(907/1000)), ((118169/1000000),(14113/50000)), ((31941/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((198793/500000),(98329/125000)), ((72031/500000),(18951/40000)), ((257471/500000),(907/1000)), ((256389/500000),(852701/1000000)), ((71/100),(1)), ((6091/50000),(277777/500000))]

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
   Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(11825085613/25000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,4,9),false,(72438378227/100000000000)⟩,
   ⟨areaIndex (2,3,4),false,(169777057/200000000)⟩, ⟨areaIndex (1,4,9),false,(881831/1000000)⟩, ⟨areaIndex (1,4,5),false,(14113/50000)⟩,
   ⟨areaIndex (1,3,9),false,(34619803229/50000000000)⟩, ⟨areaIndex (1,3,5),false,(989010283/1000000000)⟩, ⟨areaIndex (1,3,4),false,(881831/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(162737133149/250000000000)⟩, ⟨areaIndex (1,2,7),false,(3616779399/10000000000)⟩, ⟨areaIndex (1,2,4),false,(190849/250000)⟩,
   ⟨areaIndex (1,2,3),false,(173100043/250000000)⟩, ⟨areaIndex (0,4,9),false,(1625480111/2000000000)⟩, ⟨areaIndex (0,3,5),false,(157401/200000)⟩,
   ⟨areaIndex (0,3,4),false,(739543721009/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(70672249087/125000000000)⟩, ⟨areaIndex (0,1,9),false,(571974575051/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(14113/50000)⟩, ⟨areaIndex (0,1,3),false,(1336236369/2000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(118169/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(15799831491/25000000000)⟩, ⟨areaIndex (1,3,4),true,(35887/50000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(47541/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(304536174949/1000000000000)⟩,
   ⟨areaIndex (0,4,8),true,(14065842839/100000000000)⟩, ⟨areaIndex (0,4,7),true,(3623324521/20000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(663763631/2000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(2152157083/8000000000)⟩, ⟨areaIndex (0,2,3),true,(50342362867/125000000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(145105128617/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(118169/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (11825085613/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (72438378227/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (169777057/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (881831/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (14113/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (34619803229/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989010283/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (881831/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (162737133149/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (3616779399/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (190849/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (173100043/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (1625480111/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (157401/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (739543721009/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (70672249087/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (571974575051/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (14113/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (1336236369/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (118169/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (15799831491/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (35887/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (47541/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (304536174949/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (14065842839/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (3623324521/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (663763631/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (2152157083/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (50342362867/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (145105128617/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (118169/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,3,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 7 1 4 8 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 2 4 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 1 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 4 0 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 7 1 3 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 0 1 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,1,7,9)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,2,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,2,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,3,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 0 7 1 3 4 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 1 3 4 5 8 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 4 8 0 2 3 5

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 7 9 0 1 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,2,3,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,4,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,5,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 8 9 1 3 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (2,5,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 3 7 0 1 4 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,5,8) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 4 7 1 2 3 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 8 9 0 1 3 4

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,4,7,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,4,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def terms49 : SignedPoly := [((1),[(4,5,9),(4,7,9)]), ((-1023/1000),[(4,5,9)]), ((1023/1000),[(4,5,7)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 7) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   clause49_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[17, 46, 37],⟨areaIndex (0,1,7),false,(15439/40000)⟩⟩, .regular ⟨.polynomial 1,[9, 41, 28],⟨areaIndex (1,4,8),false,(695831/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[64, 52, 62, 57, 20],⟨areaIndex (0,2,5),true,(119279/1000000)⟩⟩, .regular ⟨.polynomial 3,[64, 42, 60, 46, 7],⟨areaIndex (0,1,3),true,(26447/100000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 31, 55, 47, 19],⟨areaIndex (1,3,8),true,(30879/250000)⟩⟩, .regular ⟨.polynomial 5,[61, 32, 56, 40, 20],⟨areaIndex (2,3,8),true,(68959/500000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 34, 56, 41, 21],⟨areaIndex (2,4,5),true,(60551/500000)⟩⟩, .regular ⟨.polynomial 7,[52, 34, 50, 38, 10],⟨areaIndex (1,4,8),true,(25673/100000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 54, 28, 67, 44, 57, 12],⟨areaIndex (0,7,8),true,(47101/500000)⟩⟩, .regular ⟨.polynomial 9,[41, 4, 39, 52, 40, 50, 21],⟨areaIndex (4,7,8),true,(150467/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 65, 56, 55, 67, 42, 12],⟨areaIndex (0,1,7),true,(94771/1000000)⟩⟩, .regular ⟨.polynomial 11,[63, 42, 36, 66, 62, 4, 14],⟨areaIndex (0,5,8),true,(134437/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(134437/1000000)⟩, ⟨areaIndex (0,1,7),true,(94771/1000000)⟩, ⟨areaIndex (4,7,8),true,(150467/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(47101/500000)⟩, ⟨areaIndex (1,4,8),true,(25673/100000)⟩, ⟨areaIndex (2,4,5),true,(60551/500000)⟩,
   ⟨areaIndex (2,3,8),true,(68959/500000)⟩, ⟨areaIndex (1,3,8),true,(30879/250000)⟩, ⟨areaIndex (0,1,3),true,(26447/100000)⟩,
   ⟨areaIndex (0,2,5),true,(119279/1000000)⟩, ⟨areaIndex (1,4,8),false,(695831/1000000)⟩, ⟨areaIndex (0,1,7),false,(15439/40000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[55, 42, 39, 56, 7, 44, 10],⟨areaIndex (2,3,7),true,(62433/500000)⟩⟩, .regular ⟨.polynomial 13,[56, 59, 66, 50, 74, 37, 32],⟨areaIndex (4,7,9),true,(20319/125000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 60, 51],⟨areaIndex (0,1,9),true,(280771/1000000)⟩⟩, .regular ⟨.polynomial 15,[69, 6, 45],⟨areaIndex (0,2,8),true,(140101/500000)⟩⟩,
   .regular ⟨.polynomial 16,[67, 4, 41],⟨areaIndex (0,3,5),true,(320437/1000000)⟩⟩, .regular ⟨.polynomial 17,[61, 58, 4],⟨areaIndex (1,2,3),true,(155433/500000)⟩⟩,
   .regular ⟨.polynomial 18,[21, 5, 50],⟨areaIndex (3,4,7),false,(31551/50000)⟩⟩, .regular ⟨.polynomial 19,[51, 49, 9],⟨areaIndex (2,4,8),true,(336467/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (1,2,5),true,(155433/500000)⟩⟩, .regular ⟨.polynomial 21,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 21,[56],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 22,[58],⟨areaIndex (2,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(155433/500000)⟩, ⟨areaIndex (2,4,8),true,(336467/1000000)⟩, ⟨areaIndex (3,4,7),false,(31551/50000)⟩,
   ⟨areaIndex (1,2,3),true,(155433/500000)⟩, ⟨areaIndex (0,3,5),true,(320437/1000000)⟩, ⟨areaIndex (0,2,8),true,(140101/500000)⟩,
   ⟨areaIndex (0,1,9),true,(280771/1000000)⟩, ⟨areaIndex (4,7,9),true,(20319/125000)⟩, ⟨areaIndex (2,3,7),true,(62433/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,0,2, true⟩,[41, 61, 70, 13, 86, 40],⟨areaIndex (0,2,7),false,(183201/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[42, 62, 71, 14, 86, 29],⟨areaIndex (1,4,7),false,(35991/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[43, 63, 72, 15, 79, 69, 52],⟨areaIndex (3,4,7),true,(71787/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[43, 56, 73, 81, 78, 21, 50],⟨areaIndex (3,7,8),true,(25097/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[43, 55, 76, 79, 89, 36],⟨areaIndex (1,4,8),false,(129037/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[44, 56, 77, 80, 84, 32],⟨areaIndex (2,4,8),false,(150389/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[44, 55, 18, 81, 90, 37],⟨areaIndex (1,5,8),false,(744279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[43, 18, 72, 75, 89, 15, 82],⟨areaIndex (0,7,8),true,(6377/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[35, 5, 64, 19, 11, 74, 70],⟨areaIndex (1,5,7),true,(255939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[36, 60, 13, 27, 95, 29, 94],⟨areaIndex (0,1,8),true,(165053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[37, 61, 14, 28, 89, 87],⟨areaIndex (0,4,8),true,(80509/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[38, 62, 15, 29, 32, 18, 85],⟨areaIndex (0,5,8),true,(93013/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(93013/500000)⟩, ⟨areaIndex (0,4,8),true,(80509/500000)⟩, ⟨areaIndex (0,1,8),true,(165053/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(255939/1000000)⟩, ⟨areaIndex (0,7,8),true,(6377/50000)⟩, ⟨areaIndex (1,5,8),false,(744279/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(150389/250000)⟩, ⟨areaIndex (1,4,8),false,(129037/200000)⟩, ⟨areaIndex (3,7,8),true,(25097/250000)⟩,
   ⟨areaIndex (3,4,7),true,(71787/200000)⟩, ⟨areaIndex (1,4,7),false,(35991/62500)⟩, ⟨areaIndex (0,2,7),false,(183201/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[39, 63, 16, 30, 15, 78, 74],⟨areaIndex (1,5,8),true,(342941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[40, 64, 17, 31, 13, 14],⟨areaIndex (4,5,8),false,(51257/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[8, 28, 68, 70, 73, 32],⟨areaIndex (2,3,7),true,(128613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[9, 29, 69, 71, 72, 65, 62],⟨areaIndex (3,7,9),true,(24351/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[10, 30, 70, 72, 16, 2],⟨areaIndex (4,5,7),false,(251007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,8, false⟩,[11, 31, 71, 73, 11],⟨areaIndex (4,7,8),false,(103889/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,9, false⟩,[12, 32, 72, 74, 44, 62],⟨areaIndex (4,7,9),false,(121507/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[45, 29, 72, 75, 105, 104, 28],⟨areaIndex (0,1,7),true,(60169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[25, 34, 16, 71, 21, 3],⟨areaIndex (4,5,8),false,(49843/200000)⟩⟩, .regular ⟨.polynomial 23,[75, 17],⟨areaIndex (2,3,4),true,(350119/500000)⟩⟩,
   .regular ⟨.polynomial 24,[76, 18],⟨areaIndex (2,3,5),true,(350119/500000)⟩⟩, .regular ⟨.polynomial 0,[3, 93, 84],⟨areaIndex (0,1,9),true,(153169/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(153169/500000)⟩, ⟨areaIndex (2,3,5),true,(350119/500000)⟩, ⟨areaIndex (2,3,4),true,(350119/500000)⟩,
   ⟨areaIndex (4,5,8),false,(49843/200000)⟩, ⟨areaIndex (0,1,7),true,(60169/500000)⟩, ⟨areaIndex (4,7,9),false,(121507/250000)⟩,
   ⟨areaIndex (4,7,8),false,(103889/250000)⟩, ⟨areaIndex (4,5,7),false,(251007/1000000)⟩, ⟨areaIndex (3,7,9),true,(24351/200000)⟩,
   ⟨areaIndex (2,3,7),true,(128613/1000000)⟩, ⟨areaIndex (4,5,8),false,(51257/200000)⟩, ⟨areaIndex (1,5,8),true,(342941/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[102, 16, 78],⟨areaIndex (0,2,8),true,(15677/50000)⟩⟩, .regular ⟨.polynomial 26,[100, 14, 76],⟨areaIndex (0,3,4),true,(173509/500000)⟩⟩,
   .regular ⟨.polynomial 27,[101, 14, 75],⟨areaIndex (0,3,5),true,(186013/500000)⟩⟩, .regular ⟨.polynomial 28,[95, 92, 12],⟨areaIndex (1,2,3),true,(314613/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[93, 89, 12],⟨areaIndex (1,3,9),true,(61551/200000)⟩⟩, .regular ⟨.polynomial 3,[114, 0, 5, 96, 57],⟨areaIndex (0,1,3),true,(11623/40000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 47, 33, 8, 32],⟨areaIndex (1,2,4),true,(282007/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 82, 106, 98, 70],⟨areaIndex (1,3,8),true,(63399/500000)⟩⟩,
   .regular ⟨.polynomial 5,[112, 83, 107, 10, 71],⟨areaIndex (2,3,8),true,(69351/500000)⟩⟩, .regular ⟨.polynomial 31,[2, 85, 95, 11, 65],⟨areaIndex (2,4,5),true,(4943/40000)⟩⟩,
   .regular ⟨.polynomial 32,[118, 11, 7, 37, 65],⟨areaIndex (0,2,5),true,(182781/1000000)⟩⟩, .regular ⟨.polynomial 33,[102, 105, 85, 15, 6, 108, 63],⟨areaIndex (0,3,7),true,(88497/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(88497/500000)⟩, ⟨areaIndex (0,2,5),true,(182781/1000000)⟩, ⟨areaIndex (2,4,5),true,(4943/40000)⟩,
   ⟨areaIndex (2,3,8),true,(69351/500000)⟩, ⟨areaIndex (1,3,8),true,(63399/500000)⟩, ⟨areaIndex (1,2,4),true,(282007/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(11623/40000)⟩, ⟨areaIndex (1,3,9),true,(61551/200000)⟩, ⟨areaIndex (1,2,3),true,(314613/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(186013/500000)⟩, ⟨areaIndex (0,3,4),true,(173509/500000)⟩, ⟨areaIndex (0,2,8),true,(15677/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 9,[92, 4, 90, 103, 40, 101, 72],⟨areaIndex (4,7,8),true,(158627/1000000)⟩⟩, .regular ⟨.polynomial 34,[83, 8, 81, 103, 82, 5, 69],⟨areaIndex (5,8,9),true,(703/6250)⟩⟩,
   .regular ⟨.polynomial 11,[11, 42, 87, 117, 113, 4, 65],⟨areaIndex (0,5,8),true,(47617/250000)⟩⟩, .regular ⟨.polynomial 12,[106, 93, 90, 107, 7, 95, 34],⟨areaIndex (2,3,7),true,(135141/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[120, 86, 13, 44, 5, 91, 42],⟨areaIndex (0,4,8),true,(99023/500000)⟩⟩, .regular ⟨.polynomial 13,[108, 111, 15, 102, 126, 25, 84],⟨areaIndex (4,7,9),true,(33949/200000)⟩⟩,
   .regular ⟨.polynomial 36,[108, 112, 15, 103, 126, 26, 85],⟨areaIndex (5,7,9),true,(4897/31250)⟩⟩, .regular ⟨.polynomial 37,[121, 7, 3],⟨areaIndex (0,2,3),true,(81027/200000)⟩⟩,
   .regular ⟨.polynomial 38,[119, 3, 95],⟨areaIndex (0,3,4),true,(192023/500000)⟩⟩, .regular ⟨.polynomial 16,[120, 6, 94],⟨areaIndex (0,3,5),true,(94117/250000)⟩⟩,
   .regular ⟨.polynomial 17,[114, 111, 6],⟨areaIndex (1,2,3),true,(321141/1000000)⟩⟩, .regular ⟨.polynomial 39,[38, 108, 4],⟨areaIndex (1,5,9),true,(505643/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(505643/1000000)⟩, ⟨areaIndex (1,2,3),true,(321141/1000000)⟩, ⟨areaIndex (0,3,5),true,(94117/250000)⟩,
   ⟨areaIndex (0,3,4),true,(192023/500000)⟩, ⟨areaIndex (0,2,3),true,(81027/200000)⟩, ⟨areaIndex (5,7,9),true,(4897/31250)⟩,
   ⟨areaIndex (4,7,9),true,(33949/200000)⟩, ⟨areaIndex (0,4,8),true,(99023/500000)⟩, ⟨areaIndex (2,3,7),true,(135141/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(47617/250000)⟩, ⟨areaIndex (5,8,9),true,(703/6250)⟩, ⟨areaIndex (4,7,8),true,(158627/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[75, 8, 104],⟨areaIndex (3,4,7),false,(124149/200000)⟩⟩, .regular ⟨.polynomial 19,[105, 103, 12],⟨areaIndex (2,4,8),true,(344627/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (1,2,5),true,(321141/1000000)⟩⟩, .regular ⟨.polynomial 21,[28],⟨areaIndex (3,4,5),false,(149881/500000)⟩⟩,
   .regular ⟨.polynomial 22,[30],⟨areaIndex (2,4,5),false,(149881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[94, 114, 123, 33, 8, 120, 103],⟨areaIndex (3,4,7),true,(45927/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[95, 115, 124, 34, 15, 41, 16],⟨areaIndex (5,7,8),true,(20329/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[95, 108, 125, 133, 130, 22, 102],⟨areaIndex (3,7,8),true,(100517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[95, 107, 15, 131, 12, 34],⟨areaIndex (2,3,8),true,(34751/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[95, 106, 18, 132, 37, 122, 48],⟨areaIndex (1,7,8),true,(28871/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[96, 107, 19, 133, 34, 29, 10],⟨areaIndex (1,8,9),true,(41279/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[95, 19, 124, 127, 49, 34, 134],⟨areaIndex (0,7,8),true,(27337/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(27337/200000)⟩, ⟨areaIndex (1,8,9),true,(41279/125000)⟩, ⟨areaIndex (1,7,8),true,(28871/250000)⟩,
   ⟨areaIndex (2,3,8),true,(34751/250000)⟩, ⟨areaIndex (3,7,8),true,(100517/1000000)⟩, ⟨areaIndex (5,7,8),true,(20329/125000)⟩,
   ⟨areaIndex (3,4,7),true,(45927/125000)⟩, ⟨areaIndex (2,4,5),false,(149881/500000)⟩, ⟨areaIndex (3,4,5),false,(149881/500000)⟩,
   ⟨areaIndex (1,2,5),true,(321141/1000000)⟩, ⟨areaIndex (2,4,8),true,(344627/1000000)⟩, ⟨areaIndex (3,4,7),false,(124149/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[93, 114, 2, 128, 31, 117, 107],⟨areaIndex (3,7,9),true,(123681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[88, 7, 117, 21, 10, 127, 123],⟨areaIndex (1,5,7),true,(262311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[89, 113, 12, 5, 148, 32, 147],⟨areaIndex (0,1,8),true,(44333/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[90, 114, 13, 6, 28, 17, 137],⟨areaIndex (0,5,8),true,(217917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[91, 115, 14, 7, 100, 99],⟨areaIndex (1,2,8),false,(32547/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[59, 28, 119, 121, 12, 44],⟨areaIndex (4,5,7),false,(49121/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[92, 24, 119, 122, 152, 151, 42],⟨areaIndex (0,1,7),true,(6181/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[18, 30, 11, 118, 15, 1],⟨areaIndex (4,5,8),false,(60777/250000)⟩⟩,
   .regular ⟨.polynomial 23,[122, 12],⟨areaIndex (2,3,4),true,(700367/1000000)⟩⟩, .regular ⟨.polynomial 24,[123, 13],⟨areaIndex (2,3,5),true,(700367/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 140, 131],⟨areaIndex (0,1,9),true,(15481/50000)⟩⟩, .regular ⟨.polynomial 25,[149, 11, 125],⟨areaIndex (0,2,8),true,(64537/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(64537/200000)⟩, ⟨areaIndex (0,1,9),true,(15481/50000)⟩, ⟨areaIndex (2,3,5),true,(700367/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(700367/1000000)⟩, ⟨areaIndex (4,5,8),false,(60777/250000)⟩, ⟨areaIndex (0,1,7),true,(6181/50000)⟩,
   ⟨areaIndex (4,5,7),false,(49121/200000)⟩, ⟨areaIndex (1,2,8),false,(32547/50000)⟩, ⟨areaIndex (0,5,8),true,(217917/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(44333/250000)⟩, ⟨areaIndex (1,5,7),true,(262311/1000000)⟩, ⟨areaIndex (3,7,9),true,(123681/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[147, 8, 121],⟨areaIndex (0,3,5),true,(403917/1000000)⟩⟩, .regular ⟨.polynomial 29,[138, 134, 12],⟨areaIndex (1,3,9),true,(309681/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[159, 0, 3, 141, 102],⟨areaIndex (0,1,3),true,(4586/15625)⟩⟩, .regular ⟨.polynomial 30,[28, 41, 24, 6, 77],⟨areaIndex (1,2,4),true,(72933/250000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 132, 36, 42, 103],⟨areaIndex (2,5,7),true,(96401/1000000)⟩⟩, .regular ⟨.polynomial 4,[2, 128, 152, 144, 116],⟨areaIndex (1,3,8),true,(127167/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[34, 129, 153, 9, 117],⟨areaIndex (2,3,8),true,(6951/50000)⟩⟩, .regular ⟨.polynomial 31,[3, 131, 141, 10, 111],⟨areaIndex (2,4,5),true,(62309/500000)⟩⟩,
   .regular ⟨.polynomial 32,[164, 10, 7, 29, 111],⟨areaIndex (0,2,5),true,(197013/1000000)⟩⟩, .regular ⟨.polynomial 33,[148, 151, 131, 14, 7, 154, 109],⟨areaIndex (0,3,7),true,(44607/250000)⟩⟩,
   .regular ⟨.polynomial 9,[138, 4, 136, 149, 32, 147, 118],⟨areaIndex (4,7,8),true,(39943/250000)⟩⟩, .regular ⟨.polynomial 12,[150, 137, 134, 151, 5, 139, 78],⟨areaIndex (2,3,7),true,(67597/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(67597/500000)⟩, ⟨areaIndex (4,7,8),true,(39943/250000)⟩, ⟨areaIndex (0,3,7),true,(44607/250000)⟩,
   ⟨areaIndex (0,2,5),true,(197013/1000000)⟩, ⟨areaIndex (2,4,5),true,(62309/500000)⟩, ⟨areaIndex (2,3,8),true,(6951/50000)⟩,
   ⟨areaIndex (1,3,8),true,(127167/1000000)⟩, ⟨areaIndex (2,5,7),true,(96401/1000000)⟩, ⟨areaIndex (1,2,4),true,(72933/250000)⟩,
   ⟨areaIndex (0,1,3),true,(4586/15625)⟩, ⟨areaIndex (1,3,9),true,(309681/1000000)⟩, ⟨areaIndex (0,3,5),true,(403917/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[40, 130, 11, 34, 3, 135, 86],⟨areaIndex (0,4,8),true,(43043/200000)⟩⟩, .regular ⟨.polynomial 13,[152, 155, 40, 146, 170, 24, 128],⟨areaIndex (4,7,9),true,(4381/25000)⟩⟩,
   .regular ⟨.polynomial 36,[152, 156, 13, 147, 170, 25, 129],⟨areaIndex (5,7,9),true,(161411/1000000)⟩⟩, .regular ⟨.polynomial 41,[139, 28, 149, 134, 153, 131, 119],⟨areaIndex (5,8,9),true,(5697/50000)⟩⟩,
   .regular ⟨.polynomial 37,[166, 6, 4],⟨areaIndex (0,2,3),true,(203311/500000)⟩⟩, .regular ⟨.polynomial 38,[164, 4, 140],⟨areaIndex (0,3,4),true,(80243/200000)⟩⟩,
   .regular ⟨.polynomial 17,[158, 155, 6],⟨areaIndex (1,2,3),true,(160597/500000)⟩⟩, .regular ⟨.polynomial 39,[29, 152, 4],⟨areaIndex (1,5,9),true,(258361/500000)⟩⟩,
   .regular ⟨.polynomial 18,[119, 8, 148],⟨areaIndex (3,4,7),false,(155173/250000)⟩⟩, .regular ⟨.polynomial 19,[149, 147, 10],⟨areaIndex (2,4,8),true,(86443/250000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 148, 39],⟨areaIndex (2,5,8),true,(352033/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(160597/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(160597/500000)⟩, ⟨areaIndex (2,5,8),true,(352033/1000000)⟩, ⟨areaIndex (2,4,8),true,(86443/250000)⟩,
   ⟨areaIndex (3,4,7),false,(155173/250000)⟩, ⟨areaIndex (1,5,9),true,(258361/500000)⟩, ⟨areaIndex (1,2,3),true,(160597/500000)⟩,
   ⟨areaIndex (0,3,4),true,(80243/200000)⟩, ⟨areaIndex (0,2,3),true,(203311/500000)⟩, ⟨areaIndex (5,8,9),true,(5697/50000)⟩,
   ⟨areaIndex (5,7,9),true,(161411/1000000)⟩, ⟨areaIndex (4,7,9),true,(4381/25000)⟩, ⟨areaIndex (0,4,8),true,(43043/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 21,[26],⟨areaIndex (3,4,5),false,(299633/1000000)⟩⟩, .regular ⟨.polynomial 22,[28],⟨areaIndex (2,4,5),false,(299633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[139, 159, 168, 31, 8, 165, 148],⟨areaIndex (3,4,7),true,(11569/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[139, 152, 169, 177, 174, 20, 146],⟨areaIndex (3,7,8),true,(100569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[140, 153, 170, 178, 36, 5, 12],⟨areaIndex (5,7,8),true,(170207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[140, 152, 16, 176, 12, 32],⟨areaIndex (2,3,8),true,(139207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[140, 151, 38, 177, 35, 167, 40],⟨areaIndex (1,7,8),true,(933/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[141, 152, 39, 178, 32, 29, 11],⟨areaIndex (1,8,9),true,(33411/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[140, 20, 169, 172, 41, 32, 179],⟨areaIndex (0,7,8),true,(35079/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[40, 159, 2, 173, 31, 162, 152],⟨areaIndex (3,7,9),true,(123957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[133, 7, 162, 22, 10, 172, 168],⟨areaIndex (1,5,7),true,(131501/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[134, 158, 13, 5, 193, 32, 192],⟨areaIndex (0,1,8),true,(178797/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(178797/1000000)⟩, ⟨areaIndex (1,5,7),true,(131501/500000)⟩, ⟨areaIndex (3,7,9),true,(123957/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(35079/250000)⟩, ⟨areaIndex (1,8,9),true,(33411/100000)⟩, ⟨areaIndex (1,7,8),true,(933/8000)⟩,
   ⟨areaIndex (2,3,8),true,(139207/1000000)⟩, ⟨areaIndex (5,7,8),true,(170207/1000000)⟩, ⟨areaIndex (3,7,8),true,(100569/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(11569/31250)⟩, ⟨areaIndex (2,4,5),false,(299633/1000000)⟩, ⟨areaIndex (3,4,5),false,(299633/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[135, 159, 14, 6, 27, 35, 182],⟨areaIndex (0,5,8),true,(231039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[136, 160, 15, 7, 145, 144],⟨areaIndex (1,2,8),false,(162711/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[104, 27, 164, 166, 12, 42],⟨areaIndex (4,5,7),false,(61143/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[137, 25, 164, 167, 197, 196, 40],⟨areaIndex (0,1,7),true,(62021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[19, 29, 12, 163, 15, 1],⟨areaIndex (4,5,8),false,(48567/200000)⟩⟩, .regular ⟨.polynomial 23,[167, 13],⟨areaIndex (2,3,4),true,(700419/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[168, 14],⟨areaIndex (2,3,5),true,(700419/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 185, 176],⟨areaIndex (0,1,9),true,(155021/500000)⟩⟩,
   .regular ⟨.polynomial 25,[194, 11, 170],⟨areaIndex (0,2,8),true,(81579/250000)⟩⟩, .regular ⟨.polynomial 27,[192, 8, 166],⟨areaIndex (0,3,5),true,(417039/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[183, 179, 12],⟨areaIndex (1,3,9),true,(309957/1000000)⟩⟩, .regular ⟨.polynomial 3,[204, 0, 3, 186, 147],⟨areaIndex (0,1,3),true,(73471/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(73471/250000)⟩, ⟨areaIndex (1,3,9),true,(309957/1000000)⟩, ⟨areaIndex (0,3,5),true,(417039/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(81579/250000)⟩, ⟨areaIndex (0,1,9),true,(155021/500000)⟩, ⟨areaIndex (2,3,5),true,(700419/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(700419/1000000)⟩, ⟨areaIndex (4,5,8),false,(48567/200000)⟩, ⟨areaIndex (0,1,7),true,(62021/500000)⟩,
   ⟨areaIndex (4,5,7),false,(61143/250000)⟩, ⟨areaIndex (1,2,8),false,(162711/250000)⟩, ⟨areaIndex (0,5,8),true,(231039/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 30,[29, 40, 24, 6, 122],⟨areaIndex (1,2,4),true,(36521/125000)⟩⟩, .regular ⟨.polynomial 40,[6, 177, 37, 41, 148],⟨areaIndex (2,5,7),true,(96581/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 173, 197, 189, 161],⟨areaIndex (1,3,8),true,(63607/500000)⟩⟩, .regular ⟨.polynomial 5,[34, 174, 198, 9, 162],⟨areaIndex (2,3,8),true,(139213/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 176, 186, 10, 156],⟨areaIndex (2,4,5),true,(124671/1000000)⟩⟩, .regular ⟨.polynomial 32,[209, 10, 7, 29, 156],⟨areaIndex (0,2,5),true,(201301/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[182, 3, 180, 193, 32, 191, 162],⟨areaIndex (4,7,8),true,(39983/250000)⟩⟩, .regular ⟨.polynomial 12,[194, 181, 178, 195, 4, 183, 122],⟨areaIndex (2,3,7),true,(135201/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[213, 22, 199, 193, 12, 29, 156],⟨areaIndex (0,3,7),true,(22361/125000)⟩⟩, .regular ⟨.polynomial 35,[40, 175, 11, 35, 3, 180, 131],⟨areaIndex (0,4,8),true,(5533/25000)⟩⟩,
   .regular ⟨.polynomial 13,[197, 200, 40, 191, 215, 24, 173],⟨areaIndex (4,7,9),true,(177679/1000000)⟩⟩, .regular ⟨.polynomial 36,[197, 201, 13, 192, 215, 25, 174],⟨areaIndex (5,7,9),true,(40819/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(40819/250000)⟩, ⟨areaIndex (4,7,9),true,(177679/1000000)⟩, ⟨areaIndex (0,4,8),true,(5533/25000)⟩,
   ⟨areaIndex (0,3,7),true,(22361/125000)⟩, ⟨areaIndex (2,3,7),true,(135201/1000000)⟩, ⟨areaIndex (4,7,8),true,(39983/250000)⟩,
   ⟨areaIndex (0,2,5),true,(201301/1000000)⟩, ⟨areaIndex (2,4,5),true,(124671/1000000)⟩, ⟨areaIndex (2,3,8),true,(139213/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(63607/500000)⟩, ⟨areaIndex (2,5,7),true,(96581/1000000)⟩, ⟨areaIndex (1,2,4),true,(36521/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 41,[184, 28, 194, 179, 198, 176, 164],⟨areaIndex (5,8,9),true,(114349/1000000)⟩⟩, .regular ⟨.polynomial 37,[211, 4, 5],⟨areaIndex (0,2,3),true,(407089/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[209, 4, 185],⟨areaIndex (0,3,4),true,(10183/25000)⟩⟩, .regular ⟨.polynomial 17,[203, 200, 7],⟨areaIndex (1,2,3),true,(321201/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[29, 197, 4],⟨areaIndex (1,5,9),true,(259639/500000)⟩⟩, .regular ⟨.polynomial 18,[164, 9, 193],⟨areaIndex (3,4,7),false,(124137/200000)⟩⟩,
   .regular ⟨.polynomial 19,[194, 192, 11],⟨areaIndex (2,4,8),true,(86483/250000)⟩⟩, .regular ⟨.polynomial 42,[17, 193, 38],⟨areaIndex (2,5,8),true,(89947/250000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(321201/1000000)⟩⟩, .regular ⟨.polynomial 21,[26],⟨areaIndex (3,4,5),false,(299581/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[28],⟨areaIndex (2,4,5),false,(299581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[184, 204, 213, 31, 8, 210, 193],⟨areaIndex (3,4,7),true,(232/625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(232/625)⟩, ⟨areaIndex (2,4,5),false,(299581/1000000)⟩, ⟨areaIndex (3,4,5),false,(299581/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(321201/1000000)⟩, ⟨areaIndex (2,5,8),true,(89947/250000)⟩, ⟨areaIndex (2,4,8),true,(86483/250000)⟩,
   ⟨areaIndex (3,4,7),false,(124137/200000)⟩, ⟨areaIndex (1,5,9),true,(259639/500000)⟩, ⟨areaIndex (1,2,3),true,(321201/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(10183/25000)⟩, ⟨areaIndex (0,2,3),true,(407089/1000000)⟩, ⟨areaIndex (5,8,9),true,(114349/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[184, 197, 214, 222, 219, 20, 191],⟨areaIndex (3,7,8),true,(100601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[185, 198, 215, 223, 36, 5, 12],⟨areaIndex (5,7,8),true,(43479/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[185, 197, 16, 221, 12, 32],⟨areaIndex (2,3,8),true,(17409/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[185, 196, 38, 222, 35, 212, 40],⟨areaIndex (1,7,8),true,(116757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[186, 197, 39, 223, 32, 29, 11],⟨areaIndex (1,8,9),true,(167351/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[185, 21, 214, 217, 41, 32, 224],⟨areaIndex (0,7,8),true,(141091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[40, 204, 2, 218, 31, 207, 197],⟨areaIndex (3,7,9),true,(124001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[178, 7, 207, 23, 10, 217, 213],⟨areaIndex (1,5,7),true,(131621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[179, 203, 13, 5, 238, 32, 237],⟨areaIndex (0,1,8),true,(11187/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[180, 204, 14, 6, 27, 35, 227],⟨areaIndex (0,5,8),true,(47383/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[181, 205, 15, 7, 190, 189],⟨areaIndex (1,2,8),false,(650831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[149, 28, 209, 211, 12, 42],⟨areaIndex (4,5,7),false,(122247/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(122247/500000)⟩, ⟨areaIndex (1,2,8),false,(650831/1000000)⟩, ⟨areaIndex (0,5,8),true,(47383/200000)⟩,
   ⟨areaIndex (0,1,8),true,(11187/62500)⟩, ⟨areaIndex (1,5,7),true,(131621/500000)⟩, ⟨areaIndex (3,7,9),true,(124001/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(141091/1000000)⟩, ⟨areaIndex (1,8,9),true,(167351/500000)⟩, ⟨areaIndex (1,7,8),true,(116757/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(17409/125000)⟩, ⟨areaIndex (5,7,8),true,(43479/250000)⟩, ⟨areaIndex (3,7,8),true,(100601/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[182, 25, 209, 212, 242, 241, 40],⟨areaIndex (0,1,7),true,(1939/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[19, 30, 12, 208, 15, 1],⟨areaIndex (4,5,8),false,(242771/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[212, 13],⟨areaIndex (2,3,4),true,(700451/1000000)⟩⟩, .regular ⟨.polynomial 24,[213, 14],⟨areaIndex (2,3,5),true,(700451/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 230, 221],⟨areaIndex (0,1,9),true,(19381/62500)⟩⟩, .regular ⟨.polynomial 25,[239, 11, 215],⟨areaIndex (0,2,8),true,(327091/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[237, 8, 211],⟨areaIndex (0,3,5),true,(84583/200000)⟩⟩, .regular ⟨.polynomial 29,[228, 224, 12],⟨areaIndex (1,3,9),true,(310001/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[249, 0, 3, 231, 192],⟨areaIndex (0,1,3),true,(146967/500000)⟩⟩, .regular ⟨.polynomial 30,[29, 40, 24, 6, 167],⟨areaIndex (1,2,4),true,(58441/200000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 222, 38, 41, 193],⟨areaIndex (2,5,7),true,(48297/500000)⟩⟩, .regular ⟨.polynomial 4,[2, 218, 242, 234, 206],⟨areaIndex (1,3,8),true,(127221/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(127221/1000000)⟩, ⟨areaIndex (2,5,7),true,(48297/500000)⟩, ⟨areaIndex (1,2,4),true,(58441/200000)⟩,
   ⟨areaIndex (0,1,3),true,(146967/500000)⟩, ⟨areaIndex (1,3,9),true,(310001/1000000)⟩, ⟨areaIndex (0,3,5),true,(84583/200000)⟩,
   ⟨areaIndex (0,2,8),true,(327091/1000000)⟩, ⟨areaIndex (0,1,9),true,(19381/62500)⟩, ⟨areaIndex (2,3,5),true,(700451/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(700451/1000000)⟩, ⟨areaIndex (4,5,8),false,(242771/1000000)⟩, ⟨areaIndex (0,1,7),true,(1939/15625)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 5,[34, 219, 243, 9, 207],⟨areaIndex (2,3,8),true,(34819/250000)⟩⟩, .regular ⟨.polynomial 31,[3, 221, 231, 10, 201],⟨areaIndex (2,4,5),true,(124679/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[254, 10, 7, 29, 201],⟨areaIndex (0,2,5),true,(40643/200000)⟩⟩, .regular ⟨.polynomial 9,[227, 3, 225, 238, 32, 236, 207],⟨areaIndex (4,7,8),true,(31991/200000)⟩⟩,
   .regular ⟨.polynomial 12,[239, 226, 223, 240, 4, 228, 167],⟨areaIndex (2,3,7),true,(67601/500000)⟩⟩, .regular ⟨.polynomial 43,[258, 22, 244, 238, 12, 29, 201],⟨areaIndex (0,3,7),true,(89633/500000)⟩⟩,
   .regular ⟨.polynomial 35,[40, 220, 11, 35, 3, 225, 176],⟨areaIndex (0,4,8),true,(111939/500000)⟩⟩, .regular ⟨.polynomial 13,[242, 245, 40, 236, 260, 24, 218],⟨areaIndex (4,7,9),true,(22317/125000)⟩⟩,
   .regular ⟨.polynomial 36,[242, 246, 13, 237, 260, 25, 219],⟨areaIndex (5,7,9),true,(1641/10000)⟩⟩, .regular ⟨.polynomial 41,[229, 28, 239, 224, 243, 221, 209],⟨areaIndex (5,8,9),true,(28603/250000)⟩⟩,
   .regular ⟨.polynomial 37,[256, 4, 5],⟨areaIndex (0,2,3),true,(101867/250000)⟩⟩, .regular ⟨.polynomial 38,[254, 4, 230],⟨areaIndex (0,3,4),true,(204939/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(204939/500000)⟩, ⟨areaIndex (0,2,3),true,(101867/250000)⟩, ⟨areaIndex (5,8,9),true,(28603/250000)⟩,
   ⟨areaIndex (5,7,9),true,(1641/10000)⟩, ⟨areaIndex (4,7,9),true,(22317/125000)⟩, ⟨areaIndex (0,4,8),true,(111939/500000)⟩,
   ⟨areaIndex (0,3,7),true,(89633/500000)⟩, ⟨areaIndex (2,3,7),true,(67601/500000)⟩, ⟨areaIndex (4,7,8),true,(31991/200000)⟩,
   ⟨areaIndex (0,2,5),true,(40643/200000)⟩, ⟨areaIndex (2,4,5),true,(124679/1000000)⟩, ⟨areaIndex (2,3,8),true,(34819/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 17,[248, 245, 7],⟨areaIndex (1,2,3),true,(160601/500000)⟩⟩, .regular ⟨.polynomial 39,[29, 242, 4],⟨areaIndex (1,5,9),true,(260171/500000)⟩⟩,
   .regular ⟨.polynomial 18,[209, 9, 238],⟨areaIndex (3,4,7),false,(155171/250000)⟩⟩, .regular ⟨.polynomial 19,[239, 237, 11],⟨areaIndex (2,4,8),true,(69191/200000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 238, 38],⟨areaIndex (2,5,8),true,(36351/100000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(160601/500000)⟩⟩,
   .regular ⟨.polynomial 21,[26],⟨areaIndex (3,4,5),false,(299549/1000000)⟩⟩, .regular ⟨.polynomial 22,[28],⟨areaIndex (2,4,5),false,(299549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[229, 249, 258, 31, 8, 255, 238],⟨areaIndex (3,4,7),true,(11613/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[229, 242, 259, 267, 264, 20, 236],⟨areaIndex (3,7,8),true,(25153/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[230, 243, 260, 268, 36, 5, 12],⟨areaIndex (5,7,8),true,(175537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[230, 242, 16, 266, 12, 32],⟨areaIndex (2,3,8),true,(34831/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(34831/250000)⟩, ⟨areaIndex (5,7,8),true,(175537/1000000)⟩, ⟨areaIndex (3,7,8),true,(25153/250000)⟩,
   ⟨areaIndex (3,4,7),true,(11613/31250)⟩, ⟨areaIndex (2,4,5),false,(299549/1000000)⟩, ⟨areaIndex (3,4,5),false,(299549/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(160601/500000)⟩, ⟨areaIndex (2,5,8),true,(36351/100000)⟩, ⟨areaIndex (2,4,8),true,(69191/200000)⟩,
   ⟨areaIndex (3,4,7),false,(155171/250000)⟩, ⟨areaIndex (1,5,9),true,(260171/500000)⟩, ⟨areaIndex (1,2,3),true,(160601/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[230, 241, 38, 267, 35, 257, 40],⟨areaIndex (1,7,8),true,(14599/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[231, 242, 39, 268, 32, 29, 11],⟨areaIndex (1,8,9),true,(83717/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[230, 21, 259, 262, 41, 32, 269],⟨areaIndex (0,7,8),true,(141233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[40, 249, 2, 263, 31, 252, 242],⟨areaIndex (3,7,9),true,(15501/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[223, 7, 252, 23, 10, 262, 258],⟨areaIndex (1,5,7),true,(131671/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[224, 8, 253, 24, 199, 249],⟨areaIndex (3,5,7),false,(162091/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[225, 249, 14, 6, 284, 33, 283],⟨areaIndex (0,1,8),true,(179019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[226, 250, 15, 7, 28, 36, 273],⟨areaIndex (0,5,8),true,(29941/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[227, 251, 16, 8, 236, 235],⟨areaIndex (1,2,8),false,(650829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[195, 29, 255, 257, 13, 43],⟨areaIndex (4,5,7),false,(122231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[228, 26, 255, 258, 288, 287, 41],⟨areaIndex (0,1,7),true,(124103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[20, 31, 13, 254, 16, 1],⟨areaIndex (4,5,8),false,(242739/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(242739/1000000)⟩, ⟨areaIndex (0,1,7),true,(124103/1000000)⟩, ⟨areaIndex (4,5,7),false,(122231/500000)⟩,
   ⟨areaIndex (1,2,8),false,(650829/1000000)⟩, ⟨areaIndex (0,5,8),true,(29941/125000)⟩, ⟨areaIndex (0,1,8),true,(179019/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(162091/250000)⟩, ⟨areaIndex (1,5,7),true,(131671/500000)⟩, ⟨areaIndex (3,7,9),true,(15501/125000)⟩,
   ⟨areaIndex (0,7,8),true,(141233/1000000)⟩, ⟨areaIndex (1,8,9),true,(83717/250000)⟩, ⟨areaIndex (1,7,8),true,(14599/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 23,[258, 14],⟨areaIndex (2,3,4),true,(350231/500000)⟩⟩, .regular ⟨.polynomial 24,[259, 15],⟨areaIndex (2,3,5),true,(350231/500000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 276, 267],⟨areaIndex (0,1,9),true,(310103/1000000)⟩⟩, .regular ⟨.polynomial 25,[285, 12, 261],⟨areaIndex (0,2,8),true,(327233/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[283, 8, 257],⟨areaIndex (0,3,5),true,(53191/125000)⟩⟩, .regular ⟨.polynomial 29,[274, 270, 13],⟨areaIndex (1,3,9),true,(38751/125000)⟩⟩,
   .regular ⟨.polynomial 3,[295, 0, 3, 277, 238],⟨areaIndex (0,1,3),true,(293941/1000000)⟩⟩, .regular ⟨.polynomial 30,[30, 41, 25, 6, 213],⟨areaIndex (1,2,4),true,(73053/250000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 268, 39, 42, 239],⟨areaIndex (2,5,7),true,(96597/1000000)⟩⟩, .regular ⟨.polynomial 4,[2, 264, 288, 280, 252],⟨areaIndex (1,3,8),true,(63611/500000)⟩⟩,
   .regular ⟨.polynomial 5,[35, 265, 289, 9, 253],⟨areaIndex (2,3,8),true,(5573/40000)⟩⟩, .regular ⟨.polynomial 31,[3, 267, 277, 10, 247],⟨areaIndex (2,4,5),true,(62341/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(62341/500000)⟩, ⟨areaIndex (2,3,8),true,(5573/40000)⟩, ⟨areaIndex (1,3,8),true,(63611/500000)⟩,
   ⟨areaIndex (2,5,7),true,(96597/1000000)⟩, ⟨areaIndex (1,2,4),true,(73053/250000)⟩, ⟨areaIndex (0,1,3),true,(293941/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(38751/125000)⟩, ⟨areaIndex (0,3,5),true,(53191/125000)⟩, ⟨areaIndex (0,2,8),true,(327233/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(310103/1000000)⟩, ⟨areaIndex (2,3,5),true,(350231/500000)⟩, ⟨areaIndex (2,3,4),true,(350231/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 32,[300, 10, 7, 30, 247],⟨areaIndex (0,2,5),true,(102033/500000)⟩⟩, .regular ⟨.polynomial 9,[273, 3, 271, 284, 33, 282, 253],⟨areaIndex (4,7,8),true,(79979/500000)⟩⟩,
   .regular ⟨.polynomial 43,[303, 22, 289, 283, 11, 29, 246],⟨areaIndex (0,3,7),true,(22427/125000)⟩⟩, .regular ⟨.polynomial 35,[40, 265, 10, 35, 2, 270, 221],⟨areaIndex (0,4,8),true,(56253/250000)⟩⟩,
   .regular ⟨.polynomial 13,[287, 290, 40, 281, 305, 24, 263],⟨areaIndex (4,7,9),true,(89447/500000)⟩⟩, .regular ⟨.polynomial 36,[287, 291, 12, 282, 305, 25, 264],⟨areaIndex (5,7,9),true,(32893/200000)⟩⟩,
   .regular ⟨.polynomial 41,[274, 28, 284, 269, 288, 266, 254],⟨areaIndex (5,8,9),true,(114429/1000000)⟩⟩, .regular ⟨.polynomial 37,[301, 4, 50],⟨areaIndex (0,2,3),true,(203809/500000)⟩⟩,
   .regular ⟨.polynomial 38,[299, 4, 275],⟨areaIndex (0,3,4),true,(102753/250000)⟩⟩, .regular ⟨.polynomial 39,[28, 286, 3],⟨areaIndex (1,5,9),true,(520807/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[282, 280, 8],⟨areaIndex (2,4,8),true,(172979/500000)⟩⟩, .regular ⟨.polynomial 42,[14, 281, 36],⟨areaIndex (2,5,8),true,(182567/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(182567/500000)⟩, ⟨areaIndex (2,4,8),true,(172979/500000)⟩, ⟨areaIndex (1,5,9),true,(520807/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(102753/250000)⟩, ⟨areaIndex (0,2,3),true,(203809/500000)⟩, ⟨areaIndex (5,8,9),true,(114429/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(32893/200000)⟩, ⟨areaIndex (4,7,9),true,(89447/500000)⟩, ⟨areaIndex (0,4,8),true,(56253/250000)⟩,
   ⟨areaIndex (0,3,7),true,(22427/125000)⟩, ⟨areaIndex (4,7,8),true,(79979/500000)⟩, ⟨areaIndex (0,2,5),true,(102033/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 21,[22],⟨areaIndex (3,4,5),false,(149769/500000)⟩⟩, .regular ⟨.polynomial 22,[24],⟨areaIndex (2,4,5),false,(149769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[271, 291, 300, 27, 5, 297, 280],⟨areaIndex (3,4,7),true,(371801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[271, 284, 301, 309, 306, 16, 278],⟨areaIndex (3,7,8),true,(5031/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[272, 285, 302, 310, 32, 4, 9],⟨areaIndex (5,7,8),true,(35249/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[272, 284, 13, 308, 9, 28],⟨areaIndex (2,3,8),true,(8709/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[272, 283, 34, 309, 31, 299, 37],⟨areaIndex (1,7,8),true,(29201/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[273, 284, 35, 310, 28, 25, 9],⟨areaIndex (1,8,9),true,(334929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[272, 63, 301, 304, 37, 28, 311],⟨areaIndex (0,7,8),true,(141257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[36, 291, 2, 305, 27, 294, 284],⟨areaIndex (3,7,9),true,(124009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[265, 7, 294, 65, 52, 304, 300],⟨areaIndex (1,5,7),true,(263387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[266, 290, 12, 5, 325, 28, 324],⟨areaIndex (0,1,8),true,(179023/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(179023/1000000)⟩, ⟨areaIndex (1,5,7),true,(263387/1000000)⟩, ⟨areaIndex (3,7,9),true,(124009/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(141257/1000000)⟩, ⟨areaIndex (1,8,9),true,(334929/1000000)⟩, ⟨areaIndex (1,7,8),true,(29201/250000)⟩,
   ⟨areaIndex (2,3,8),true,(8709/62500)⟩, ⟨areaIndex (5,7,8),true,(35249/200000)⟩, ⟨areaIndex (3,7,8),true,(5031/50000)⟩,
   ⟨areaIndex (3,4,7),true,(371801/1000000)⟩, ⟨areaIndex (2,4,5),false,(149769/500000)⟩, ⟨areaIndex (3,4,5),false,(149769/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[267, 291, 13, 6, 23, 31, 314],⟨areaIndex (0,5,8),true,(240687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[268, 292, 14, 7, 277, 276],⟨areaIndex (1,2,8),false,(162707/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[269, 293, 15, 8, 30, 309],⟨areaIndex (1,4,8),true,(324523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[270, 294, 16, 9, 270],⟨areaIndex (2,3,8),false,(51241/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,8, false⟩,[238, 26, 298, 300, 2, 1],⟨areaIndex (1,7,8),false,(399423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[239, 27, 299, 301, 15, 41],⟨areaIndex (4,5,7),false,(244449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[272, 25, 299, 302, 332, 331, 39],⟨areaIndex (0,1,7),true,(15513/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[64, 29, 15, 298, 18, 1],⟨areaIndex (4,5,8),false,(121363/500000)⟩⟩,
   .regular ⟨.polynomial 23,[302, 16],⟨areaIndex (2,3,4),true,(70047/100000)⟩⟩, .regular ⟨.polynomial 24,[303, 17],⟨areaIndex (2,3,5),true,(70047/100000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 320, 311],⟨areaIndex (0,1,9),true,(38763/125000)⟩⟩, .regular ⟨.polynomial 25,[329, 14, 305],⟨areaIndex (0,2,8),true,(327257/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(327257/1000000)⟩, ⟨areaIndex (0,1,9),true,(38763/125000)⟩, ⟨areaIndex (2,3,5),true,(70047/100000)⟩,
   ⟨areaIndex (2,3,4),true,(70047/100000)⟩, ⟨areaIndex (4,5,8),false,(121363/500000)⟩, ⟨areaIndex (0,1,7),true,(15513/125000)⟩,
   ⟨areaIndex (4,5,7),false,(244449/1000000)⟩, ⟨areaIndex (1,7,8),false,(399423/1000000)⟩, ⟨areaIndex (2,3,8),false,(51241/125000)⟩,
   ⟨areaIndex (1,4,8),true,(324523/1000000)⟩, ⟨areaIndex (1,2,8),false,(162707/250000)⟩, ⟨areaIndex (0,5,8),true,(240687/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 27,[327, 11, 301],⟨areaIndex (0,3,5),true,(426687/1000000)⟩⟩, .regular ⟨.polynomial 29,[318, 314, 15],⟨areaIndex (1,3,9),true,(310009/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[339, 0, 3, 321, 282],⟨areaIndex (0,1,3),true,(146971/500000)⟩⟩, .regular ⟨.polynomial 30,[74, 39, 69, 6, 257],⟨areaIndex (1,2,4),true,(36527/125000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 312, 83, 40, 283],⟨areaIndex (2,5,7),true,(48299/500000)⟩⟩, .regular ⟨.polynomial 5,[33, 308, 332, 8, 296],⟨areaIndex (2,3,8),true,(27869/200000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 310, 320, 9, 290],⟨areaIndex (2,4,5),true,(124683/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 310, 326, 32, 286],⟨areaIndex (1,4,8),true,(81131/250000)⟩⟩,
   .regular ⟨.polynomial 32,[344, 10, 7, 74, 291],⟨areaIndex (0,2,5),true,(204443/1000000)⟩⟩, .regular ⟨.polynomial 43,[346, 23, 332, 326, 10, 30, 289],⟨areaIndex (0,3,7),true,(89741/500000)⟩⟩,
   .regular ⟨.polynomial 35,[38, 308, 9, 35, 1, 313, 264],⟨areaIndex (0,4,8),true,(225509/1000000)⟩⟩, .regular ⟨.polynomial 36,[329, 333, 10, 324, 347, 25, 306],⟨areaIndex (5,7,9),true,(82313/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(82313/500000)⟩, ⟨areaIndex (0,4,8),true,(225509/1000000)⟩, ⟨areaIndex (0,3,7),true,(89741/500000)⟩,
   ⟨areaIndex (0,2,5),true,(204443/1000000)⟩, ⟨areaIndex (1,4,8),true,(81131/250000)⟩, ⟨areaIndex (2,4,5),true,(124683/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(27869/200000)⟩, ⟨areaIndex (2,5,7),true,(48299/500000)⟩, ⟨areaIndex (1,2,4),true,(36527/125000)⟩,
   ⟨areaIndex (0,1,3),true,(146971/500000)⟩, ⟨areaIndex (1,3,9),true,(310009/1000000)⟩, ⟨areaIndex (0,3,5),true,(426687/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 41,[316, 28, 326, 311, 330, 308, 296],⟨areaIndex (5,8,9),true,(28609/250000)⟩⟩, .regular ⟨.polynomial 37,[343, 3, 92],⟨areaIndex (0,2,3),true,(101921/250000)⟩⟩,
   .regular ⟨.polynomial 38,[341, 3, 317],⟨areaIndex (0,3,4),true,(411509/1000000)⟩⟩, .regular ⟨.polynomial 39,[28, 328, 3],⟨areaIndex (1,5,9),true,(521013/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 322, 35],⟨areaIndex (2,5,8),true,(365843/1000000)⟩⟩, .regular ⟨.polynomial 21,[19],⟨areaIndex (3,4,5),false,(29953/100000)⟩⟩,
   .regular ⟨.polynomial 22,[21],⟨areaIndex (2,4,5),false,(29953/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[312, 332, 341, 24, 4, 338, 321],⟨areaIndex (3,4,7),true,(185941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[312, 325, 342, 350, 347, 14, 319],⟨areaIndex (3,7,8),true,(100623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[313, 326, 343, 351, 32, 4, 8],⟨areaIndex (5,7,8),true,(176557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[313, 325, 11, 349, 8, 25],⟨areaIndex (2,3,8),true,(139353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[313, 324, 34, 350, 24, 21, 7],⟨areaIndex (1,8,9),true,(167477/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(167477/500000)⟩, ⟨areaIndex (2,3,8),true,(139353/1000000)⟩, ⟨areaIndex (5,7,8),true,(176557/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(100623/1000000)⟩, ⟨areaIndex (3,4,7),true,(185941/500000)⟩, ⟨areaIndex (2,4,5),false,(29953/100000)⟩,
   ⟨areaIndex (3,4,5),false,(29953/100000)⟩, ⟨areaIndex (2,5,8),true,(365843/1000000)⟩, ⟨areaIndex (1,5,9),true,(521013/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(411509/1000000)⟩, ⟨areaIndex (0,2,3),true,(101921/250000)⟩, ⟨areaIndex (5,8,9),true,(28609/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[312, 103, 341, 344, 36, 24, 351],⟨areaIndex (0,7,8),true,(141261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[304, 5, 333, 104, 91, 343, 339],⟨areaIndex (1,5,7),true,(131703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[305, 329, 51, 3, 364, 23, 363],⟨areaIndex (0,1,8),true,(11189/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[306, 330, 52, 4, 18, 26, 353],⟨areaIndex (0,5,8),true,(241201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[274, 62, 334, 336, 9, 32],⟨areaIndex (4,5,7),false,(122221/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[98, 63, 8, 332, 11, 0],⟨areaIndex (4,5,8),false,(121359/500000)⟩⟩,
   .regular ⟨.polynomial 23,[336, 9],⟨areaIndex (2,3,4),true,(700473/1000000)⟩⟩, .regular ⟨.polynomial 24,[337, 10],⟨areaIndex (2,3,5),true,(700473/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[362, 7, 338],⟨areaIndex (0,2,8),true,(327261/1000000)⟩⟩, .regular ⟨.polynomial 27,[360, 5, 334],⟨areaIndex (0,3,5),true,(427201/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[29, 340, 12],⟨areaIndex (2,5,8),true,(73231/200000)⟩⟩, .regular ⟨.polynomial 30,[106, 28, 101, 4, 289],⟨areaIndex (1,2,4),true,(146109/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(146109/500000)⟩, ⟨areaIndex (2,5,8),true,(73231/200000)⟩, ⟨areaIndex (0,3,5),true,(427201/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(327261/1000000)⟩, ⟨areaIndex (2,3,5),true,(700473/1000000)⟩, ⟨areaIndex (2,3,4),true,(700473/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(121359/500000)⟩, ⟨areaIndex (4,5,7),false,(122221/500000)⟩, ⟨areaIndex (0,5,8),true,(241201/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(11189/62500)⟩, ⟨areaIndex (1,5,7),true,(131703/500000)⟩, ⟨areaIndex (0,7,8),true,(141261/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 5,[22, 339, 363, 5, 327],⟨areaIndex (2,3,8),true,(69677/500000)⟩⟩, .regular ⟨.polynomial 31,[1, 341, 351, 6, 321],⟨areaIndex (2,4,5),true,(31171/250000)⟩⟩,
   .regular ⟨.polynomial 32,[374, 6, 4, 104, 321],⟨areaIndex (0,2,5),true,(20461/100000)⟩⟩, .regular ⟨.polynomial 43,[376, 53, 362, 356, 40, 19, 319],⟨areaIndex (0,3,7),true,(17951/100000)⟩⟩,
   .regular ⟨.polynomial 35,[26, 338, 6, 65, 1, 343, 294],⟨areaIndex (0,4,8),true,(225729/1000000)⟩⟩, .regular ⟨.polynomial 36,[359, 363, 7, 354, 377, 55, 336],⟨areaIndex (5,7,9),true,(82349/500000)⟩⟩,
   .regular ⟨.polynomial 41,[346, 18, 356, 341, 360, 338, 326],⟨areaIndex (5,8,9),true,(57219/500000)⟩⟩, .regular ⟨.polynomial 37,[373, 3, 122],⟨areaIndex (0,2,3),true,(12741/31250)⟩⟩,
   .regular ⟨.polynomial 38,[371, 3, 347],⟨areaIndex (0,3,4),true,(411729/1000000)⟩⟩, .regular ⟨.polynomial 39,[19, 358, 3],⟨areaIndex (1,5,9),true,(32569/62500)⟩⟩,
   .regular ⟨.polynomial 21,[14],⟨areaIndex (3,4,5),false,(299527/1000000)⟩⟩, .regular ⟨.polynomial 22,[16],⟨areaIndex (2,4,5),false,(299527/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(299527/1000000)⟩, ⟨areaIndex (3,4,5),false,(299527/1000000)⟩, ⟨areaIndex (1,5,9),true,(32569/62500)⟩,
   ⟨areaIndex (0,3,4),true,(411729/1000000)⟩, ⟨areaIndex (0,2,3),true,(12741/31250)⟩, ⟨areaIndex (5,8,9),true,(57219/500000)⟩,
   ⟨areaIndex (5,7,9),true,(82349/500000)⟩, ⟨areaIndex (0,4,8),true,(225729/1000000)⟩, ⟨areaIndex (0,3,7),true,(17951/100000)⟩,
   ⟨areaIndex (0,2,5),true,(20461/100000)⟩, ⟨areaIndex (2,4,5),true,(31171/250000)⟩, ⟨areaIndex (2,3,8),true,(69677/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[341, 361, 370, 53, 3, 367, 350],⟨areaIndex (3,4,7),true,(371917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[341, 354, 371, 379, 376, 12, 348],⟨areaIndex (3,7,8),true,(6289/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[342, 355, 372, 380, 22, 15, 7],⟨areaIndex (5,7,8),true,(88347/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[342, 354, 10, 378, 7, 20],⟨areaIndex (2,3,8),true,(139357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[342, 353, 24, 379, 57, 369, 26],⟨areaIndex (1,7,8),true,(29203/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[343, 354, 25, 380, 54, 51, 7],⟨areaIndex (1,8,9),true,(66993/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[342, 133, 371, 374, 27, 21, 381],⟨areaIndex (0,7,8),true,(70631/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[65, 361, 2, 375, 369, 17, 353],⟨areaIndex (4,5,7),true,(102283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[335, 7, 364, 135, 122, 374, 370],⟨areaIndex (1,5,7),true,(131707/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[336, 8, 365, 136, 25, 19],⟨areaIndex (2,5,7),true,(96599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[337, 361, 83, 6, 19, 24, 384],⟨areaIndex (0,5,8),true,(241429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[305, 93, 365, 367, 11, 29],⟨areaIndex (4,5,7),false,(122219/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(122219/500000)⟩, ⟨areaIndex (0,5,8),true,(241429/1000000)⟩, ⟨areaIndex (2,5,7),true,(96599/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(131707/500000)⟩, ⟨areaIndex (4,5,7),true,(102283/1000000)⟩, ⟨areaIndex (0,7,8),true,(70631/500000)⟩,
   ⟨areaIndex (1,8,9),true,(66993/200000)⟩, ⟨areaIndex (1,7,8),true,(29203/250000)⟩, ⟨areaIndex (2,3,8),true,(139357/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(88347/500000)⟩, ⟨areaIndex (3,7,8),true,(6289/62500)⟩, ⟨areaIndex (3,4,7),true,(371917/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[129, 94, 10, 363, 13, 0],⟨areaIndex (4,5,8),false,(48543/200000)⟩⟩, .regular ⟨.polynomial 23,[367, 11],⟨areaIndex (2,3,4),true,(350237/500000)⟩⟩,
   .regular ⟨.polynomial 24,[368, 12],⟨areaIndex (2,3,5),true,(350237/500000)⟩⟩, .regular ⟨.polynomial 25,[393, 8, 369],⟨areaIndex (0,2,8),true,(163631/500000)⟩⟩,
   .regular ⟨.polynomial 27,[391, 5, 365],⟨areaIndex (0,3,5),true,(427429/1000000)⟩⟩, .regular ⟨.polynomial 44,[7, 371, 14],⟨areaIndex (2,5,8),true,(366293/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[402, 3, 1, 132, 349],⟨areaIndex (0,2,5),true,(51171/250000)⟩⟩, .regular ⟨.polynomial 43,[404, 81, 390, 384, 68, 18, 347],⟨areaIndex (0,3,7),true,(89761/500000)⟩⟩,
   .regular ⟨.polynomial 35,[24, 366, 3, 93, 1, 371, 322],⟨areaIndex (0,4,8),true,(225827/1000000)⟩⟩, .regular ⟨.polynomial 36,[387, 391, 4, 382, 405, 83, 364],⟨areaIndex (5,7,9),true,(164729/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[374, 16, 384, 369, 388, 366, 354],⟨areaIndex (5,8,9),true,(2861/25000)⟩⟩, .regular ⟨.polynomial 37,[401, 3, 150],⟨areaIndex (0,2,3),true,(101931/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(101931/250000)⟩, ⟨areaIndex (5,8,9),true,(2861/25000)⟩, ⟨areaIndex (5,7,9),true,(164729/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(225827/1000000)⟩, ⟨areaIndex (0,3,7),true,(89761/500000)⟩, ⟨areaIndex (0,2,5),true,(51171/250000)⟩,
   ⟨areaIndex (2,5,8),true,(366293/1000000)⟩, ⟨areaIndex (0,3,5),true,(427429/1000000)⟩, ⟨areaIndex (0,2,8),true,(163631/500000)⟩,
   ⟨areaIndex (2,3,5),true,(350237/500000)⟩, ⟨areaIndex (2,3,4),true,(350237/500000)⟩, ⟨areaIndex (4,5,8),false,(48543/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 38,[399, 3, 375],⟨areaIndex (0,3,4),true,(411827/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 386, 3],⟨areaIndex (1,5,9),true,(521143/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[12],⟨areaIndex (2,4,5),false,(149763/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[368, 388, 397, 80, 2, 394, 377],⟨areaIndex (3,4,7),true,(371933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[368, 381, 398, 406, 403, 24, 375],⟨areaIndex (3,7,8),true,(161/1600)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[369, 382, 399, 407, 18, 11, 6],⟨areaIndex (5,7,8),true,(44189/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[369, 381, 9, 405, 6, 16],⟨areaIndex (2,3,8),true,(139359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[369, 380, 20, 406, 84, 396, 22],⟨areaIndex (1,7,8),true,(116813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[370, 381, 21, 407, 81, 78, 6],⟨areaIndex (1,8,9),true,(334969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[360, 5, 389, 160, 147, 399, 395],⟨areaIndex (1,5,7),true,(131709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[361, 385, 107, 3, 15, 17, 408],⟨areaIndex (0,5,8),true,(24153/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[329, 117, 389, 391, 8, 22],⟨areaIndex (4,5,7),false,(244437/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(244437/1000000)⟩, ⟨areaIndex (0,5,8),true,(24153/100000)⟩, ⟨areaIndex (1,5,7),true,(131709/500000)⟩,
   ⟨areaIndex (1,8,9),true,(334969/1000000)⟩, ⟨areaIndex (1,7,8),true,(116813/1000000)⟩, ⟨areaIndex (2,3,8),true,(139359/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(44189/250000)⟩, ⟨areaIndex (3,7,8),true,(161/1600)⟩, ⟨areaIndex (3,4,7),true,(371933/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(149763/500000)⟩, ⟨areaIndex (1,5,9),true,(521143/1000000)⟩, ⟨areaIndex (0,3,4),true,(411827/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 23,[390, 7],⟨areaIndex (2,3,4),true,(28019/40000)⟩⟩, .regular ⟨.polynomial 24,[391, 8],⟨areaIndex (2,3,5),true,(28019/40000)⟩⟩,
   .regular ⟨.polynomial 27,[413, 3, 387],⟨areaIndex (0,3,5),true,(42753/100000)⟩⟩, .regular ⟨.polynomial 44,[29, 393, 9],⟨areaIndex (2,5,8),true,(73271/200000)⟩⟩,
   .regular ⟨.polynomial 30,[159, 50, 154, 3, 342],⟨areaIndex (1,2,4),true,(292219/1000000)⟩⟩, .regular ⟨.polynomial 32,[425, 3, 2, 155, 372],⟨areaIndex (0,2,5),true,(204717/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[427, 104, 413, 407, 91, 14, 370],⟨areaIndex (0,3,7),true,(22441/125000)⟩⟩, .regular ⟨.polynomial 45,[162, 35, 409, 399, 157, 15, 345],⟨areaIndex (1,4,7),true,(232739/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[20, 390, 5, 117, 2, 395, 346],⟨areaIndex (0,4,8),true,(22587/100000)⟩⟩, .regular ⟨.polynomial 13,[412, 415, 20, 406, 430, 107, 388],⟨areaIndex (4,7,9),true,(35833/200000)⟩⟩,
   .regular ⟨.polynomial 36,[412, 416, 7, 407, 430, 108, 389],⟨areaIndex (5,7,9),true,(20593/125000)⟩⟩, .regular ⟨.polynomial 46,[92, 391, 22, 14, 432, 394, 379],⟨areaIndex (0,8,9),true,(199897/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(199897/1000000)⟩, ⟨areaIndex (5,7,9),true,(20593/125000)⟩, ⟨areaIndex (4,7,9),true,(35833/200000)⟩,
   ⟨areaIndex (0,4,8),true,(22587/100000)⟩, ⟨areaIndex (1,4,7),true,(232739/1000000)⟩, ⟨areaIndex (0,3,7),true,(22441/125000)⟩,
   ⟨areaIndex (0,2,5),true,(204717/1000000)⟩, ⟨areaIndex (1,2,4),true,(292219/1000000)⟩, ⟨areaIndex (2,5,8),true,(73271/200000)⟩,
   ⟨areaIndex (0,3,5),true,(42753/100000)⟩, ⟨areaIndex (2,3,5),true,(28019/40000)⟩, ⟨areaIndex (2,3,4),true,(28019/40000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 37,[426, 5, 175],⟨areaIndex (0,2,3),true,(40773/100000)⟩⟩, .regular ⟨.polynomial 47,[5, 410, 3],⟨areaIndex (1,4,9),true,(63113/125000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 411, 3],⟨areaIndex (1,5,9),true,(260581/500000)⟩⟩, .regular ⟨.polynomial 48,[407, 404, 5],⟨areaIndex (2,4,9),true,(73033/200000)⟩⟩,
   .support 49 ⟨areaIndex (4,5,9), areaIndex (4,7,9), areaIndex (4,5,7), (1023/1000)⟩ [16, 333] ⟨areaIndex (4,5,9),false,(116421/250000)⟩, .regular ⟨.polynomial 21,[15],⟨areaIndex (3,4,5),false,(11981/40000)⟩⟩,
   .regular ⟨.polynomial 22,[17],⟨areaIndex (2,4,5),false,(11981/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[395, 408, 425, 433, 20, 15, 32],⟨areaIndex (5,7,8),true,(176783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[395, 407, 11, 431, 7, 19],⟨areaIndex (2,3,8),true,(871/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[395, 406, 22, 432, 106, 103, 6],⟨areaIndex (1,8,9),true,(83743/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[396, 407, 23, 433, 16, 360],⟨areaIndex (2,5,8),false,(13369/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,9, true⟩,[161, 3, 30, 408, 384, 404, 13],⟨areaIndex (4,8,9),false,(223307/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(223307/500000)⟩, ⟨areaIndex (2,5,8),false,(13369/20000)⟩, ⟨areaIndex (1,8,9),true,(83743/250000)⟩,
   ⟨areaIndex (2,3,8),true,(871/6250)⟩, ⟨areaIndex (5,7,8),true,(176783/1000000)⟩, ⟨areaIndex (2,4,5),false,(11981/40000)⟩,
   ⟨areaIndex (3,4,5),false,(11981/40000)⟩, ⟨areaIndex (4,5,9),false,(116421/250000)⟩, ⟨areaIndex (2,4,9),true,(73033/200000)⟩,
   ⟨areaIndex (1,5,9),true,(260581/500000)⟩, ⟨areaIndex (1,4,9),true,(63113/125000)⟩, ⟨areaIndex (0,2,3),true,(40773/100000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(118169/1000000)⟩, ⟨areaIndex (0,1,4),false,(14113/50000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(15513/125000)⟩, ⟨areaIndex (0,1,7),false,(15439/40000)⟩, ⟨areaIndex (0,1,9),true,(38763/125000)⟩,
   ⟨areaIndex (0,2,3),true,(40773/100000)⟩, ⟨areaIndex (0,2,4),true,(2152157083/8000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),false,(183201/500000)⟩, ⟨areaIndex (0,2,8),true,(163631/500000)⟩, ⟨areaIndex (0,2,9),false,(70672249087/125000000000)⟩,
   ⟨areaIndex (0,3,4),false,(739543721009/1000000000000)⟩, ⟨areaIndex (0,3,5),true,(42753/100000)⟩, ⟨areaIndex (0,3,5),false,(157401/200000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(22587/100000)⟩,
   ⟨areaIndex (0,4,9),true,(304536174949/1000000000000)⟩, ⟨areaIndex (0,4,9),false,(1625480111/2000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(199897/1000000)⟩, ⟨areaIndex (1,2,3),true,(160601/500000)⟩, ⟨areaIndex (1,2,4),true,(292219/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(190849/250000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,7),false,(3616779399/10000000000)⟩,
   ⟨areaIndex (1,3,4),true,(35887/50000)⟩, ⟨areaIndex (1,3,4),false,(881831/1000000)⟩, ⟨areaIndex (1,3,5),true,(15799831491/25000000000)⟩,
   ⟨areaIndex (1,3,5),false,(989010283/1000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(63611/500000)⟩,
   ⟨areaIndex (1,3,9),true,(310009/1000000)⟩, ⟨areaIndex (1,3,9),false,(34619803229/50000000000)⟩, ⟨areaIndex (1,4,5),true,(118169/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(14113/50000)⟩, ⟨areaIndex (1,4,7),true,(232739/1000000)⟩, ⟨areaIndex (1,4,7),false,(35991/62500)⟩,
   ⟨areaIndex (1,4,8),true,(81131/250000)⟩, ⟨areaIndex (1,4,8),false,(129037/200000)⟩, ⟨areaIndex (1,4,9),true,(63113/125000)⟩,
   ⟨areaIndex (1,4,9),false,(881831/1000000)⟩, ⟨areaIndex (1,5,8),false,(744279/1000000)⟩, ⟨areaIndex (1,7,8),true,(116813/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(399423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(83743/250000)⟩,
   ⟨areaIndex (2,3,4),true,(28019/40000)⟩, ⟨areaIndex (2,3,4),false,(169777057/200000000)⟩, ⟨areaIndex (2,3,5),true,(28019/40000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(67601/500000)⟩, ⟨areaIndex (2,3,8),true,(871/6250)⟩,
   ⟨areaIndex (2,3,8),false,(51241/125000)⟩, ⟨areaIndex (2,4,5),true,(31171/250000)⟩, ⟨areaIndex (2,4,5),false,(11981/40000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(172979/500000)⟩, ⟨areaIndex (2,4,8),false,(150389/250000)⟩,
   ⟨areaIndex (2,4,9),true,(73033/200000)⟩, ⟨areaIndex (2,4,9),false,(72438378227/100000000000)⟩, ⟨areaIndex (2,5,8),false,(13369/20000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(11981/40000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(124009/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(11825085613/25000000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),false,(116421/250000)⟩, ⟨areaIndex (4,7,8),true,(79979/500000)⟩,
   ⟨areaIndex (4,7,8),false,(103889/250000)⟩, ⟨areaIndex (4,7,9),true,(35833/200000)⟩, ⟨areaIndex (4,7,9),false,(121507/250000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),false,(223307/500000)⟩, ⟨areaIndex (5,8,9),true,(2861/25000)⟩]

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
  have hsub : exported.all (state31.contains) = true := by decide +kernel
  intro e he
  exact hb32 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmppmmStage2
